"""
Adversarial Counterexample Hunter for:
  solveall:finite-sample-error-rate-control-and-power-guarantees-under-the-linear-subspace
  (Target Lean declaration: SolveAll.LinearSubspaceFiniteSampleFWERPower)

Attacks:
  ATTACK 1: Verify exact counterexample to Phase 1's clamped Power lower bound
            1 - bar_delta_n - K * Phi(-(mu_min - sqrt(u_Bon))_+ / sigma)
            (claimed in SCOUT_REPORT.md L49 & phase1_state.json Lemma 5 & Route A).
  ATTACK 2: Aggressive optimization over St(d, r) and alpha in (0,1) for
            1-dependent BH FDR > alpha at K = 0 (both denominator M_n and denominator |T|),
            including exact bivariate normal check and greedy vs block-max comparison.
  ATTACK 3: Aggressive search for BH FDR > alpha at K >= 1 when gamma_1(U) = 0
            (zero sidelobes, greedy erasure only, d >= 2).
  ATTACK 4: Stiefel/Grassmann manifold optimization of min_U gamma_exact(U, s_min)
            across all 1 <= r <= d <= 8 for s_min = d and s_min = d+1..2d-1 to test the
            conjecture: 2r >= d + 1 => gamma_exact(U, d) >= 1 (universal bridge obstruction!).
  ATTACK 5: Sharpest FWER & BH-FDR counterexamples to delta_n = 0 (including minimal r=2,
            exact alpha=0.05 witnesses, and audit of Phase 1 Lemma 8(a) formula).
  ATTACK 6: Adversarial stress-test of BOTH Route A (peeling/DKW) and Route B
            (Doob L^2 & Doob Exponential maximal inequalities) across extreme edge cases
            and worst-case adversarial signal shapes a_j aligned with top singular/bridge vectors.
"""

import math
import time
import numpy as np
from scipy import stats, optimize, integrate


# =============================================================================
# Core Primitives
# =============================================================================

def shift_matrix(d: int, s: int) -> np.ndarray:
    """(T_s v)_i = v_{i+s} if 0 <= i+s < d else 0."""
    T = np.zeros((d, d), dtype=float)
    for i in range(d - s):
        T[i, i + s] = 1.0
    return T


def compute_exact_incoherence(U: np.ndarray, s_min: int, n_sphere: int = 400) -> dict:
    """
    Compute exact gamma_1(U), triangle-bound gamma(U, s_min), and exact worst-case
    2-object bridge interference gamma_exact(U, s_min) = max(gamma_1, max_{s1+s2>=s_min}
    max_{||v||=1} (||U^T T_{s1}^T U v||_2 + ||U^T T_{s2} U v||_2)), along with witnesses.
    """
    d, r = U.shape
    if d <= 1 or r == 0:
        return {"gamma_1": 0.0, "gamma_ub": 0.0, "gamma_exact": 0.0, "witness": None}

    mats = {s: U.T @ shift_matrix(d, s) @ U for s in range(1, d)}
    op_norms = {s: float(np.linalg.norm(mats[s], ord=2)) for s in range(1, d)}
    s_g1 = max(op_norms, key=op_norms.get)
    gamma_1 = op_norms[s_g1]

    gamma_ub = gamma_1
    gamma_exact = gamma_1
    best_bridge = None

    # Candidate unit vectors in R^r
    if r == 1:
        V = np.array([[1.0]])
    elif r == 2:
        th = np.linspace(0.0, math.pi, 720, endpoint=False)
        V = np.stack([np.cos(th), np.sin(th)], axis=1)
    else:
        rng_loc = np.random.default_rng(1234)
        V = rng_loc.normal(size=(n_sphere, r))
        V /= np.linalg.norm(V, axis=1, keepdims=True)

    for s1 in range(1, d):
        for s2 in range(1, d):
            if s1 + s2 < s_min:
                continue
            ub = op_norms[s1] + op_norms[s2]
            if ub > gamma_ub:
                gamma_ub = ub
            A1T = mats[s1].T  # U^T T_{s1}^T U
            A2T = mats[s2]    # U^T T_{s2} U
            if r == 1:
                val = abs(A1T[0, 0]) + abs(A2T[0, 0])
                v_best = np.array([1.0])
            else:
                # Include top right singular vectors of A1T and A2T + random sphere + local polish
                _, _, vt1 = np.linalg.svd(A1T)
                _, _, vt2 = np.linalg.svd(A2T)
                V_cand = np.vstack([V, vt1[:1], vt2[:1]])
                vals = np.linalg.norm(V_cand @ A1T.T, axis=1) + np.linalg.norm(V_cand @ A2T.T, axis=1)
                idx = int(np.argmax(vals))
                v_best = V_cand[idx].copy()
                val = float(vals[idx])
                # Polish with fixed-point / alternating maximization on S^{r-1}
                for _ in range(15):
                    u1 = A1T @ v_best
                    u2 = A2T @ v_best
                    g = np.zeros(r)
                    n1 = np.linalg.norm(u1)
                    n2 = np.linalg.norm(u2)
                    if n1 > 1e-15:
                        g += A1T.T @ (u1 / n1)
                    if n2 > 1e-15:
                        g += A2T.T @ (u2 / n2)
                    gn = np.linalg.norm(g)
                    if gn < 1e-15:
                        break
                    v_new = g / gn
                    val_new = float(np.linalg.norm(A1T @ v_new) + np.linalg.norm(A2T @ v_new))
                    if val_new >= val - 1e-14:
                        v_best, val = v_new, val_new
                    else:
                        break
            if val > gamma_exact:
                gamma_exact = val
                best_bridge = (s1, s2, v_best)

    return {
        "gamma_1": gamma_1,
        "s_g1": s_g1,
        "gamma_ub": gamma_ub,
        "gamma_exact": gamma_exact,
        "best_bridge": best_bridge,
        "mats": mats,
    }


def score_map_batch(Y: np.ndarray, U: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    d, r = U.shape
    windows = np.lib.stride_tricks.sliding_window_view(Y, window_shape=d, axis=1)
    proj = np.einsum("bmd,dr->bmr", windows, U)
    sq = proj ** 2
    S = np.sum(sq, axis=2)
    z_tilde = r * np.max(sq, axis=2)
    return S, z_tilde


def greedy_peaks_1d_batch(scores: np.ndarray, d: int) -> tuple[np.ndarray, np.ndarray]:
    """
    Fully vectorized batch greedy peak-picking for scores of shape (B, m).
    Returns (picked_idx, picked_val) of shape (B, M_n), padded with (-1, -np.inf).
    """
    B, m = scores.shape
    M_n = math.ceil(m / d)
    masked = scores.astype(float, copy=True)
    picked_idx = np.full((B, M_n), -1, dtype=int)
    picked_val = np.full((B, M_n), -np.inf, dtype=float)
    rows = np.arange(B)
    cols = np.arange(m)[None, :]
    for k in range(M_n):
        idx = np.argmax(masked, axis=1)
        val = masked[rows, idx]
        alive = np.isfinite(val)
        if not np.any(alive):
            break
        picked_idx[alive, k] = idx[alive]
        picked_val[alive, k] = val[alive]
        erase = alive[:, None] & (np.abs(cols - idx[:, None]) < d)
        masked[erase] = -np.inf
    return picked_idx, picked_val


def greedy_peaks_1d(scores: np.ndarray, d: int) -> tuple[np.ndarray, np.ndarray]:
    pidx, pval = greedy_peaks_1d_batch(scores[None, :], d)
    valid = pidx[0] >= 0
    return pidx[0, valid], pval[0, valid]


def estimate_block_null_cdf(
    U: np.ndarray, sigma: float, rng: np.random.Generator, n_mc: int = 300_000
) -> tuple[np.ndarray, np.ndarray]:
    d, _ = U.shape
    eps = rng.normal(0.0, sigma, size=(n_mc, 2 * d - 1))
    S, zt = score_map_batch(eps, U)
    return np.sort(np.max(S, axis=1)), np.sort(np.max(zt, axis=1))


def survival_from_sorted(sorted_samples: np.ndarray, vals: np.ndarray) -> np.ndarray:
    n_mc = len(sorted_samples)
    idx = np.searchsorted(sorted_samples, vals, side="right")
    return (n_mc - idx) / n_mc


def quantile_from_sorted(sorted_samples: np.ndarray, p_tail: float) -> float:
    n_mc = len(sorted_samples)
    pos = int(math.floor((1.0 - p_tail) * n_mc))
    pos = max(0, min(n_mc - 1, pos))
    return float(sorted_samples[pos])


# =============================================================================
# ATTACK 1: Exact Counterexample to Phase 1's Clamped Power Lower Bound
# =============================================================================

def attack1_power_clamp_bug() -> None:
    print("=" * 80)
    print("ATTACK 1: EXACT COUNTEREXAMPLE TO PHASE 1 CLAMPED POWER LOWER BOUND")
    print("  Target: SCOUT_REPORT.md L49 & phase1_state.json Lemma 5 / Route A item 2:")
    print("    Pr(T* subset D_Bon) >= 1 - bar_delta_n - K * Phi(-(mu_min - sqrt(u_Bon))_+ / sigma)")
    print("=" * 80)

    # Case 1a: Minimal exact 1D witness (n=1, d=1, r=1, K=1, U=[1], sigma=1)
    # Here m=1, M_n=1, bar_delta_n = 0 EXACTLY!
    # u_Bon = (Phi^{-1}(1 - alpha/2))^2, exact Power = P(|mu + N(0,1)| >= sqrt(u_Bon))
    for alpha, mu in [(0.01, 0.01), (0.05, 0.5), (0.05, 1.0), (0.001, 2.0)]:
        c = float(stats.norm.isf(alpha / 2.0))
        exact_power = float(stats.norm.sf(c - mu) + stats.norm.cdf(-c - mu))
        claimed_lb_buggy = 1.0 - float(stats.norm.sf(max(mu - c, 0.0)))  # 1 - Phi(-(mu-c)_+)
        fixed_lb = 1.0 - float(stats.norm.cdf(c - mu))  # 1 - Phi(-(mu-c)) = Phi(mu - c)
        print(
            f"  n=1, d=1, r=1, K=1, alpha={alpha:.3f}, mu={mu:.2f}, sqrt(u_Bon)={c:.4f} | "
            f"EXACT Power={exact_power:.6f} | Phase1 CLAIMED LB={claimed_lb_buggy:.6f} "
            f"({'VIOLATED by ' + f'{claimed_lb_buggy - exact_power:.6f}!' if exact_power < claimed_lb_buggy - 1e-12 else 'ok'}) | "
            f"Fixed LB={fixed_lb:.6f}"
        )

    # Case 1b: Non-trivial n=100, d=1, r=1, K=1, gamma=0 (bar_delta_loc=0 because d=1!)
    n, alpha, mu = 100, 0.05, 1.0
    c = float(stats.norm.isf(alpha / (2.0 * n)))
    exact_power = float(stats.norm.sf(c - mu) + stats.norm.cdf(-c - mu))
    claimed_lb_buggy = 1.0 - float(stats.norm.sf(max(mu - c, 0.0)))
    print(
        f"  n={n}, d=1, r=1, K=1, alpha={alpha:.3f}, mu={mu:.2f}, sqrt(u_Bon)={c:.4f} | "
        f"EXACT Power={exact_power:.6f} vs Phase1 CLAIMED LB={claimed_lb_buggy:.6f} "
        f"(VIOLATION = {claimed_lb_buggy - exact_power:.6f}!)"
    )

    # Case 1c: Also check SCOUT_REPORT.md L43 unclamped exp(-(c2/sigma - sqrt(r))^2 / 2)
    # When (1-gamma)*mu_min < sigma*sqrt(r), c2/sigma - sqrt(r) < 0, squaring makes exp tiny!
    d, r, n, K, gamma, sigma, mu = 11, 4, 100, 1, 0.5, 1.0, 0.5
    c1 = 0.5 * ((1.0 - gamma) * mu - sigma * math.sqrt(r))
    c2 = (1.0 - gamma) * mu - c1
    print(
        f"  Low-SNR bar_delta_n check (r={r}, gamma={gamma}, mu={mu}): "
        f"c1={c1:.3f} < 0, c2/sigma - sqrt(r)={c2 - math.sqrt(r):.3f} < 0 -> "
        f"unclamped exp(-((c2-sqrt(r))^2)/2) = {math.exp(-0.5*(c2-math.sqrt(r))**2):.4f} (MUST clamp with (.)_+!)"
    )


# =============================================================================
# ATTACK 2: Aggressive Search for 1-Dependent BH FDR > alpha at K = 0 (d >= 2)
#           AND Denominator-|T| BH Failure at K = 0, gamma_1 = 0
# =============================================================================

def exact_bivar_2sided_bh_k0(rho: float, alpha: float) -> float:
    """
    Exact P(R_BH >= 1) for M=2 two-sided Gaussian p-values P_i = 2*Phi(-|G_i|)
    where (G_1, G_2) ~ N(0, [[1, rho], [rho, 1]]).
    R_BH >= 1 iff max(|G_1|, |G_2|) >= c_half OR min(|G_1|, |G_2|) >= c_full,
    where c_half = Phi^{-1}(1 - alpha/4), c_full = Phi^{-1}(1 - alpha/2).
    """
    c_half = float(stats.norm.isf(alpha / 4.0))
    c_full = float(stats.norm.isf(alpha / 2.0))
    # P(R >= 1) = P(|G1|>=c_half or |G2|>=c_half) + P(c_full<=|G1|<c_half, c_full<=|G2|<c_half)
    # = alpha - P(|G1|>=c_half, |G2|>=c_half) + P(c_full<=|G1|<c_half, c_full<=|G2|<c_half)
    if abs(rho) < 1e-12:
        return alpha
    if abs(rho) > 1.0 - 1e-12:
        return alpha
    sd = math.sqrt(1.0 - rho * rho)

    def prob_rect(a: float, b: float) -> float:
        """P(a <= |G1| < b, a <= |G2| < b) by 1D quadrature over G1 in [a, b] (2x by symmetry)."""
        if b == math.inf:
            # Integrate g1 from a to a+12
            grid = np.linspace(a, a + 12.0, 4001)
        else:
            grid = np.linspace(a, b, 2001)
        dg = grid[1] - grid[0]
        # Given G1 = g, G2 ~ N(rho*g, sd^2)
        if b == math.inf:
            p2 = stats.norm.sf((a - rho * grid) / sd) + stats.norm.cdf((-a - rho * grid) / sd)
        else:
            p2 = (
                stats.norm.cdf((b - rho * grid) / sd) - stats.norm.cdf((a - rho * grid) / sd)
                + stats.norm.cdf((-a - rho * grid) / sd) - stats.norm.cdf((-b - rho * grid) / sd)
            )
        return float(2.0 * np.sum(p2 * stats.norm.pdf(grid)) * dg)

    p_both_half = prob_rect(c_half, math.inf)
    p_both_mid = prob_rect(c_full, c_half)
    return alpha - p_both_half + p_both_mid


def attack2_bh_k0_search(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("ATTACK 2: 1-DEPENDENT BH FDR > alpha SEARCH AT K = 0 (denom M_n AND denom |T|)")
    print("=" * 80)

    # 2A. Exact bivariate two-sided Gaussian BH at M=2 (sanity check on non-PRDS violation!)
    print("\n[2A] Exact M=2 correlated two-sided normal BH FDR at K=0 (benchmark for non-PRDS):")
    best_exc = (-1.0, 0.0, 0.0)
    for alpha in [0.05, 0.20, 0.50, 0.70, 0.85, 0.95]:
        best_r = (-1.0, 0.0)
        for rho in np.linspace(0.05, 0.99, 40):
            val = exact_bivar_2sided_bh_k0(rho, alpha)
            if val - alpha > best_r[0]:
                best_r = (val - alpha, rho)
            if val - alpha > best_exc[0]:
                best_exc = (val - alpha, rho, alpha)
        print(f"  alpha={alpha:.2f}: max excess (FDR - alpha) = {best_r[0]:+.6f} at rho={best_r[1]:.3f}")
    print(f"  Overall M=2 bivariate 2-sided normal max excess: {best_exc[0]:+.6f} at rho={best_exc[1]:.3f}, alpha={best_exc[2]:.2f}")

    # 2B. Search actual Eldar et al. discrete 1D BH at K=0 (BOTH block-max Z_j and greedy T)
    # Focus on high-alpha (0.50, 0.70, 0.85) AND standard alpha (0.05, 0.20),
    # and structured bases maximizing adjacent-block correlation WITHOUT killing second peak!
    print("\n[2B] Adversarial search on discrete 1D BH FDR at K=0 (denominator M_n):")
    candidates = [
        ("d=2 box (1,1)/s2", np.array([[1.0], [1.0]]) / math.sqrt(2.0)),
        ("d=2 skew (0.95,0.31)", np.array([[0.95], [math.sqrt(1 - 0.95**2)]])),
        ("d=2 r=2 I_2", np.eye(2)),
        ("d=3 (1,0,1)/s2", np.array([[1.0], [0.0], [1.0]]) / math.sqrt(2.0)),
        ("d=3 (1,1,1)/s3", np.ones((3, 1)) / math.sqrt(3.0)),
        ("d=3 r=2 [e1,e3]", np.array([[1.0, 0.0], [0.0, 0.0], [0.0, 1.0]])),
        ("d=4 (1,0,0,1)/s2", np.array([[1.0], [0.0], [0.0], [1.0]]) / math.sqrt(2.0)),
        ("d=4 box", np.ones((4, 1)) / 2.0),
    ]

    max_fdr_T_excess = -1.0
    max_fdr_Z_excess = -1.0
    best_T_cfg = None
    best_Z_cfg = None

    for name, U in candidates:
        d, r = U.shape
        z_null, _ = estimate_block_null_cdf(U, 1.0, rng, n_mc=400_000)
        for M_n in [2, 3, 5]:
            # Full blocks: m = d * M_n => n = d * M_n + d - 1
            n = d * M_n + d - 1
            m = n - d + 1
            n_sim = 40_000
            Y = rng.normal(0.0, 1.0, size=(n_sim, n))
            S_b, _ = score_map_batch(Y, U)

            # Block maxima Z_j for j=0..M_n-1
            Z_blocks = S_b.reshape(n_sim, M_n, d).max(axis=2)
            P_Z = np.sort(survival_from_sorted(z_null, Z_blocks), axis=1)

            # Vectorized greedy peaks T
            pidx_T, pval_T = greedy_peaks_1d_batch(S_b, d)
            P_T = np.where(pidx_T >= 0, survival_from_sorted(z_null, pval_T), 2.0)

            for alpha in [0.20, 0.50, 0.75, 0.90]:
                # Block-max BH FDR (= P(R >= 1))
                bh_th_Z = (np.arange(1, M_n + 1) * alpha) / M_n
                r_Z = np.any(P_Z <= bh_th_Z[None, :], axis=1)
                fdr_Z = float(np.mean(r_Z))
                se_Z = math.sqrt(fdr_Z * (1.0 - fdr_Z) / n_sim)
                exc_Z = fdr_Z - alpha
                if exc_Z > max_fdr_Z_excess:
                    max_fdr_Z_excess = exc_Z
                    best_Z_cfg = (name, M_n, alpha, fdr_Z, se_Z)

                # Greedy T BH FDR
                r_T = np.any(P_T <= bh_th_Z[None, :], axis=1)
                fdr_T = float(np.mean(r_T))
                se_T = math.sqrt(fdr_T * (1.0 - fdr_T) / n_sim)
                exc_T = fdr_T - alpha
                if exc_T > max_fdr_T_excess:
                    max_fdr_T_excess = exc_T
                    best_T_cfg = (name, M_n, alpha, fdr_T, se_T)

                if exc_Z > 2.5 * se_Z or exc_T > 2.5 * se_T:
                    print(
                        f"  [CANDIDATE!] {name:20s} M_n={M_n} alpha={alpha:.2f}: "
                        f"FDR(Z)={fdr_Z:.5f} ({exc_Z:+.5f}, se={se_Z:.5f}) | "
                        f"FDR(T)={fdr_T:.5f} ({exc_T:+.5f}, se={se_T:.5f})"
                    )

    print(
        f"  Tightest K=0 BH FDR(Z) excess: {best_Z_cfg[0]}, M_n={best_Z_cfg[1]}, alpha={best_Z_cfg[2]:.2f} -> "
        f"FDR(Z)={best_Z_cfg[3]:.5f} (excess={best_Z_cfg[3]-best_Z_cfg[2]:+.5f} +/- {2*best_Z_cfg[4]:.5f})"
    )
    print(
        f"  Tightest K=0 BH FDR(T) excess: {best_T_cfg[0]}, M_n={best_T_cfg[1]}, alpha={best_T_cfg[2]:.2f} -> "
        f"FDR(T)={best_T_cfg[3]:.5f} (excess={best_T_cfg[3]-best_T_cfg[2]:+.5f} +/- {2*best_T_cfg[4]:.5f})"
    )

    # 2C. Exact counterexample to denominator-|T| BH at K=0, gamma_1=0!
    print("\n[2C] Exact counterexample to denominator-|T| BH at K=0, gamma_1(U)=0 (d=2, n=4, U=(1,0)):")
    # S(0)=eps_0^2, S(1)=eps_1^2, S(2)=eps_2^2 i.i.d. chi_1^2; M_n = ceil(3/2) = 2.
    # Block-max p(u) = 1 - (1 - q(u))^2 where q(u) = P(chi_1^2 > u).
    # Let u_1 = p^{-1}(alpha) => q_1 = 1 - sqrt(1 - alpha)
    # Let u_2 = p^{-1}(alpha/2) => q_2 = 1 - sqrt(1 - alpha/2)
    # Event {R(|T|) >= 1}:
    #   Case A: X_1 > max(X_0, X_2) => T = {1} (|T|=1!), threshold is u_1 (p <= alpha)
    #     P(X_1 > max(X_0, X_2) and X_1 >= u_1) = (1/3) * (1 - (1 - q_1)^3) = (1/3) * (1 - (1 - alpha)^(3/2))
    #   Case B: X_1 < max(X_0, X_2) => T = {0, 2} (|T|=2!), thresholds are u_2 (top) and u_1 (second)
    #     Wait: if X_0 >= X_2 and X_0 > X_1, rejected iff X_0 >= u_2 OR X_2 >= u_1!
    #     Exact prob: let U_i = 1 - q(X_i) ~ i.i.d. Unif(0,1), a1 = sqrt(1-alpha), a2 = sqrt(1-alpha/2) (a1 < a2).
    #     Case A: U_1 > max(U_0, U_2) and U_1 >= a1 => integral_{a1}^1 u^2 du = (1 - a1^3)/3.
    #     Case B (2x by symmetry U_0 > max(U_1, U_2)): U_0 >= a2 OR U_2 >= a1.
    #       Complement of (U_0 >= a2 or U_2 >= a1) inside {U_0 > max(U_1, U_2)}:
    #       {U_0 < a2, U_2 < a1, U_1 < U_0, U_2 < U_0}.
    #       Split U_0 in [0, a1] (prob a1^3 / 3) and U_0 in [a1, a2] (int_{a1}^{a2} u * a1 du = a1*(a2^2 - a1^2)/2).
    #     So P(R(|T|) = 0) = (a1^3)/3 + 2 * (a1^3 / 3 + a1*(a2^2 - a1^2)/2) = a1^3 + a1*(a2^2 - a1^2) = a1 * a2^2!
    #     WHOA! Check that closed form: P(R(|T|) = 0) = sqrt(1 - alpha) * (1 - alpha/2)!
    #     So exact FDR(|T|) = 1 - sqrt(1 - alpha) * (1 - alpha/2)!
    #     Compare to alpha: at alpha -> 0, 1 - (1 - alpha/2 - alpha^2/8)(1 - alpha/2) = alpha - alpha^2/8 < alpha!
    #     Wait: what about U=(1,0) at n=4 vs n=5 vs d=3, n=5 (m=3, M_n=1) vs d=3, n=6 (m=4, M_n=2)?!
    #     Let's check BOTH closed form AND MC for d=2,3,4!
    for alpha in [0.05, 0.20, 0.50, 0.80]:
        a1 = math.sqrt(1.0 - alpha)
        a2 = math.sqrt(1.0 - alpha / 2.0)
        fdr_T_exact = 1.0 - a1 * (a2 ** 2)
        # MC verification
        U_unif = rng.uniform(0.0, 1.0, size=(200_000, 3))
        # Case A: col 1 is max
        cA = (U_unif[:, 1] >= U_unif[:, 0]) & (U_unif[:, 1] >= U_unif[:, 2])
        rej_A = cA & (U_unif[:, 1] >= a1)
        # Case B: col 0 or col 2 is max => |T| = 2, values are U_0 and U_2
        mx02 = np.maximum(U_unif[:, 0], U_unif[:, 2])
        mn02 = np.minimum(U_unif[:, 0], U_unif[:, 2])
        rej_B = (~cA) & ((mx02 >= a2) | (mn02 >= a1))
        fdr_T_mc = float(np.mean(rej_A | rej_B))
        # Also compare with M_n = 2 denominator (Case A uses a2 instead of a1!)
        fdr_Mn_mc = float(np.mean((cA & (U_unif[:, 1] >= a2)) | rej_B))
        print(
            f"  d=2, n=4, U=(1,0), alpha={alpha:.2f}: exact FDR(|T|)={fdr_T_exact:.5f} (MC={fdr_T_mc:.5f}) "
            f"{'> alpha!' if fdr_T_exact > alpha else '<= alpha'} | FDR(M_n) MC={fdr_Mn_mc:.5f}"
        )

    # What about d=2, n=6 (m=5, M_n=3) or d=2, n=20 with denominator |T|?!
    # When M_n is larger, E[|T|] ~ (1 - 1/e) * m / ... wait: for d=2 i.i.d. greedy on m points,
    # E[|T|] / m -> (1 - e^{-2})/2 = 0.4323, whereas M_n / m = 0.5000!
    # So |T| is systematically 13.5% SMALLER than M_n! Let's test if FDR(|T|) > alpha for larger n!
    print("\n  Testing denominator-|T| BH at K=0, gamma_1=0 (d=2, U=(1,0)) for larger n (where |T| < M_n):")
    U10 = np.array([[1.0], [0.0]])
    for n_big in [6, 10, 20, 40]:
        d = 2
        m = n_big - d + 1
        M_n = math.ceil(m / d)
        n_sim = 30_000
        # Exact p(u) = 1 - (1 - q(u))^2 = 1 - u_unif^2 where u_unif ~ Unif(0,1) monotonically maps X_i!
        # Let U_i ~ Unif(0,1) represent 1 - q(X_i); larger U_i = larger X_i; p-value = 1 - U_i^2!
        U_mat = rng.uniform(0.0, 1.0, size=(n_sim, m))
        alpha = 0.20
        pidx, pval = greedy_peaks_1d_batch(U_mat, d)
        valid = pidx >= 0
        q_arr = np.sum(valid, axis=1)
        pvals = np.where(valid, 1.0 - pval ** 2, 2.0)
        ranks1 = np.arange(1, M_n + 1)[None, :]
        hits_T = int(np.sum(np.any(pvals <= (ranks1 * alpha) / q_arr[:, None], axis=1)))
        hits_Mn = int(np.sum(np.any(pvals <= (ranks1 * alpha) / M_n, axis=1)))
        print(
            f"  d=2, n={n_big:2d}, m={m:2d}, M_n={M_n:2d}, E[|T|]={np.mean(q_arr):.2f}, alpha={alpha:.2f}: "
            f"MC FDR(|T|)={hits_T/n_sim:.5f} | MC FDR(M_n)={hits_Mn/n_sim:.5f}"
        )


# =============================================================================
# ATTACK 3: BH FDR at K >= 1 when gamma_1(U) = 0 (Greedy Erasure Only, d >= 2)
# =============================================================================

def attack3_bh_fdr_gamma_zero_k_pos(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("ATTACK 3: CAN BH FDR EXCEED alpha WHEN gamma_1(U) = 0 AND K >= 1 (d >= 2)?")
    print("=" * 80)
    # Take d=2, r=1, U=(1,0)^T => S^Y(t) = (mu_t + eps_t)^2 are INDEPENDENT across t!
    # Block-max p(u) = 1 - (1 - q(u))^2 where q(u) = 2*Phi(-sqrt(u)).
    # Try many (n, K, taus, mu, alpha) including moderate mu where true peak can be erased!
    alpha = 0.20
    configs = [
        ("n=4, K=1, tau=[1], mu=1.5", 4, 2, [1], 1.5),
        ("n=4, K=1, tau=[1], mu=3.0", 4, 2, [1], 3.0),
        ("n=4, K=1, tau=[0], mu=1.5", 4, 2, [0], 1.5),
        ("n=4, K=1, tau=[0], mu=10.0", 4, 2, [0], 10.0),
        ("n=5, K=1, tau=[1], mu=2.0", 5, 2, [1], 2.0),
        ("n=5, K=1, tau=[1], mu=10.0", 5, 2, [1], 10.0),
        ("n=6, K=2, tau=[0,2], mu=2.0", 6, 2, [0, 2], 2.0),
        ("n=6, K=2, tau=[1,3], mu=2.0", 6, 2, [1, 3], 2.0),
        ("n=10, K=2, tau=[1,5], mu=2.0", 10, 2, [1, 5], 2.0),
        ("n=10, K=2, tau=[1,5], mu=10.0", 10, 2, [1, 5], 10.0),
        ("n=20, K=1, tau=[9], mu=1.0", 20, 2, [9], 1.0),
        ("n=20, K=1, tau=[9], mu=10.0", 20, 2, [9], 10.0),
        ("d=3, n=9, K=1, tau=[3], mu=2.0", 9, 3, [3], 2.0),
    ]
    for label, n, d, taus, mu in configs:
        m = n - d + 1
        M_n = math.ceil(m / d)
        tau_set = set(taus)
        n_sim = 40_000
        # For U = e_1 in R^d, S^Y(t) = (x_t + eps_t)^2 for t=0..m-1, independent!
        Y = rng.normal(0.0, 1.0, size=(n_sim, m))
        for t in taus:
            Y[:, t] += mu
        S = Y ** 2
        pidx, pval = greedy_peaks_1d_batch(S, d)
        valid = pidx >= 0
        q_vals = np.where(valid, 2.0 * stats.norm.sf(np.sqrt(np.maximum(pval, 0.0))), 2.0)
        p_vals = np.where(valid, 1.0 - (1.0 - q_vals) ** d, 2.0)
        bh_th = (np.arange(1, M_n + 1) * alpha) / M_n
        passed = p_vals <= bh_th[None, :]
        has_any = np.any(passed, axis=1)
        k_hat = np.where(has_any, M_n - np.argmax(passed[:, ::-1], axis=1), 0)
        col_idx = np.arange(M_n)[None, :]
        sel = col_idx < k_hat[:, None]
        is_true = np.isin(pidx, list(tau_set))
        v_arr = np.sum(sel & (~is_true), axis=1)
        r_arr = k_hat
        fdp_arr = v_arr / np.maximum(r_arr, 1)
        emp_fdr = float(np.mean(fdp_arr))
        emp_mfdr = float(np.mean(v_arr) / np.mean(np.maximum(r_arr, 1)))
        se = float(np.std(fdp_arr) / math.sqrt(n_sim))
        print(
            f"  {label:32s} (M_n={M_n:2d}): FDR={emp_fdr:.5f} +/- {2*se:.5f} | "
            f"mFDR={emp_mfdr:.5f} (alpha={alpha:.2f})"
        )


# =============================================================================
# ATTACK 4: Stiefel Manifold Optimization of min_U gamma_exact(U, s_min)
#           Testing Conjecture: 2r >= d + 1 => gamma_exact(U, d) >= 1 ALWAYS!
# =============================================================================

def attack4_bridge_dimension_obstruction(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("ATTACK 4: STIEFEL OPTIMIZATION OF min_U gamma_exact(U, d) AT 2r >= d + 1")
    print("=" * 80)

    def minimize_gamma_exact(d: int, r: int, s_min: int, n_restarts: int = 8) -> tuple[float, float, np.ndarray]:
        best_val = 10.0
        best_g1 = 10.0
        best_U = None

        # Precompute fixed dense sphere for speed inside objective
        if r == 1:
            V_sp = np.array([[1.0]])
        elif r == 2:
            th = np.linspace(0.0, math.pi, 90, endpoint=False)
            V_sp = np.stack([np.cos(th), np.sin(th)], axis=1)
        else:
            r_loc = np.random.default_rng(999)
            V_sp = r_loc.normal(size=(80, r))
            V_sp /= np.linalg.norm(V_sp, axis=1, keepdims=True)

        Ts = {s: shift_matrix(d, s) for s in range(1, d)}
        pairs = [(s1, s2) for s1 in range(1, d) for s2 in range(1, d) if s1 + s2 >= s_min]

        def obj(x: np.ndarray) -> float:
            A = x.reshape(d, r)
            Q, _ = np.linalg.qr(A)
            mats = {s: Q.T @ Ts[s] @ Q for s in range(1, d)}
            val = max(float(np.linalg.norm(mats[s], ord=2)) for s in range(1, d))
            for s1, s2 in pairs:
                A1T = mats[s1].T
                A2T = mats[s2]
                if r == 1:
                    pv = abs(A1T[0, 0]) + abs(A2T[0, 0])
                else:
                    pv = float(np.max(np.linalg.norm(V_sp @ A1T.T, axis=1) + np.linalg.norm(V_sp @ A2T.T, axis=1)))
                if pv > val:
                    val = pv
            return val

        for restart in range(n_restarts):
            x0 = rng.normal(size=d * r)
            res = optimize.minimize(
                obj, x0, method="Powell", options={"maxiter": 60, "ftol": 1e-4, "xtol": 1e-4}
            )
            Q, _ = np.linalg.qr(res.x.reshape(d, r))
            # Exact high-precision evaluation of Q
            inc = compute_exact_incoherence(Q, s_min=s_min, n_sphere=1200)
            if inc["gamma_exact"] < best_val:
                best_val = inc["gamma_exact"]
                best_g1 = inc["gamma_1"]
                best_U = Q
        return best_val, best_g1, best_U

    # Test key boundary pairs (d, r) where 2r == d + 1 AND nearby pairs!
    test_pairs = [
        (3, 2, 3),   # 2r = d+1 = 4, s_min = d = 3
        (3, 2, 4),   # s_min = d+1 = 4
        (3, 2, 5),   # s_min = 2d-1 = 5
        (4, 2, 4),   # 2r = d = 4, s_min = d = 4
        (5, 2, 5),   # 2r = 4 < 6
        (5, 3, 5),   # 2r = d+1 = 6, s_min = d = 5
        (5, 3, 6),   # s_min = d+1 = 6
        (5, 3, 9),   # s_min = 2d-1 = 9
        (6, 3, 6),   # 2r = d = 6, s_min = d = 6
        (7, 4, 7),   # 2r = d+1 = 8, s_min = d = 7
        (7, 4, 13),  # s_min = 2d-1 = 13
    ]
    for d, r, s_min in test_pairs:
        n_rest = 6 if d <= 5 else 4
        ge, g1, U_best = minimize_gamma_exact(d, r, s_min, n_restarts=n_rest)
        rel = "2r=d+1" if 2 * r == d + 1 else ("2r=d" if 2 * r == d else f"2r={2*r}")
        print(
            f"  (d={d}, r={r}, s_min={s_min:2d}) [{rel:6s}]: "
            f"min gamma_exact = {ge:.5f} | at that U, gamma_1 = {g1:.5f} "
            f"{'[>= 1 OBSTRUCTION!]' if ge >= 0.999 else '[< 1 IDENTIFIABLE!]'}"
        )


# =============================================================================
# ATTACK 5: Sharpest FWER & BH-FDR Obstructions (r >= 2, alpha=0.05, Lemma 8a)
# =============================================================================

def attack5_sharpest_fwer_and_bh_fdr(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("ATTACK 5: SHARPEST FWER & BH-FDR OBSTRUCTIONS TO delta_n = 0 (r=1,2 & Lemma 8a)")
    print("=" * 80)

    # 5A. Check minimal r=2 witness at alpha = 0.05 (d=3, r=2, gamma_1 < 1!)
    # Take U in St(3,2) with normal n = (0.3, 0.3, sqrt(1-0.18)) or (0, 1/sqrt2, 1/sqrt2)
    # Specifically U = [e_1, (e_2+e_3)/sqrt2]:
    # Check T_1 U = [0, (e_1+e_2)/sqrt2], U^T T_1 U = [[0, 1/sqrt2], [0, 1/2]] => sigma_1 = sqrt(3/4) = 0.8660 < 1!
    U32 = np.array([[1.0, 0.0], [0.0, 1.0 / math.sqrt(2.0)], [0.0, 1.0 / math.sqrt(2.0)]])
    inc32 = compute_exact_incoherence(U32, s_min=5)
    g1 = inc32["gamma_1"]
    s_star = inc32["s_g1"]
    u_svd, sv, vt_svd = np.linalg.svd(inc32["mats"][s_star])
    v_top = vt_svd[0]
    w_top = u_svd[:, 0]

    d, r, n, alpha, sigma = 3, 2, 11, 0.05, 1.0
    m = n - d + 1  # 9
    M_n = math.ceil(m / d)  # 3
    z_null, _ = estimate_block_null_cdf(U32, sigma, rng, n_mc=300_000)
    u_bon = quantile_from_sorted(z_null, alpha / M_n)
    c_emp = math.sqrt(u_bon)
    c_ub = math.sqrt(r) + math.sqrt(2.0 * math.log(d * M_n / alpha))

    # Optimize mu to maximize BOTH FWER and BH-FDR at K=1, tau_1 = 4!
    print(f"\n[5A] Minimal r=2 (d=3, r=2, gamma_1={g1:.4f} < 1, n={n}, M_n={M_n}, alpha={alpha}):")
    print(f"  sqrt(u_bon) MC = {c_emp:.4f} <= analytic UB = {c_ub:.4f}")
    tau_0 = 4
    for mu in [3.0, 3.8, 4.5, 5.5]:
        n_sim = 20_000
        Y = rng.normal(0.0, sigma, size=(n_sim, n))
        Y[:, tau_0 : tau_0 + d] += mu * (U32 @ v_top)
        S_b, _ = score_map_batch(Y, U32)
        pidx, pval = greedy_peaks_1d_batch(S_b, d)
        valid = pidx >= 0
        det_bon = valid & (pval >= u_bon)
        is_true = pidx == tau_0
        fwer_c = int(np.sum(np.any(det_bon & (~is_true), axis=1)))
        p_vals = np.where(valid, survival_from_sorted(z_null, pval), 2.0)
        bh_th = (np.arange(1, M_n + 1) * alpha) / M_n
        passed = p_vals <= bh_th[None, :]
        has_any = np.any(passed, axis=1)
        kh = np.where(has_any, M_n - np.argmax(passed[:, ::-1], axis=1), 0)
        sel = np.arange(M_n)[None, :] < kh[:, None]
        v_arr = np.sum(sel & (~is_true), axis=1)
        fdr_mean = float(np.mean(v_arr / np.maximum(kh, 1)))
        mfdr_val = float(np.mean(v_arr) / np.mean(np.maximum(kh, 1)))
        print(
            f"  mu={mu:.1f} | MC FWER={fwer_c/n_sim:.5f} | MC BH-FDR={fdr_mean:.5f} | "
            f"MC BH-mFDR={mfdr_val:.5f} (vs alpha={alpha:.2f}!)"
        )

    # 5B. Audit Phase 1 Lemma 8(a) formula for c <= 1 (edge case!) vs c > 1!
    # Lemma 8(a) claims: FWER(u_Bon) >= c_r * Phi(-sqrt((1-g1)/(1+g1))*c - 2*g1/sqrt(1-g1^2))
    # Let's check exact numerical value of the Lemma 8(a) decoupling lower bound!
    print("\n[5B] Audit of Phase 1 Lemma 8(a) decoupling formula across (r, gamma_1, c):")
    for r_t, g1_t, c_t in [(1, 0.5, 3.0), (2, 0.866, 3.5), (2, 0.5, 0.8), (5, 0.5, 3.0)]:
        # True probability of { (g1*c + g_s)^2 > (c + g_0)^2 + W0_perp^2 AND (g1*c + g_s)^2 >= c^2 }
        # via Monte Carlo (500k draws)
        N = 500_000
        g0 = rng.normal(size=N)
        z = rng.normal(size=N)
        gs = g1_t * g0 + math.sqrt(1.0 - g1_t**2) * z
        w0_sq = rng.chisquare(df=r_t - 1, size=N) if r_t > 1 else np.zeros(N)
        lhs = (g1_t * c_t + gs) ** 2
        rhs = (c_t + g0) ** 2 + w0_sq
        p_true = float(np.mean((lhs > rhs) & (lhs >= c_t**2)))
        # Phase 1 Lemma 8(a) analytic formula with c_r = P(chi^2_{r-1} <= 1) * (Phi(-1) - Phi(-2)):
        c_r = (float(stats.chi2.cdf(1.0, df=r_t - 1)) if r_t > 1 else 1.0) * (
            float(stats.norm.cdf(-1.0) - stats.norm.cdf(-2.0))
        )
        arg = -math.sqrt((1.0 - g1_t) / (1.0 + g1_t)) * c_t - 2.0 * g1_t / math.sqrt(1.0 - g1_t**2)
        p_lem8a = c_r * float(stats.norm.cdf(arg))
        # Check if c_t <= 1 breaks the deterministic implication (c+g0)^2 + 1 <= c^2 for g0 in [-2, -1]!
        # At c_t = 0.8, g0 = -1.5: (0.8 - 1.5)^2 + 1 = 1.49 > 0.64 = c_t^2!!
        det_ok = all((c_t + g) ** 2 + (1.0 if r_t > 1 else 0.0) <= c_t ** 2 for g in [-2.0, -1.0])
        print(
            f"  r={r_t}, g1={g1_t:.3f}, c={c_t:.1f}: true_event_prob={p_true:.6f} vs "
            f"Lem8a_bound={p_lem8a:.6f} | det_implication_on_[-2,-1]_holds={det_ok}"
        )


# =============================================================================
# ATTACK 6: Adversarial Stress-Test of Route A AND Route B Bounds
# =============================================================================

def route_a_and_b_bounds(
    n: int, d: int, r: int, K: int, sigma: float, mu_min: float, gamma: float, alpha: float, mode: str = "A"
) -> dict:
    m = n - d + 1
    M_n = math.ceil(m / d)
    if mode == "A":
        sqrt_u_bon = sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(d * M_n / alpha)))
        sqrt_u_bh_K = (
            sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(max(d * M_n / (K * alpha), 1.0))))
            if K >= 1 else sqrt_u_bon
        )
    else:
        sqrt_u_bon = sigma * math.sqrt(2.0 * r * math.log(2.0 * r * d * M_n / alpha))
        sqrt_u_bh_K = (
            sigma * math.sqrt(2.0 * r * math.log(max(2.0 * r * d * M_n / (K * alpha), 1.0)))
            if K >= 1 else sqrt_u_bon
        )

    if K == 0 or m == K or d == 1:
        bar_delta_loc = 0.0
    else:
        n_side = 0 if gamma == 0.0 else min(m - K, 2 * (d - 1) * K)
        n_null = max(0, m - K)
        c1 = 0.5 * ((1.0 - gamma) * mu_min - sigma * math.sqrt(r))
        c2 = (1.0 - gamma) * mu_min - c1
        c3 = mu_min - c1
        if c1 > 0.0 and c2 > sigma * math.sqrt(r) and c3 > sigma * math.sqrt(r):
            p_cen = K * float(stats.norm.sf(c1 / sigma))
            p_side = n_side * math.exp(-0.5 * ((c2 / sigma) - math.sqrt(r)) ** 2)
            p_null = n_null * math.exp(-0.5 * ((c3 / sigma) - math.sqrt(r)) ** 2)
            bar_delta_loc = min(1.0, p_cen + p_side + p_null)
        else:
            bar_delta_loc = 1.0

    delta_fwer = 0.0 if (K == 0 or gamma == 0.0) else bar_delta_loc
    fwer_ub = min(1.0, alpha + delta_fwer)

    if K == 0:
        beta_bon = beta_bh = 0.0
    else:
        # FIXED power tail (without buggy (.)_+ inside Phi(-.))
        beta_bon = min(1.0, bar_delta_loc + K * float(stats.norm.cdf((sqrt_u_bon - mu_min) / sigma)))
        beta_bh = min(1.0, bar_delta_loc + K * float(stats.norm.cdf((sqrt_u_bh_K - mu_min) / sigma)))

    # Route A (Peeling) and Route B (Doob L^2 & Doob Exponential) BH bounds
    fdr_peel = mfdr_peel = fdr_doob_l2 = fdr_doob_exp = mfdr_doob_exp = 1.0
    if K >= 1 and K == M_n:
        fdr_peel = fdr_doob_l2 = fdr_doob_exp = bar_delta_loc
        denom = 1.0 + (K - 1.0) * (1.0 - beta_bh)
        mfdr_peel = mfdr_doob_exp = min(1.0, (M_n * bar_delta_loc) / denom)
    elif K >= 1 and M_n >= 2:
        M_odd = (M_n + 1) // 2
        M_even = M_n // 2
        t0 = K * alpha / M_n
        denom = 1.0 + (K - 1.0) * (1.0 - beta_bh)

        # Route B(a): Doob L^2 maximal inequality (exact form and simplified form)
        fdr_doob_l2 = min(
            1.0,
            alpha * (1.0 + (2.0 / M_n) * (
                math.sqrt(M_odd * (1.0 - t0) / t0) + math.sqrt(M_even * (1.0 - t0) / t0)
            )) + beta_bh,
        )

        # Route B(b): Doob Exponential maximal inequality (optimize eps)
        for eps in np.linspace(0.01, 3.0, 300):
            h_eps = (1.0 + eps) * math.log(1.0 + eps) - eps
            p_exp = min(1.0, math.exp(-M_odd * t0 * h_eps) + math.exp(-M_even * t0 * h_eps))
            p_fail = min(1.0, beta_bh + p_exp)
            base = (1.0 + eps) * alpha
            fdr_doob_exp = min(fdr_doob_exp, min(1.0, base + max(0.0, 1.0 - base) * p_fail))
            mfdr_doob_exp = min(mfdr_doob_exp, min(1.0, base + (M_n * p_fail) / denom))

        # Route A: Geometric peeling Chernoff
        for eps in np.linspace(0.01, 3.0, 300):
            lam = math.sqrt(1.0 + eps) - 1.0
            h_lam = (1.0 + lam) * math.log(1.0 + lam) - lam
            L_peel = max(1, math.ceil(math.log(max(alpha / t0, 1.0)) / math.log(1.0 + lam)))
            p_peel = 0.0
            for ell in range(L_peel):
                b_ell = min(alpha, t0 * ((1.0 + lam) ** (ell + 1)))
                p_peel += math.exp(-M_odd * b_ell * h_lam) + math.exp(-M_even * b_ell * h_lam)
            p_peel = min(1.0, p_peel)
            p_fail = min(1.0, beta_bh + p_peel)
            base = (1.0 + eps) * alpha
            fdr_peel = min(fdr_peel, min(1.0, base + max(0.0, 1.0 - base) * p_fail))
            mfdr_peel = min(mfdr_peel, min(1.0, base + (M_n * p_fail) / denom))

    return {
        "M_n": M_n,
        "fwer_ub": fwer_ub,
        "pow_bon_lb": 1.0 - beta_bon,
        "pow_bh_lb": 1.0 - beta_bh,
        "fdr_peel": fdr_peel,
        "mfdr_peel": mfdr_peel,
        "fdr_doob_l2": fdr_doob_l2,
        "fdr_doob_exp": fdr_doob_exp,
        "mfdr_doob_exp": mfdr_doob_exp,
    }


def attack6_adversarial_stress_test_route_a_b(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("ATTACK 6: ADVERSARIAL STRESS-TEST OF ROUTE A & ROUTE B (WORST-CASE SHAPES & EDGES)")
    print("=" * 80)

    # Construct worst-case adversarial signals:
    # Align a_j with the EXACT worst-case bridge vectors (or top singular vectors)!
    # Test tricky edge cases:
    #   (1) n = 2d (M_n = 2, short final block of size 1!)
    #   (2) d=2 box, s_min=3 (gamma=0.5), worst-case K=1 and K=2, near-critical mu
    #   (3) d=4, r=2, s_min=4 (gamma_exact < 1, tight!), adversarial bridge shapes + 1:10^4 amp ratio
    #   (4) Barker-11, K=40, M_n=80, alpha=0.20 (testing Doob L^2 & Doob Exp vs empirical BH!)
    #   (5) High alpha = 0.85, M_n=3, K=1 (testing extreme alpha boundary!)
    #   (6) M_n=1, n=2d-1 (d=4, n=7, m=4, K=1)

    # Build a d=4, r=2 basis with gamma_ub < 1 at s_min=4? Wait: check if gamma_ub < 1 exists at d=4,r=2,s_min=4!
    # At s_min=2d-1=7, gamma_ub = gamma_1. Let's use s_min=7 for d=4, r=2, and s_min=11 for Barker-11.
    v_barker = np.array([1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1], dtype=float)
    U_barker = (v_barker / np.linalg.norm(v_barker))[:, None]
    U_box2 = np.array([[1.0], [1.0]]) / math.sqrt(2.0)
    U_d4r2, _ = np.linalg.qr(np.array([[1.0, 1.0], [-1.0, 1.0], [1.0, -1.0], [1.0, 1.0]]))
    # Check a low-coh d=6, r=2 basis at s_min=6
    best_U62, best_g62 = None, 2.0
    rloc = np.random.default_rng(101)
    for _ in range(300):
        Q, _ = np.linalg.qr(rloc.normal(size=(6, 2)))
        g = compute_exact_incoherence(Q, s_min=6)["gamma_ub"]
        if g < best_g62:
            best_g62, best_U62 = g, Q

    stress_cases = [
        # (label, U, n, K, s_min, mu_min, alpha, n_trials)
        ("Edge n=2d (M_n=2, |B_2|=1), K=1, mu=10", U_box2, 4, 1, 3, 10.0, 0.05, 4000),
        ("Edge n=2d-1 (M_n=1), d=4 r=2, K=1, mu=12", U_d4r2, 7, 1, 7, 12.0, 0.05, 4000),
        ("High alpha=0.85, d=2, M_n=3, K=1, mu=10", U_box2, 7, 1, 3, 10.0, 0.85, 4000),
        ("Adversarial bridge d=6 r=2 s_min=6, K=4", best_U62, 60, 4, 6, 30.0, 0.05, 1000),
        ("Route B stress: Barker-11, K=40, M_n=80, a=0.20", U_barker, 890, 40, 11, 14.0, 0.20, 400),
        ("Tight-margin FWER: d=2 box, M_n=5, K=2, mu=9.5", U_box2, 11, 2, 3, 9.5, 0.05, 5000),
        ("Tight-margin Power: Barker-11, K=3, mu=6.0", U_barker, 100, 3, 11, 6.0, 0.05, 3000),
    ]

    min_margins = {
        "fwer": (1e9, ""),
        "pow_bon": (1e9, ""),
        "pow_bh": (1e9, ""),
        "fdr_peel": (1e9, ""),
        "fdr_doob_l2": (1e9, ""),
        "fdr_doob_exp": (1e9, ""),
        "mfdr_peel": (1e9, ""),
        "mfdr_doob_exp": (1e9, ""),
    }

    for label, U, n, K, s_min, mu_min, alpha, n_trials in stress_cases:
        d, r = U.shape
        m = n - d + 1
        M_n = math.ceil(m / d)
        inc = compute_exact_incoherence(U, s_min=s_min)
        gamma = inc["gamma_ub"]
        if gamma >= 1.0:
            # Skip if triangle bound >= 1 (use exact check only if gamma < 1)
            print(f"  [SKIP {label}: gamma_ub={gamma:.3f} >= 1]")
            continue

        b = route_a_and_b_bounds(n, d, r, K, 1.0, mu_min, gamma, alpha, mode="A")
        z_null, _ = estimate_block_null_cdf(U, 1.0, rng, n_mc=200_000)
        u_bon = quantile_from_sorted(z_null, alpha / M_n)

        # Adversarial placement: tightly packed at exact s_min!
        taus = [j * s_min for j in range(K)]
        assert taus[-1] < m
        tau_set = set(taus)

        # Adversarial shapes aligned with worst bridge or top singular vector!
        x_clean = np.zeros(n)
        if inc["best_bridge"] is not None:
            s1, s2, v_br = inc["best_bridge"]
            a1 = inc["mats"][s1].T @ v_br
            a2 = inc["mats"][s2] @ v_br
            a1 = a1 / max(np.linalg.norm(a1), 1e-12)
            a2 = a2 / max(np.linalg.norm(a2), 1e-12)
            for j, tau in enumerate(taus):
                a_use = a1 if j % 2 == 0 else a2
                x_clean[tau : tau + d] += mu_min * (U @ a_use)
        else:
            _, _, vt = np.linalg.svd(inc["mats"][inc["s_g1"]])
            v_top = vt[0]
            for tau in taus:
                x_clean[tau : tau + d] += mu_min * (U @ v_top)

        fwer_c = pbon_c = pbh_c = 0
        fdps, vs, rs = [], [], []
        bh_th = (np.arange(1, M_n + 1) * alpha) / M_n
        done = 0
        while done < n_trials:
            bs = min(500, n_trials - done)
            Y = x_clean[None, :] + rng.normal(0.0, 1.0, size=(bs, n))
            S_b, _ = score_map_batch(Y, U)
            pidx, pval = greedy_peaks_1d_batch(S_b, d)
            valid = pidx >= 0
            is_true = np.isin(pidx, list(tau_set))
            det_bon = valid & (pval >= u_bon)
            fwer_c += int(np.sum(np.any(det_bon & (~is_true), axis=1)))
            pbon_c += int(np.sum(np.sum(det_bon & is_true, axis=1) == K))

            p_vals = np.where(valid, survival_from_sorted(z_null, pval), 2.0)
            passed = p_vals <= bh_th[None, :]
            has_any = np.any(passed, axis=1)
            kh = np.where(has_any, M_n - np.argmax(passed[:, ::-1], axis=1), 0)
            sel = np.arange(M_n)[None, :] < kh[:, None]
            v_arr = np.sum(sel & (~is_true), axis=1)
            pbh_c += int(np.sum(np.sum(sel & is_true, axis=1) == K))
            vs.extend(v_arr.tolist())
            rs.extend(kh.tolist())
            fdps.extend((v_arr / np.maximum(kh, 1)).tolist())
            done += bs

        emp = {
            "fwer": fwer_c / n_trials,
            "pow_bon": pbon_c / n_trials,
            "pow_bh": pbh_c / n_trials,
            "fdr": float(np.mean(fdps)),
            "mfdr": float(np.mean(vs) / np.mean(np.maximum(rs, 1))),
        }

        print(f"\n  --- {label} (M_n={M_n}, gamma_ub={gamma:.3f}) ---")
        print(
            f"    FWER={emp['fwer']:.4f} <= {b['fwer_ub']:.5f} (margin={b['fwer_ub']-emp['fwer']:+.5f}) | "
            f"PowBon={emp['pow_bon']:.4f} >= {b['pow_bon_lb']:.5f} (margin={emp['pow_bon']-b['pow_bon_lb']:+.5f})"
        )
        print(
            f"    BH: Pow={emp['pow_bh']:.4f} >= {b['pow_bh_lb']:.5f} | "
            f"FDR={emp['fdr']:.4f} <= [Peel:{b['fdr_peel']:.4f}, DoobL2:{b['fdr_doob_l2']:.4f}, DoobExp:{b['fdr_doob_exp']:.4f}] | "
            f"mFDR={emp['mfdr']:.4f} <= [Peel:{b['mfdr_peel']:.4f}, DoobExp:{b['mfdr_doob_exp']:.4f}]"
        )

        # Update tightest margins
        checks = [
            ("fwer", b["fwer_ub"] - emp["fwer"]),
            ("pow_bon", emp["pow_bon"] - b["pow_bon_lb"]),
            ("pow_bh", emp["pow_bh"] - b["pow_bh_lb"]),
            ("fdr_peel", b["fdr_peel"] - emp["fdr"]),
            ("fdr_doob_l2", b["fdr_doob_l2"] - emp["fdr"]),
            ("fdr_doob_exp", b["fdr_doob_exp"] - emp["fdr"]),
            ("mfdr_peel", b["mfdr_peel"] - emp["mfdr"]),
            ("mfdr_doob_exp", b["mfdr_doob_exp"] - emp["mfdr"]),
        ]
        for k, mg in checks:
            if mg < min_margins[k][0]:
                min_margins[k] = (mg, label)
            se_tol = 0.03
            if mg < -se_tol:
                print(f"    *** ALERT: POSSIBLE BOUND VIOLATION on {k}: margin = {mg:+.5f}! ***")

    print("\n  SUMMARY OF TIGHTEST MARGINS (bound - emp, positive = bound holds):")
    for k, (mg, lbl) in min_margins.items():
        print(f"    {k:15s}: {mg:+.5f}  ({lbl})")


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261201)
    attack1_power_clamp_bug()
    attack2_bh_k0_search(rng)
    attack3_bh_fdr_gamma_zero_k_pos(rng)
    attack4_bridge_dimension_obstruction(rng)
    attack5_sharpest_fwer_and_bh_fdr(rng)
    attack6_adversarial_stress_test_route_a_b(rng)
    print(f"\nTotal runtime: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
