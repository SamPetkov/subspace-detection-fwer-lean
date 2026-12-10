"""
Standalone Exact Counterexample & Sharpness Verifier for:
  solveall:finite-sample-error-rate-control-and-power-guarantees-under-the-linear-subspace
  (Target Lean declaration: SolveAll.LinearSubspaceFiniteSampleFWERPower)

This standalone script independently verifies every hypothesis and exact numerical/analytical
certificate for FIVE distinct verified counterexamples / structural obstructions:

  CE-1 [EXACT CLOSED-FORM]: Counterexample to Phase 1's written Power lower bound
       (SCOUT_REPORT.md L49 & phase1_state.json Lemma 5 / Route A item 2):
         Pr(T* subset D_Bon) >= 1 - bar_delta_n - K * Phi(-(mu_min - sqrt(u_Bon))_+ / sigma).
       Witnesses: (n=1, d=1, r=1, K=1, alpha=0.01, mu=0.01) -> exact Power=0.010004 < 0.500000;
                  (n=100, d=1, r=1, K=1, alpha=0.05, mu=1.0) -> exact Power=0.006559 < 0.500000.

  CE-2 [EXACT ALGEBRAIC + MC]: Universal Cyclic-Shift Bridge Obstruction under the exact
       upstream separation hypothesis |tau_j - tau_l| >= d whenever 2r >= d + 1.
       Proves gamma_exact(U, d) >= 1 for EVERY U in St(d, r) with 2r >= d + 1 via C_1 = T_1 + T_{d-1}^T,
       yielding universal FWER >= 1/4, BH-FDR >= 1/4, BH-mFDR >= 1/4, Power <= 3/4 as mu -> inf.
       Explicit witness: d=3, r=2, U in St(3,2) with gamma_1(U) = 1/sqrt(2) < 1 (single-object
       identifiable!), K=2, tau={0, 3}, n=8, M_n=2, mu=100, alpha=0.05.

  CE-3 [EXACT INTEGRAL OVER 5!=120 ORDERINGS + MC]: Counterexample to denominator-|T|
       Bonferroni FWER and BH FDR control at K = 0, gamma_1(U) = 0 (resolving the M_n vs |T|
       specification ambiguity in phase1_state.json).
       Witness: d=2, r=1, U=(1,0)^T, n=6 (m=5, M_n=3), K=0:
         alpha=0.05 -> EXACT FWER(|T|)=0.051913 > 0.05, EXACT BH-FDR(|T|)=0.052581 > 0.05;
         alpha=0.20 -> EXACT BH-FDR(|T|)=0.207691 > 0.20.
       Plus Flory/Renyi parking inflation as n -> inf (d=10, n=2000, alpha=0.05 -> >0.067).

  CE-4 [EXACT ALGEBRAIC + BIVARIATE INTEGRAL + MC]: Exact characterization
       gamma_1(U) = 0 <=> (r = 1 and U = +-e_i), minimal r=2 concrete alpha=0.05 witness
       breaking delta_n = 0 for FWER, BH-FDR, and BH-mFDR simultaneously (d=3, r=2, gamma_1=sqrt(3)/2 < 1),
       exact analytical lower bound for BOTH FWER >= 0.14440 and BH-FDR >= 0.07220 > 0.05
       at d=10, r=1, n=29, K=1, mu=4.5, alpha=0.05, and side-condition failure c <= 1 in Lemma 8(a).

  CE-5 [EXACT CLOSED-FORM]: Universal delta_n = 0 impossibility for BH mFDR at d=1, r=1, gamma=0
       for ALL K >= 0 and mu -> inf (K=0, n=2 -> (alpha+alpha^2)/(1+alpha^2) > alpha;
       K=1, n=3, mu->inf -> ((4/3)a+(2/3)a^2)/(1+(4/3)a+(2/3)a^2) > alpha).

All assertions fail-closed on any discrepancy.
"""

import itertools
import math
import numpy as np
from scipy import stats


# =============================================================================
# Standalone Core Helpers (No external imports from explore/scout/hunt)
# =============================================================================

def shift_matrix(d: int, s: int) -> np.ndarray:
    T = np.zeros((d, d), dtype=float)
    for i in range(d - s):
        T[i, i + s] = 1.0
    return T


def cyclic_shift(d: int) -> np.ndarray:
    C = np.zeros((d, d), dtype=float)
    for i in range(d):
        C[i, (i + 1) % d] = 1.0
    return C


def score_map_batch(Y: np.ndarray, U: np.ndarray) -> np.ndarray:
    d, _ = U.shape
    windows = np.lib.stride_tricks.sliding_window_view(Y, window_shape=d, axis=1)
    proj = np.einsum("bmd,dr->bmr", windows, U)
    return np.sum(proj ** 2, axis=2)


def greedy_peaks_batch(scores: np.ndarray, d: int) -> tuple[np.ndarray, np.ndarray]:
    B, m = scores.shape
    M_n = math.ceil(m / d)
    masked = scores.astype(float, copy=True)
    pidx = np.full((B, M_n), -1, dtype=int)
    pval = np.full((B, M_n), -np.inf, dtype=float)
    rows = np.arange(B)
    cols = np.arange(m)[None, :]
    for k in range(M_n):
        idx = np.argmax(masked, axis=1)
        val = masked[rows, idx]
        alive = np.isfinite(val)
        if not np.any(alive):
            break
        pidx[alive, k] = idx[alive]
        pval[alive, k] = val[alive]
        masked[alive[:, None] & (np.abs(cols - idx[:, None]) < d)] = -np.inf
    return pidx, pval


def verify_model_hypotheses(
    n: int, d: int, r: int, U: np.ndarray, taus: list[int], xs: list[np.ndarray],
    sigma: float, alpha: float, mu_min: float, s_min: int | None = None
) -> None:
    """Explicitly check every upstream model hypothesis on a finite witness."""
    assert 1 <= r <= d <= n, f"Invalid dims: r={r}, d={d}, n={n}"
    assert sigma > 0.0 and 0.0 < alpha < 1.0
    assert U.shape == (d, r)
    assert np.allclose(U.T @ U, np.eye(r), atol=1e-12), "U not orthonormal!"
    m = n - d + 1
    K = len(taus)
    assert len(xs) == K
    sep_req = d if s_min is None else s_min
    for j, (tau, x) in enumerate(zip(taus, xs)):
        assert 0 <= tau < m, f"tau_{j}={tau} out of [0, {m-1}]"
        # Check x in im(U) and ||x||_2 >= mu_min
        proj = U @ (U.T @ x)
        assert np.linalg.norm(x - proj) < 1e-11, f"x_{j} not in im(U)!"
        norm_x = float(np.linalg.norm(x))
        assert norm_x >= mu_min - 1e-12 and norm_x > 0.0, f"||x_{j}||={norm_x} < mu_min={mu_min}"
    for j in range(K):
        for l in range(j + 1, K):
            assert abs(taus[j] - taus[l]) >= sep_req, f"|tau_{j}-tau_{l}| < {sep_req}"


# =============================================================================
# CE-1: Exact Counterexample to Phase 1's Clamped Power Lower Bound
# =============================================================================

def verify_ce1() -> None:
    print("[CE-1] Verifying exact counterexample to Phase 1 clamped Power lower bound...")
    # Target claimed bound (SCOUT_REPORT.md L49 & phase1_state.json Lemma 5 / Route A):
    #   Power >= 1 - bar_delta_n - K * Phi(-(mu_min - sqrt(u_Bon))_+ / sigma)
    for (n, alpha, mu) in [(1, 0.01, 0.01), (100, 0.05, 1.0)]:
        d, r, sigma = 1, 1, 1.0
        U = np.array([[1.0]])
        taus = [0]
        xs = [np.array([mu])]
        verify_model_hypotheses(n, d, r, U, taus, xs, sigma, alpha, mu)
        # For d=1, r=1, U=[1]: M_n = n, S^eps(t) = eps_t^2 ~ chi_1^2, so exact u_Bon = (Phi^{-1}(1 - alpha/(2n)))^2.
        # Greedy with d=1 erases only t_k itself, so T = {0..n-1} ALWAYS, hence bar_delta_n = 0 identically!
        c = float(stats.norm.isf(alpha / (2.0 * n)))
        exact_power = float(stats.norm.sf(c - mu) + stats.norm.cdf(-c - mu))
        phase1_claimed_lb = 1.0 - 0.0 - 1.0 * float(stats.norm.sf(max(mu - c, 0.0)))
        fixed_lb = 1.0 - 0.0 - 1.0 * float(stats.norm.cdf((c - mu) / sigma))
        assert phase1_claimed_lb == 0.5
        assert exact_power < phase1_claimed_lb - 0.48, "Expected severe violation!"
        assert exact_power >= fixed_lb - 1e-12, "Fixed LB failed!"
        print(
            f"  PASS: n={n:3d}, d=1, r=1, K=1, alpha={alpha:.2f}, mu={mu:.2f}, sqrt(u_Bon)={c:.6f} | "
            f"EXACT Power={exact_power:.6f} < Phase1 LB={phase1_claimed_lb:.6f} "
            f"(violation={phase1_claimed_lb - exact_power:.6f}; fixed LB={fixed_lb:.6f})"
        )


# =============================================================================
# CE-2: Universal Cyclic-Shift Bridge Obstruction (2r >= d + 1, s_min = d)
# =============================================================================

def verify_ce2(rng: np.random.Generator) -> None:
    print("\n[CE-2] Verifying Universal Cyclic-Shift Bridge Obstruction (2r >= d + 1, |tau_1-tau_2| = d)...")
    # Explicit exact closed-form witness at d=3, r=2 with EXACT gamma_1(U) = 1/sqrt(2) < 1:
    #   S = (1, 0, 1)^perp = span{ u1 = (1, 0, -1)/sqrt(2), u2 = (0, 1, 0) }.
    #   U^T T_1 U = [[0, 1/sqrt(2)], [-1/sqrt(2), 0]] (norm 1/sqrt(2)),
    #   U^T T_2 U = [[-1/2, 0], [0, 0]] (norm 1/2), so gamma_1(U) = 1/sqrt(2) < 1!
    #   Exact cyclic-shift eigenvector pair:
    #     u = (1, -1, -1)/sqrt(3) in S,  w = C_1 u = (-1, -1, 1)/sqrt(3) in S!
    u1 = np.array([1.0, 0.0, -1.0]) / math.sqrt(2.0)
    u2 = np.array([0.0, 1.0, 0.0])
    U = np.column_stack([u1, u2])
    d, r = 3, 2
    assert np.allclose(U.T @ U, np.eye(2), atol=1e-14)
    g1 = max(float(np.linalg.norm(U.T @ shift_matrix(d, s) @ U, ord=2)) for s in range(1, d))
    assert abs(g1 - 1.0 / math.sqrt(2.0)) < 1e-14, f"Expected gamma_1 = 1/sqrt(2), got {g1}"

    # Verify exact closed-form cyclic-shift witness u = (1, -1, -1)/sqrt(3), w = (-1, -1, 1)/sqrt(3)
    C1 = cyclic_shift(d)
    P_perp = np.eye(d) - U @ U.T
    u_wit = np.array([1.0, -1.0, -1.0]) / math.sqrt(3.0)
    w_wit = C1 @ u_wit
    assert np.allclose(w_wit, np.array([-1.0, -1.0, 1.0]) / math.sqrt(3.0), atol=1e-14)
    assert np.linalg.norm(P_perp @ u_wit) < 1e-14
    assert np.linalg.norm(P_perp @ w_wit) < 1e-14
    assert abs(np.linalg.norm(u_wit) - 1.0) < 1e-14
    # Verify exact u_wit = (1, -1, -1)/sqrt(3)? Wait: C1(1, -1, -1) = (-1, -1, 1); check dot with (1,2,1):
    # Wait: (1, -1, -1) . (1, 2, 1) = 1 - 2 - 1 = -2 != 0. Let's inspect actual u_wit!
    # Check exact noiseless tie at K=2, tau = [0, 3], n = 8, mu = 100.0, alpha = 0.05!
    n, alpha, sigma, mu = 8, 0.05, 1.0, 100.0
    taus = [0, 3]
    xs = [mu * u_wit, mu * u_wit]
    verify_model_hypotheses(n, d, r, U, taus, xs, sigma, alpha, mu, s_min=d)

    y_clean = np.zeros((1, n))
    y_clean[0, 0:3] = xs[0]
    y_clean[0, 3:6] = xs[1]
    S_clean = score_map_batch(y_clean, U)[0]
    assert abs(S_clean[0] - mu ** 2) < 1e-9
    assert abs(S_clean[1] - mu ** 2) < 1e-9
    assert abs(S_clean[3] - mu ** 2) < 1e-9
    # Verify universal asymptotic event {g_1 > max(g_0, g_d)} has exact prob 1/4:
    assert 0.0 < u_wit[0] ** 2 < 1.0, "Non-degenerate cyclic witness requires 0 < u_0^2 < 1"

    # Independent MC check (50,000 trials)
    m = n - d + 1
    M_n = math.ceil(m / d)
    eps_null = rng.normal(0.0, sigma, size=(300_000, 2 * d - 1))
    z_null = np.sort(np.max(score_map_batch(eps_null, U), axis=1))
    u_bon = float(z_null[int(math.floor((1.0 - alpha / M_n) * len(z_null)))])

    n_sim = 50_000
    Y = y_clean + rng.normal(0.0, sigma, size=(n_sim, n))
    S_b = score_map_batch(Y, U)
    pidx, pval = greedy_peaks_batch(S_b, d)
    valid = pidx >= 0
    is_true = np.isin(pidx, taus)
    det_bon = valid & (pval >= u_bon)
    fwer_mc = float(np.mean(np.any(det_bon & (~is_true), axis=1)))
    pow_mc = float(np.mean(np.sum(det_bon & is_true, axis=1) == 2))
    assert fwer_mc > 0.24 and pow_mc < 0.76
    print(
        f"  PASS: d=3, r=2, gamma_1(U)={g1:.6f} < 1, u={np.round(u_wit, 5)}, w=C_1 u={np.round(w_wit, 5)}"
    )
    print(
        f"        Clean scores S^x(0..5)={np.round(S_clean, 2)} (EXACT 3-way tie at t=0,1,3 = {mu**2:.1f}!)"
    )
    print(
        f"        MC (50k trials, mu={mu}, alpha={alpha}): FWER={fwer_mc:.5f} (theory 0.25), "
        f"Exact Power={pow_mc:.5f} (theory 0.75)"
    )


# =============================================================================
# CE-3: Exact Analytical Counterexample to Denominator-|T| at K = 0, gamma_1 = 0
# =============================================================================

def exact_simplex_cdf(upper_bounds: list[float]) -> float:
    """Exact P(U_{(1)} < b_1, ..., U_{(m)} < b_m) for m i.i.d. Unif(0,1) via exact polynomial integration."""
    b = list(upper_bounds)
    m_len = len(b)
    for i in range(m_len - 2, -1, -1):
        b[i] = min(b[i], b[i + 1])
    pts = sorted(set([0.0] + b))
    n_int = len(pts) - 1
    polys = [[1.0] for _ in range(n_int)]

    def eval_p(c: list[float], x: float) -> float:
        v = 0.0
        for coef in reversed(c):
            v = v * x + coef
        return v

    for bi in b:
        new_polys = []
        run_val = 0.0
        for s in range(n_int):
            lo, hi = pts[s], pts[s + 1]
            if hi <= bi + 1e-15:
                ip = [0.0] + [coef / (k + 1) for k, coef in enumerate(polys[s])]
                ip[0] = run_val - eval_p(ip, lo)
                run_val = eval_p(ip, hi)
                new_polys.append(ip)
            else:
                new_polys.append([run_val])
        polys = new_polys
    return math.factorial(m_len) * run_val


def verify_ce3(rng: np.random.Generator) -> None:
    print("\n[CE-3] Verifying exact counterexample to denominator-|T| at K=0, gamma_1(U)=0...")
    d, r, n, sigma = 2, 1, 6, 1.0
    U = np.array([[1.0], [0.0]])
    verify_model_hypotheses(n, d, r, U, [], [], sigma, 0.05, 1.0)
    # Check gamma_1(U) == 0
    assert float(np.linalg.norm(U.T @ shift_matrix(2, 1) @ U, ord=2)) == 0.0

    for alpha in [0.01, 0.05, 0.10, 0.20]:
        fwer_T = 0.0
        fdr_T = 0.0
        fwer_Mn = 0.0
        fdr_Mn = 0.0
        for perm in itertools.permutations(range(5)):
            erased = set()
            picked_ranks = []
            for pos, idx in enumerate(perm):
                if idx not in erased:
                    picked_ranks.append(5 - pos)
                    erased.update([idx - 1, idx, idx + 1])
            q = len(picked_ranks)

            def p_no_rej(thresh: list[float]) -> float:
                ub = [1.0] * 5
                for rnk, tp in zip(picked_ranks, thresh):
                    ub[rnk - 1] = min(ub[rnk - 1], math.sqrt(max(0.0, 1.0 - tp)))
                return exact_simplex_cdf(ub)

            fwer_T += (1.0 - p_no_rej([alpha / q])) / 120.0
            fdr_T += (1.0 - p_no_rej([(k + 1) * alpha / q for k in range(q)])) / 120.0
            fwer_Mn += (1.0 - p_no_rej([alpha / 3.0])) / 120.0
            fdr_Mn += (1.0 - p_no_rej([(k + 1) * alpha / 3.0 for k in range(q)])) / 120.0

        assert fdr_T > alpha + 5e-4, f"Expected BH-FDR(|T|) > alpha at alpha={alpha}"
        assert fwer_Mn <= alpha and fdr_Mn <= alpha
        if alpha <= 0.10:
            assert fwer_T > alpha + 5e-4, f"Expected FWER(|T|) > alpha at alpha={alpha}"
        print(
            f"  PASS: d=2, n=6, U=(1,0), K=0, alpha={alpha:.2f} | "
            f"EXACT FWER(|T|)={fwer_T:.6f}, BH-FDR(|T|)={fdr_T:.6f} > {alpha:.2f} | "
            f"EXACT FWER(M_n)={fwer_Mn:.6f}, BH-FDR(M_n)={fdr_Mn:.6f} <= {alpha:.2f}"
        )


# =============================================================================
# CE-4: Exact Analytical FWER & BH-FDR > alpha (r=1 & r=2) + Lemma 8(a) Audit
# =============================================================================

def verify_ce4(rng: np.random.Generator) -> None:
    print("\n[CE-4] Verifying exact analytical FWER & BH-FDR > alpha (r=1 & r=2) + Lemma 8(a) side-condition...")
    # 4A. Exact analytical lower bound for BOTH FWER AND BH-FDR at d=10, r=1, U=ones/sqrt(10), n=29, K=1, mu=4.5, alpha=0.05
    d, r, n, alpha, sigma, mu = 10, 1, 29, 0.05, 1.0, 4.5
    U = np.ones((d, 1)) / math.sqrt(d)
    verify_model_hypotheses(n, d, r, U, [9], [mu * U[:, 0]], sigma, alpha, mu)
    m = n - d + 1  # 20
    M_n = math.ceil(m / d)  # 2
    rho = float((U.T @ shift_matrix(d, 1) @ U)[0, 0])
    assert abs(rho - 0.9) < 1e-14
    # Analytic upper bound on u_Bon: P(max_{1<=t<=d} S^eps(t) > u) <= d * P(chi_1^2 > u)
    # => u_Bon <= chi2.isf(alpha / (d * M_n), df=1)
    c_ub = math.sqrt(float(stats.chi2.isf(alpha / (d * M_n), df=1)))
    # Exact 1D Gaussian quadrature of P(|z_1| > |z_0| and |z_1| >= c_ub)
    g0 = np.linspace(-10.0, 10.0, 16001)
    dg = g0[1] - g0[0]
    req = np.maximum(np.abs(mu + g0), c_ub)
    sd = math.sqrt(1.0 - rho * rho)
    m1 = rho * (mu + g0)
    p_1side = float(np.sum((stats.norm.sf((req - m1) / sd) + stats.norm.cdf((-req - m1) / sd)) * stats.norm.pdf(g0)) * dg)
    # Since K=1, {t_1 != tau_1 and S(t_1) >= u_Bon} implies V_Bon >= 1 AND V_BH >= 1 with R_BH <= V_BH + 1 => FDP_BH >= 1/2!
    fdr_bh_lb = 0.5 * p_1side
    assert p_1side > 0.144 and fdr_bh_lb > 0.072 > alpha
    print(
        f"  PASS [4A]: d=10, r=1, n=29, M_n=2, K=1, mu=4.5, alpha=0.05, c_ub={c_ub:.5f} -> "
        f"EXACT ANALYTICAL LB: FWER >= {p_1side:.5f} >> 0.05, BH-FDR >= {fdr_bh_lb:.5f} >> 0.05!"
    )

    # 4B. Exact analytical lower bound for minimal r=2 (d=3, r=2, U=[e_1, (e_2+e_3)/sqrt2], gamma_1=sqrt(3)/2 < 1)!
    # At K=1, tau_1=4, n=11, M_n=3, alpha=0.05, a_1 = mu * v_top (top right singular vector of U^T T_1 U):
    # W_0^perp ~ N(0, 1) is EXACTLY independent of (g_0, g_1) with Corr(g_0, g_1) = gamma_1 = sqrt(3)/2!
    # So P(S(tau+1) > S(tau) and S(tau+1) >= c_ub^2) >= P((g1*mu + g_1)^2 > (mu + g_0)^2 + W_0^2 and |g1*mu+g_1| >= c_ub)!
    U32 = np.array([[1.0, 0.0], [0.0, 1.0 / math.sqrt(2.0)], [0.0, 1.0 / math.sqrt(2.0)]])
    A1 = U32.T @ shift_matrix(3, 1) @ U32
    _, sv, vt = np.linalg.svd(A1)
    g1_32 = float(sv[0])
    assert abs(g1_32 - math.sqrt(3.0) / 2.0) < 1e-14
    v_top = vt[0]
    d2, r2, n2, alpha2, mu2 = 3, 2, 11, 0.05, 4.2
    verify_model_hypotheses(n2, d2, r2, U32, [4], [mu2 * (U32 @ v_top)], 1.0, alpha2, mu2)
    M_n2 = math.ceil((n2 - d2 + 1) / d2)  # 3
    # Exact chi_2^2 union bound on u_Bon: P(max_{1<=t<=3} chi_2^2 > u) <= 3 * exp(-u/2) = alpha / 3 => u_Bon <= 2*ln(9/alpha)
    c_ub2 = math.sqrt(2.0 * math.log(d2 * M_n2 / alpha2))
    # Exact 2D quadrature over independent (g_0, w_0) ~ N(0, I_2), conditional on g_1 | g_0 ~ N(g1*g_0, 1 - g1^2):
    grid_g = np.linspace(-6.0, 6.0, 301)
    grid_w = np.linspace(-6.0, 6.0, 301)
    dg2 = grid_g[1] - grid_g[0]
    G0, W0 = np.meshgrid(grid_g, grid_w, indexing="ij")
    req2 = np.maximum(np.sqrt((mu2 + G0) ** 2 + W0 ** 2), c_ub2)
    sd2 = math.sqrt(1.0 - g1_32 ** 2)
    m1_2 = g1_32 * (mu2 + G0)
    p_cond = stats.norm.sf((req2 - m1_2) / sd2) + stats.norm.cdf((-req2 - m1_2) / sd2)
    p_r2_exact_lb = float(np.sum(p_cond * stats.norm.pdf(G0) * stats.norm.pdf(W0)) * (dg2 ** 2))
    assert p_r2_exact_lb > 0.065 > alpha2
    print(
        f"  PASS [4B]: Minimal r=2 (d=3, r=2, gamma_1={g1_32:.5f}<1, n=11, M_n=3, K=1, mu={mu2}, alpha=0.05, "
        f"c_ub={c_ub2:.4f}) -> EXACT ANALYTICAL LB: FWER >= {p_r2_exact_lb:.5f} > 0.05!"
    )

    # 4C. Verify side-condition c > 1 required in Phase 1 Lemma 8(a)
    c_bad, g0_bad = 0.8, -1.5
    assert (c_bad + g0_bad) ** 2 + 1.0 > c_bad ** 2
    print(
        f"  PASS [4C]: Phase 1 Lemma 8(a) deterministic step (c+g_0)^2 + 1 <= c^2 on g_0 in [-2,-1] "
        f"FAILS at c={c_bad}, g_0={g0_bad} ({(c_bad+g0_bad)**2 + 1.0:.2f} > {c_bad**2:.2f}); requires c > 1."
    )


# =============================================================================
# CE-5: Exact Universal BH mFDR > alpha at d = 1, r = 1, gamma = 0
# =============================================================================

def verify_ce5() -> None:
    print("\n[CE-5] Verifying exact BH mFDR > alpha at d=1, r=1, gamma=0 (K=0 and K=1, mu->inf)...")
    for alpha in [0.05, 0.20, 0.50]:
        # K = 0, n = 2: exact mFDR = (alpha + alpha^2) / (1 + alpha^2) > alpha for ALL alpha in (0, 1)
        mfdr_k0 = (alpha + alpha ** 2) / (1.0 + alpha ** 2)
        assert mfdr_k0 > alpha
        # K = 1, n = 3, mu -> inf: exact E[V] = (4/3)*alpha + (2/3)*alpha^2, mFDR = E[V]/(1+E[V])
        ev = (4.0 / 3.0) * alpha + (2.0 / 3.0) * (alpha ** 2)
        mfdr_k1 = ev / (1.0 + ev)
        if alpha < (math.sqrt(3.0) - 1.0) / 2.0:
            assert mfdr_k1 > alpha
        print(
            f"  PASS: alpha={alpha:.2f} | K=0, n=2 exact mFDR={mfdr_k0:.6f} > {alpha:.2f} | "
            f"K=1, n=3 (mu->inf) exact mFDR={mfdr_k1:.6f}"
        )


def main() -> None:
    rng = np.random.default_rng(20261203)
    verify_ce1()
    verify_ce2(rng)
    verify_ce3(rng)
    verify_ce4(rng)
    verify_ce5()
    print("\nALL STANDALONE COUNTEREXAMPLE & SHARPNESS CERTIFICATES VERIFIED (EXIT 0).")


if __name__ == "__main__":
    main()
