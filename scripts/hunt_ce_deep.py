"""
Deep-Dive Adversarial Verification Script (Leads A, B, C):
  LEAD A: Verify the universal cyclic-shift theorem:
            2r >= d + 1 => gamma_exact(U, d) >= 1, FWER >= 1/4, Power <= 3/4 as mu -> inf
          across ALL (d, r) with 2r >= d + 1, AND check whether 2r = d IS identifiable
          at s_min = d (specifically d=4,r=2; d=6,r=3; d=8,r=4).
  LEAD B: Exact analytical computation (over all 5! = 120 permutations) of
          denominator-|T| BH FDR and Bonferroni FWER at d=2, n=6, m=5, U=(1,0), K=0
          (proving exact FDR(|T|) > alpha EVEN at K=0, gamma_1(U)=0!), plus Flory/Renyi
          asymptotic limit check for d=2 and d=10.
  LEAD C: High-precision hunt for 1-dependent BH FDR(M_n) > alpha at K=0 for M_n >= 3
          with mixed-sign autocorrelation bases (Barker / alternating / random Stiefel).
"""

import itertools
import math
import time
import numpy as np
from scipy import stats, optimize

from hunt_ce import (
    shift_matrix,
    compute_exact_incoherence,
    score_map_batch,
    greedy_peaks_1d_batch,
    estimate_block_null_cdf,
    survival_from_sorted,
    quantile_from_sorted,
)


# =============================================================================
# LEAD A: Universal Cyclic-Shift Bridge Obstruction for 2r >= d + 1
#         AND Exact Threshold Check at 2r = d (d=4,6,8)
# =============================================================================

def cyclic_shift_matrix(d: int, s: int = 1) -> np.ndarray:
    """(C_s v)_i = v_{(i + s) mod d}. Note C_1 = T_1 + T_{d-1}^T."""
    C = np.zeros((d, d), dtype=float)
    for i in range(d):
        C[i, (i + s) % d] = 1.0
    return C


def construct_cyclic_bridge_witness(U: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    Given U in St(d, r) with 2r >= d + 1, constructively find unit u, w in im(U)
    such that C_1 u = w (equivalently T_1 u + T_{d-1}^T u = w).
    Proof: (I - U U^T) C_1 U is a d x r matrix of rank <= d - r < r, so ker != {0}.
    """
    d, r = U.shape
    assert 2 * r >= d + 1
    C1 = cyclic_shift_matrix(d, 1)
    P_perp = np.eye(d) - U @ U.T
    M = P_perp @ C1 @ U
    _, svals, vt = np.linalg.svd(M)
    assert svals[-1] < 1e-11, f"Expected zero singular value, got {svals[-1]}"
    a = vt[-1]
    a /= np.linalg.norm(a)
    u = U @ a
    w = C1 @ u
    assert abs(np.linalg.norm(u) - 1.0) < 1e-12
    assert abs(np.linalg.norm(w) - 1.0) < 1e-12
    assert np.linalg.norm(P_perp @ w) < 1e-11
    return u, w


def lead_a_cyclic_bridge_theorem(rng: np.random.Generator) -> None:
    print("=" * 80)
    print("LEAD A: UNIVERSAL CYCLIC-SHIFT BRIDGE OBSTRUCTION (2r >= d + 1, s_min = d)")
    print("=" * 80)

    # A1. Test constructive theorem across 200 random subspaces for each (d, r) with 2r = d + 1
    for d, r in [(3, 2), (5, 3), (7, 4), (9, 5)]:
        max_err = 0.0
        for _ in range(50):
            Q, _ = np.linalg.qr(rng.normal(size=(d, r)))
            u, w = construct_cyclic_bridge_witness(Q)
            # Check exact noiseless score at tau_1=0, tau_2=d, bridge t=1
            y = np.zeros((1, 2 * d))
            y[0, 0:d] = u
            y[0, d : 2 * d] = u
            S, _ = score_map_batch(y, Q)
            err = max(abs(S[0, 0] - 1.0), abs(S[0, 1] - 1.0), abs(S[0, d] - 1.0))
            max_err = max(max_err, err)
        print(f"  (d={d}, r={r}) [2r=d+1]: 50/50 random U in St({d},{r}) verified exact S^x(0)=S^x(1)=S^x({d})=1 (max_err={max_err:.2e})")

    # A2. Monte Carlo verification of universal FWER >= 1/4, Power <= 3/4, BH-FDR >= 1/4
    #     at an IDENTIFIABLE-FOR-SINGLE-OBJECT subspace (d=3, r=2, optimal gamma_1 = 0.618034 < 1!)
    #     Find the exact optimal U in St(3,2) minimizing gamma_1 (normal proportional to (1, phi, 1)?)
    #     Let's check normal n = (1, c, 1) / norm:
    best_g1 = 2.0
    best_U32 = None
    for c in np.linspace(-3.0, 3.0, 601):
        nvec = np.array([1.0, c, 1.0])
        nvec /= np.linalg.norm(nvec)
        e_ref = np.array([1.0, 0.0, 0.0]) if abs(nvec[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
        u1 = np.cross(nvec, e_ref)
        u1 /= np.linalg.norm(u1)
        u2 = np.cross(nvec, u1)
        U32 = np.column_stack([u1, u2])
        g1 = compute_exact_incoherence(U32, s_min=5)["gamma_1"]
        if g1 < best_g1:
            best_g1 = g1
            best_U32 = U32
    u_wit, w_wit = construct_cyclic_bridge_witness(best_U32)
    print(f"\n  Optimal single-shift U in St(3,2): gamma_1 = {best_g1:.6f} (golden ratio 1/phi = {(math.sqrt(5)-1)/2:.6f}!)")
    print(f"  Constructed cyclic bridge unit vector u = {np.round(u_wit, 5)}, w = C_1 u = {np.round(w_wit, 5)}")

    # Simulate K=2 at tau_1 = 0, tau_2 = 3 in n = 8 (m = 6, M_n = 2) with HUGE mu = 100, alpha = 0.05!
    d, r, n, alpha, mu = 3, 2, 8, 0.05, 100.0
    m = n - d + 1
    M_n = math.ceil(m / d)
    z_null, _ = estimate_block_null_cdf(best_U32, 1.0, rng, n_mc=300_000)
    u_bon = quantile_from_sorted(z_null, alpha / M_n)

    n_sim = 40_000
    x_clean = np.zeros(n)
    x_clean[0:d] = mu * u_wit
    x_clean[d : 2 * d] = mu * u_wit
    Y = x_clean[None, :] + rng.normal(0.0, 1.0, size=(n_sim, n))
    S_b, _ = score_map_batch(Y, best_U32)
    pidx, pval = greedy_peaks_1d_batch(S_b, d)
    valid = pidx >= 0
    is_true = np.isin(pidx, [0, d])
    det_bon = valid & (pval >= u_bon)
    fwer_mc = float(np.mean(np.any(det_bon & (~is_true), axis=1)))
    pow_mc = float(np.mean(np.sum(det_bon & is_true, axis=1) == 2))

    # BH FDR and mFDR
    p_vals = np.where(valid, survival_from_sorted(z_null, pval), 2.0)
    bh_th = (np.arange(1, M_n + 1) * alpha) / M_n
    passed = p_vals <= bh_th[None, :]
    kh = np.where(np.any(passed, axis=1), M_n - np.argmax(passed[:, ::-1], axis=1), 0)
    sel = np.arange(M_n)[None, :] < kh[:, None]
    v_bh = np.sum(sel & (~is_true), axis=1)
    fdr_bh = float(np.mean(v_bh / np.maximum(kh, 1)))
    mfdr_bh = float(np.mean(v_bh) / np.mean(np.maximum(kh, 1)))
    pow_bh = float(np.mean(np.sum(sel & is_true, axis=1) == 2))
    print(f"  MC (40k trials, K=2 at tau={{0,3}}, mu={mu}, alpha={alpha}, n={n}, M_n={M_n}):")
    print(f"    Bonferroni: FWER = {fwer_mc:.5f} (exact theory >= 0.25!), Exact Power = {pow_mc:.5f} (<= 0.75!)")
    print(f"    BH        : FDR  = {fdr_bh:.5f}, mFDR = {mfdr_bh:.5f}, Exact Power = {pow_bh:.5f}")

    # A3. Check whether 2r = d IS identifiable at s_min = d for d=4, 6, 8!
    # Notice: for d=2, r=1, U = [e_1] has gamma_exact(U, 2) = 0 < 1!
    # What about d=4, r=2: try block-sparse / localized / random / optimized bases!
    # WAIT: For ANY even d = 2k and r = k, what if we take U = [e_0, e_2, ..., e_{2k-2}]?
    # No, T_2 e_2 = e_0 => gamma_1 = 1!
    # What about U = [e_0, e_1, ..., e_{k-1}]? No, T_1 e_1 = e_0 => gamma_1 = 1!
    # Try high-restarts / random + coordinate-descent / structured bases for (d=6, r=3, s_min=6) and (d=8, r=4, s_min=8)!
    print("\n  Checking whether 2r = d is identifiable at s_min = d (d=2, 4, 6, 8):")
    for d_ev in [2, 4, 6, 8]:
        r_ev = d_ev // 2
        best_ge = 10.0
        best_g1_ev = 10.0
        # Try 300 random Stiefel + structured (e.g. DCT/Vandermonde/Fibonacci-like) + Powell polish on top 3
        cands = []
        for _ in range(300):
            Q, _ = np.linalg.qr(rng.normal(size=(d_ev, r_ev)))
            inc = compute_exact_incoherence(Q, s_min=d_ev, n_sphere=120)
            cands.append((inc["gamma_exact"], Q))
        # Also try localized-center + alternating sign bases
        for kind in range(5):
            idx_k = np.arange(d_ev)[:, None]
            j_k = np.arange(r_ev)[None, :]
            if kind == 0:
                A = np.cos(math.pi * (idx_k + 0.5) * (d_ev - r_ev + j_k) / d_ev)
            elif kind == 1:
                A = np.sin(math.pi * (idx_k + 1.0) * (j_k + 1.0) / (d_ev + 1.0)) * ((-1.0) ** idx_k)
            elif kind == 2:
                # Random Rademacher
                A = rng.choice([-1.0, 1.0], size=(d_ev, r_ev))
            elif kind == 3:
                # Sparse support on first d-1? Wait: if supported on first d-1, 2r = d > (d-1) => 2r = (d-1)+1 => cyclic bridge!
                # Try Legendre-like polynomials modulated by (-1)^i
                t_grid = np.linspace(-1.0, 1.0, d_ev)[:, None]
                A = (t_grid ** j_k) * ((-1.0) ** idx_k)
            else:
                # Complex-like chirp real/imag
                A = np.cos(2.0 * math.pi * (idx_k ** 2) * (j_k + 1) / (2 * d_ev + 1))
            Q, _ = np.linalg.qr(A)
            inc = compute_exact_incoherence(Q, s_min=d_ev, n_sphere=120)
            cands.append((inc["gamma_exact"], Q))

        cands.sort(key=lambda x: x[0])
        Ts = {s: shift_matrix(d_ev, s) for s in range(1, d_ev)}
        pairs = [(s1, s2) for s1 in range(1, d_ev) for s2 in range(1, d_ev) if s1 + s2 >= d_ev]
        rloc = np.random.default_rng(777)
        V_sp = rloc.normal(size=(100, r_ev))
        V_sp /= np.linalg.norm(V_sp, axis=1, keepdims=True)

        def obj_ev(x: np.ndarray) -> float:
            Q, _ = np.linalg.qr(x.reshape(d_ev, r_ev))
            mats = {s: Q.T @ Ts[s] @ Q for s in range(1, d_ev)}
            val = max(float(np.linalg.norm(mats[s], ord=2)) for s in range(1, d_ev))
            for s1, s2 in pairs:
                A1T, A2T = mats[s1].T, mats[s2]
                pv = float(np.max(np.linalg.norm(V_sp @ A1T.T, axis=1) + np.linalg.norm(V_sp @ A2T.T, axis=1)))
                if pv > val:
                    val = pv
            return val

        for _, Q0 in cands[:4]:
            res = optimize.minimize(obj_ev, Q0.ravel(), method="Powell", options={"maxiter": 80, "ftol": 1e-4})
            Q_opt, _ = np.linalg.qr(res.x.reshape(d_ev, r_ev))
            inc_opt = compute_exact_incoherence(Q_opt, s_min=d_ev, n_sphere=1500)
            if inc_opt["gamma_exact"] < best_ge:
                best_ge = inc_opt["gamma_exact"]
                best_g1_ev = inc_opt["gamma_1"]
        print(
            f"    (d={d_ev}, r={r_ev}, s_min={d_ev}) [2r=d]: best gamma_exact = {best_ge:.5f}, "
            f"gamma_1 = {best_g1_ev:.5f} {'[< 1 IDENTIFIABLE!]' if best_ge < 0.999 else '[>= 1?]'}"
        )


# =============================================================================
# LEAD B: Exact Analytical Proof of Denominator-|T| Failure at K = 0, gamma_1 = 0
# =============================================================================

def exact_denom_T_d2_n6(alpha: float) -> dict:
    """
    EXACT analytical computation of FWER(|T|), FDR_BH(|T|), and FDR_BH(M_n)
    at d = 2, r = 1, U = (1, 0)^T, n = 6 (m = 5, M_n = 3), K = 0!

    Here S^eps(0..4) are i.i.d. chi_1^2, so U_i = 1 - P(chi_1^2 > S^eps(i)) ~ i.i.d. Unif(0,1),
    with p-values p(S^eps(i)) = 1 - U_i^2 (exact block-max calibration for d=2, U=(1,0)).
    For each of the 5! = 120 equally likely strict orderings pi of (U_0, ..., U_4):
      - The greedy peak set T(pi) and its size q = |T(pi)| in {2, 3} are DETERMINISTIC functions of pi!
      - The ranks (1 <= r_1 < r_2 < ... < r_q <= 5) of the picked peaks among the 5 order statistics
        U_{(5)} > U_{(4)} > U_{(3)} > U_{(2)} > U_{(1)} are DETERMINISTIC functions of pi!
      - Conditioned on pi, the order statistics (U_{(1)}, ..., U_{(5)}) have the exact uniform simplex law
        5! * 1_{0 < u_1 < ... < u_5 < 1}!
      - Therefore P(R >= 1 | pi) = 1 - P(U_{(r_k)} < c_{k, q} for all k=1..q) is an EXACT polynomial
        in the threshold values c_{k, q} = sqrt(1 - k*alpha/q)!!
    """
    # Compute exact polynomial integral of 1_{0 < x_1 < x_2 < ... < x_5 < 1} with upper bounds b_1 <= ... <= b_5
    # Exact DP for V(b_1, ..., b_5) = integral_{0 < x_1 < ... < x_5 < 1, x_i < b_i} dx_1 ... dx_5:
    # Since b_1 <= b_2 <= ... <= b_5, integrate from x_1 up to x_5 using piecewise polynomials!
    # Wait: even simpler! With b_1 <= b_2 <= ... <= b_5, on each step we multiply by (x - 0) etc.,
    # wait: integrate sequentially: f_0(x) = 1; f_i(x) = int_0^{min(x, b_i)} f_{i-1}(t) dt for x <= b_{i+1}!
    # Because b_1 <= b_2 <= ... <= b_5, for x in [0, b_1] it's x^i/i!, and piecewise polynomial on intervals
    # defined by the breakpoints {0, b_1, b_2, b_3, b_4, b_5}!
    def exact_order_stat_prob(upper_bounds: list[float]) -> float:
        """Exact P(U_{(1)} < b_1, ..., U_{(5)} < b_5) for 5 i.i.d. Unif(0,1), multiplied by 1 (not 5!)."""
        # Enforce monotonicity b_i = min(b_i, b_{i+1}) since U_{(i)} < U_{(i+1)}
        b = list(upper_bounds)
        for i in range(len(b) - 2, -1, -1):
            b[i] = min(b[i], b[i + 1])
        # Exact recursive formula (Steck's determinant / Epanechnikov recurrence):
        # Let P_k = P(U_{(1)} < b_1, ..., U_{(k)} < b_k) for k i.i.d. Unif(0,1) divided by 1/k!
        # Actually V_k = int_{0 < x_1 < ... < x_k < b_k, x_j < b_j} dx_1..dx_k satisfies:
        #   V_0 = 1
        #   V_k = sum_{j=0}^{k-1} (-1)^{k-1-j} * V_j * (b_{j+1}^{k-j} / (k-j)!)  -- wait, verify signs!
        # Let's derive carefully:
        #   int_{0 < x_1 < ... < x_k, x_i < b_i} = int_0^{b_k} [V_{k-1}(b_1..b_{k-2}, min(b_{k-1}, x_k))] dx_k.
        # Split at x_k = b_{k-1}: wait, even easier and 100% bug-proof:
        # Maintain exact polynomial P_i(t) on each interval [bp_m, bp_{m+1}] where bp = [0, b_1, ..., b_5]!
        # Better: Pitman / Steck's exact determinant!
        # P(U_{(1)} <= b_1, ..., U_{(m)} <= b_m) = m! * det(A) where A_{i,j} = max(b_i - 0, ...)?
        # Let's use exact piecewise-polynomial integration in 15 lines (ZERO risk of formula bug!):
        m_len = len(b)
        pts = sorted(set([0.0] + b))
        # Represent a function on each interval [pts[s], pts[s+1]] as coeffs c[0] + c[1]*x + ...
        # Start with f_0(x) = 1 on all intervals
        n_int = len(pts) - 1
        polys = [[1.0] for _ in range(n_int)]

        def eval_poly(c: list[float], x: float) -> float:
            val = 0.0
            for coef in reversed(c):
                val = val * x + coef
            return val

        def int_poly(c: list[float]) -> list[float]:
            return [0.0] + [coef / (k + 1) for k, coef in enumerate(c)]

        for idx_var in range(m_len):
            bi = b[idx_var]
            new_polys = []
            running_val = 0.0
            for s in range(n_int):
                lo, hi = pts[s], pts[s + 1]
                if hi <= bi + 1e-15:
                    # Integrate polys[s] from lo to x, plus running_val
                    ip = int_poly(polys[s])
                    ip[0] = running_val - eval_poly(ip, lo)
                    running_val = eval_poly(ip, hi)
                    new_polys.append(ip)
                else:
                    # Above bi, indicator 1_{x_i <= bi} is 0, so integral stays constant = running_val!
                    new_polys.append([running_val])
            polys = new_polys
        # Multiply final value by m_len!
        return math.factorial(m_len) * running_val

    # Enumerate all 120 permutations of {0, 1, 2, 3, 4} representing descending order of U_i:
    # perm[0] is argmax (rank 5 = U_{(5)}), perm[4] is argmin (rank 1 = U_{(1)})!
    fwer_T_prob = 0.0
    fdr_T_prob = 0.0
    fwer_Mn_prob = 0.0
    fdr_Mn_prob = 0.0
    M_n = 3

    for perm in itertools.permutations(range(5)):
        # Run greedy on perm (since perm is sorted from largest to smallest U_i!)
        erased = set()
        picked_ranks = []  # 1-indexed order-stat ranks in {1..5}, descending!
        for pos_in_desc, idx in enumerate(perm):
            if idx not in erased:
                rank_asc = 5 - pos_in_desc  # largest has rank 5
                picked_ranks.append(rank_asc)
                erased.add(idx)
                erased.add(idx - 1)
                erased.add(idx + 1)
        q = len(picked_ranks)  # 2 or 3

        # Helper: compute P(no rejection | perm) given thresholds thresh_list of length q
        def prob_no_rej(thresh_p: list[float]) -> float:
            # No rejection iff for all k < len(thresh_p), p(picked_k) > thresh_p[k]
            # <=> U_{(picked_ranks[k])} < sqrt(1 - thresh_p[k])!
            ub = [1.0] * 5  # upper bounds for U_{(1)} .. U_{(5)}
            for rnk, tp in zip(picked_ranks, thresh_p):
                ub[rnk - 1] = min(ub[rnk - 1], math.sqrt(max(0.0, 1.0 - tp)))
            return exact_order_stat_prob(ub)

        # 1. Bonferroni with denom |T| = q (reject if top peak p <= alpha / q)
        fwer_T_prob += (1.0 - prob_no_rej([alpha / q])) / 120.0
        # 2. BH with denom |T| = q (thresholds k * alpha / q for k=1..q)
        fdr_T_prob += (1.0 - prob_no_rej([(k + 1) * alpha / q for k in range(q)])) / 120.0
        # 3. Bonferroni with denom M_n = 3
        fwer_Mn_prob += (1.0 - prob_no_rej([alpha / M_n])) / 120.0
        # 4. BH with denom M_n = 3
        fdr_Mn_prob += (1.0 - prob_no_rej([(k + 1) * alpha / M_n for k in range(q)])) / 120.0

    return {
        "fwer_T": fwer_T_prob,
        "fdr_T": fdr_T_prob,
        "fwer_Mn": fwer_Mn_prob,
        "fdr_Mn": fdr_Mn_prob,
    }


def lead_b_exact_denom_T(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("LEAD B: EXACT ANALYTICAL COUNTEREXAMPLE TO DENOMINATOR-|T| AT K = 0, gamma_1 = 0")
    print("        (d=2, r=1, U=(1,0)^T, n=6, m=5, M_n=3, exact over all 5! = 120 orderings)")
    print("=" * 80)

    for alpha in [0.01, 0.05, 0.10, 0.20, 0.50]:
        ex = exact_denom_T_d2_n6(alpha)
        print(
            f"  alpha={alpha:.2f} | EXACT FWER(|T|)={ex['fwer_T']:.6f} ({'>> alpha!' if ex['fwer_T']>alpha else '<= alpha'}) | "
            f"EXACT BH-FDR(|T|)={ex['fdr_T']:.6f} ({'>> alpha!' if ex['fdr_T']>alpha else '<= alpha'}) | "
            f"EXACT FWER(M_n)={ex['fwer_Mn']:.6f}, BH-FDR(M_n)={ex['fdr_Mn']:.6f}"
        )

    # Cross-check exact formula at alpha=0.20 with 500,000 MC trials!
    n_sim = 500_000
    alpha = 0.20
    U_mat = rng.uniform(0.0, 1.0, size=(n_sim, 5))
    pidx, pval = greedy_peaks_1d_batch(U_mat, 2)
    valid = pidx >= 0
    q_arr = np.sum(valid, axis=1)
    pvals = np.where(valid, 1.0 - pval ** 2, 2.0)
    r1 = np.arange(1, 4)[None, :]
    mc_fwer_T = float(np.mean(pvals[:, 0] <= alpha / q_arr))
    mc_fdr_T = float(np.mean(np.any(pvals <= (r1 * alpha) / q_arr[:, None], axis=1)))
    ex20 = exact_denom_T_d2_n6(0.20)
    print(
        f"  MC cross-check (500k trials, alpha=0.20): "
        f"FWER(|T|) exact={ex20['fwer_T']:.6f} vs MC={mc_fwer_T:.6f} | "
        f"BH-FDR(|T|) exact={ex20['fdr_T']:.6f} vs MC={mc_fdr_T:.6f}"
    )

    # Also verify asymptotic Flory/Renyi parking inflation for d=2 and d=10 at n=2000, alpha=0.05!
    print("\n  Asymptotic Flory/Renyi parking inflation of denom-|T| at K=0, gamma_1=0, alpha=0.05:")
    for d in [2, 5, 10]:
        n = 200 * d
        m = n - d + 1
        M_n = math.ceil(m / d)
        n_sim_p = 5000
        U_mat = rng.uniform(0.0, 1.0, size=(n_sim_p, m))
        # Fast vectorized greedy? For M_n=200 it's 200 steps on (5000, 2000) -> ~0.8s!
        pidx, pval = greedy_peaks_1d_batch(U_mat, d)
        valid = pidx >= 0
        q_arr = np.sum(valid, axis=1)
        pvals = np.where(valid, 1.0 - pval ** d, 2.0)
        fwer_T = float(np.mean(pvals[:, 0] <= 0.05 / q_arr))
        fwer_Mn = float(np.mean(pvals[:, 0] <= 0.05 / M_n))
        ranks = np.arange(1, M_n + 1)[None, :]
        fdr_T = float(np.mean(np.any(pvals <= (ranks * 0.05) / q_arr[:, None], axis=1)))
        fdr_Mn = float(np.mean(np.any(pvals <= (ranks * 0.05) / M_n, axis=1)))
        print(
            f"    d={d:2d}, n={n:4d}, M_n={M_n:3d}, E[|T|]/M_n={np.mean(q_arr)/M_n:.4f} | "
            f"FWER(|T|)={fwer_T:.4f}, BH-FDR(|T|)={fdr_T:.4f} (>> 0.05!) | "
            f"FWER(M_n)={fwer_Mn:.4f}, BH-FDR(M_n)={fdr_Mn:.4f}"
        )


# =============================================================================
# LEAD C: High-Precision Hunt for 1-Dependent BH FDR(M_n) > alpha at K = 0
# =============================================================================

def lead_c_high_precision_bh_k0(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("LEAD C: HIGH-PRECISION HUNT FOR 1-DEPENDENT BH FDR(M_n) > alpha AT K = 0")
    print("=" * 80)

    # Test mixed-sign autocorrelation bases + oscillatory bases + high-r bases at M_n=3, 4, 8
    bases = [
        ("d=3 mixed (1,1,-1)/s3", np.array([[1.0], [1.0], [-1.0]]) / math.sqrt(3.0)),
        ("d=4 Barker (1,1,1,-1)/2", np.array([[1.0], [1.0], [1.0], [-1.0]]) / 2.0),
        ("d=4 alt (1,-1,1,-1)/2", np.array([[1.0], [-1.0], [1.0], [-1.0]]) / 2.0),
        ("d=5 Barker (1,1,1,-1,1)/s5", np.array([[1.0], [1.0], [1.0], [-1.0], [1.0]]) / math.sqrt(5.0)),
        ("d=3 r=2 opt", np.linalg.qr(np.array([[1.0, 0.0], [0.0, 1.0], [-1.0, 1.0]]))[0]),
        ("d=2 r=1 (0.85,0.53)", np.array([[0.85], [math.sqrt(1 - 0.85**2)]])),
    ]

    best_T = (-1.0, "")
    best_Z = (-1.0, "")
    for name, U in bases:
        d, r = U.shape
        # High precision 1M-sample null CDF
        z_null, _ = estimate_block_null_cdf(U, 1.0, rng, n_mc=1_000_000)
        for M_n in [3, 6]:
            n = d * M_n + d - 1
            n_sim = 80_000
            Y = rng.normal(0.0, 1.0, size=(n_sim, n))
            S_b, _ = score_map_batch(Y, U)
            Z_blocks = S_b.reshape(n_sim, M_n, d).max(axis=2)
            P_Z = np.sort(survival_from_sorted(z_null, Z_blocks), axis=1)
            pidx, pval = greedy_peaks_1d_batch(S_b, d)
            P_T = np.where(pidx >= 0, survival_from_sorted(z_null, pval), 2.0)

            for alpha in [0.10, 0.30, 0.60]:
                th = (np.arange(1, M_n + 1) * alpha) / M_n
                fdr_Z = float(np.mean(np.any(P_Z <= th[None, :], axis=1)))
                fdr_T = float(np.mean(np.any(P_T <= th[None, :], axis=1)))
                se_Z = math.sqrt(fdr_Z * (1.0 - fdr_Z) / n_sim)
                se_T = math.sqrt(fdr_T * (1.0 - fdr_T) / n_sim)
                if fdr_Z - alpha > best_Z[0]:
                    best_Z = (fdr_Z - alpha, f"{name}, M_n={M_n}, a={alpha:.2f}: FDR(Z)={fdr_Z:.5f} +/- {2*se_Z:.5f}")
                if fdr_T - alpha > best_T[0]:
                    best_T = (fdr_T - alpha, f"{name}, M_n={M_n}, a={alpha:.2f}: FDR(T)={fdr_T:.5f} +/- {2*se_T:.5f}")
                if fdr_Z - alpha > 3.0 * se_Z or fdr_T - alpha > 3.0 * se_T:
                    print(
                        f"  [HIT!] {name} M_n={M_n} alpha={alpha:.2f}: "
                        f"FDR(Z)={fdr_Z:.5f} ({fdr_Z-alpha:+.5f}, se={se_Z:.5f}) | "
                        f"FDR(T)={fdr_T:.5f} ({fdr_T-alpha:+.5f}, se={se_T:.5f})"
                    )
    print(f"  Max excess FDR(Z) - alpha: {best_Z[0]:+.5f}  ({best_Z[1]})")
    print(f"  Max excess FDR(T) - alpha: {best_T[0]:+.5f}  ({best_T[1]})")


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261202)
    lead_a_cyclic_bridge_theorem(rng)
    lead_b_exact_denom_T(rng)
    lead_c_high_precision_bh_k0(rng)
    print(f"\nTotal runtime: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
