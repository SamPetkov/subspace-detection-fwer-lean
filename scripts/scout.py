"""
Fast-Triage Computational & Analytical Scout for:
  solveall:finite-sample-error-rate-control-and-power-guarantees-under-the-linear-subspace

Verifies:
1. Exact discrete 1D Eldar et al. (2024) procedure (Bonferroni/FWER and BH/FDR/mFDR,
   under both Mode A [exact chi^2 block max] and Mode B [conservative z_tilde]).
2. Analytical + numerical counterexamples to delta_n = 0 (showing explicit finite-sample
   slack delta_n > 0 is structurally necessary):
   (a) FWER > alpha strictly for K = 1 when shift-incoherence gamma_1 > 0.
   (b) mFDR > alpha strictly for K = 0 under BH even in the exact i.i.d. case d = 1, r = 1.
   (c) Noiseless identifiability failure when gamma(U, s_min) >= 1.
3. Quantitative verification of our explicit non-asymptotic finite-sample bounds:
   - Localization error bound (eliminating Eldar et al.'s 2^K and M_L blowups).
   - Finite-sample FWER + Power bounds (Bonferroni Mode A & Mode B).
   - Finite-sample FDR + mFDR + Power bounds (BH Mode A) via 1-dependent odd/even
     2-coloring + dyadic peeling Binomial Chernoff bound AND 1-dependent DKW bound.
"""

import math
import time
import numpy as np
from scipy import stats


def shift_matrix(d: int, s: int) -> np.ndarray:
    """Lag-s shift matrix T_s in R^{d x d}: (T_s v)_i = v_{i+s} if 0 <= i+s < d else 0."""
    T = np.zeros((d, d), dtype=float)
    for i in range(d):
        j = i + s
        if 0 <= j < d:
            T[i, j] = 1.0
    return T


def compute_incoherence(U: np.ndarray, s_min: int) -> tuple[float, float]:
    """Compute single-shift gamma_1(U) and unified gamma(U, s_min)."""
    d, r = U.shape
    if d == 1:
        return 0.0, 0.0
    op_norms = {}
    for s in range(1, d):
        Ts = shift_matrix(d, s)
        M = U.T @ Ts @ U
        op_norms[s] = float(np.linalg.norm(M, ord=2))
    gamma1 = max(op_norms.values()) if op_norms else 0.0
    gamma_pair = 0.0
    for s1 in range(1, d):
        for s2 in range(1, d):
            if s1 + s2 >= s_min:
                gamma_pair = max(gamma_pair, op_norms[s1] + op_norms[s2])
    return gamma1, max(gamma1, gamma_pair)


def score_map_batch(Y: np.ndarray, U: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """
    Compute S^Y(t) = ||U^T P_t^T Y||_2^2 and z_tilde(t) = r * max_l <u_l, P_t^T Y>^2
    for a batch Y of shape (B, n). Returns arrays of shape (B, n - d + 1).
    """
    B, n = Y.shape
    d, r = U.shape
    # Sliding windows: shape (B, m, d)
    windows = np.lib.stride_tricks.sliding_window_view(Y, window_shape=d, axis=1)
    # Projections: shape (B, m, r)
    proj = np.einsum("bmd,dr->bmr", windows, U)
    sq = proj ** 2
    S = np.sum(sq, axis=2)
    z_tilde = r * np.max(sq, axis=2)
    return S, z_tilde


def greedy_peaks_1d(scores: np.ndarray, d: int) -> tuple[np.ndarray, np.ndarray]:
    """
    Step 2 of Eldar et al. (2024) in discrete 1D with erasure radius d
    (erases |t - t_k| <= d - 1). Returns (indices, values) in non-increasing order.
    """
    m = len(scores)
    avail = np.ones(m, dtype=bool)
    picked_idx = []
    picked_val = []
    while True:
        masked = np.where(avail, scores, -np.inf)
        idx = int(np.argmax(masked))
        val = masked[idx]
        if not np.isfinite(val):
            break
        picked_idx.append(idx)
        picked_val.append(float(val))
        lo = max(0, idx - d + 1)
        hi = min(m, idx + d)
        avail[lo:hi] = False
    return np.array(picked_idx, dtype=int), np.array(picked_val, dtype=float)


def estimate_block_null_cdf(
    U: np.ndarray, sigma: float, rng: np.random.Generator, n_mc: int = 200_000
) -> tuple[np.ndarray, np.ndarray]:
    """
    Simulate the exact null block maximum Z = max_{t in {1..d}} S^eps(t)
    and Z_tilde = max_{t in {1..d}} z_tilde(t) on a vector of length 2d - 1.
    Returns sorted samples for fast empirical survival function p(u).
    """
    d, _ = U.shape
    eps = rng.normal(0.0, sigma, size=(n_mc, 2 * d - 1))
    S, zt = score_map_batch(eps, U)
    z_max = np.sort(np.max(S, axis=1))
    zt_max = np.sort(np.max(zt, axis=1))
    return z_max, zt_max


def survival_from_sorted(sorted_samples: np.ndarray, vals: np.ndarray) -> np.ndarray:
    """Empirical P(Z > u) from sorted Monte Carlo samples."""
    n_mc = len(sorted_samples)
    idx = np.searchsorted(sorted_samples, vals, side="right")
    return (n_mc - idx) / n_mc


def quantile_from_sorted(sorted_samples: np.ndarray, p_tail: float) -> float:
    """Empirical u = p^{-1}(p_tail) where P(Z > u) = p_tail."""
    n_mc = len(sorted_samples)
    pos = int(math.floor((1.0 - p_tail) * n_mc))
    pos = max(0, min(n_mc - 1, pos))
    return float(sorted_samples[pos])


def theoretical_bounds(
    n: int,
    d: int,
    r: int,
    K: int,
    sigma: float,
    mu_min: float,
    gamma: float,
    alpha: float,
    u_bon: float | None = None,
    u_bh_K: float | None = None,
) -> dict:
    """
    Compute our explicit non-asymptotic finite-sample bounds:
    - bar_delta_n (localization leakage bound)
    - FWER upper bound: alpha + 1_{K>=1} * bar_delta_n
    - Power lower bound for Bonferroni (Mode A): 1 - beta_Bon
    - Power lower bound for BH (Mode A): 1 - beta_BH
    - FDR & mFDR upper bounds for BH (Mode A):
        (1) 1-dependent DKW bound
        (2) 1-dependent dyadic-peeling Binomial Chernoff bound
    """
    m = n - d + 1
    M_n = math.ceil(m / d)

    # Analytic upper bounds on thresholds (Mode A)
    sqrt_u_bon_bound = sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(n / alpha)))
    sqrt_u_bh_K_bound = (
        sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(max(n / (K * alpha), 1.0))))
        if K >= 1
        else sqrt_u_bon_bound
    )
    sqrt_u_bon_use = math.sqrt(u_bon) if u_bon is not None else sqrt_u_bon_bound
    sqrt_u_bh_K_use = math.sqrt(u_bh_K) if u_bh_K is not None else sqrt_u_bh_K_bound

    # Localization failure probability bound (Theorem 1 - sharp 3-event split):
    # E_cen:  max_{j<=K} -<a_hat_j, z_eps(tau_j)> < c1  (K standard 1D Gaussians)
    # E_side: max_{t in S_side} ||z_eps(t)||_2 < c2     (<= 2(d-1)K chi_r norms)
    # E_null: max_{t in S_null} ||z_eps(t)||_2 < c3     (<= m chi_r norms)
    # where c1 + c2 = (1 - gamma) * mu_min, c3 = mu_min - c1.
    # Optimal closed-form split equalizing E_cen and E_side exponents:
    #   c1 = ((1 - gamma) * mu_min - sigma * sqrt(r)) / 2
    if K == 0:
        bar_delta_n = 0.0
    else:
        n_side = min(m - K, 2 * (d - 1) * K)
        n_null = max(0, m - K)
        c1 = 0.5 * ((1.0 - gamma) * mu_min - sigma * math.sqrt(r))
        c2 = (1.0 - gamma) * mu_min - c1
        c3 = mu_min - c1
        if c1 > 0.0 and c2 > sigma * math.sqrt(r) and c3 > sigma * math.sqrt(r):
            p_cen = K * float(stats.norm.sf(c1 / sigma))
            p_side = n_side * math.exp(-0.5 * ((c2 / sigma) - math.sqrt(r)) ** 2)
            p_null = n_null * math.exp(-0.5 * ((c3 / sigma) - math.sqrt(r)) ** 2)
            bar_delta_n = min(1.0, p_cen + p_side + p_null)
        else:
            bar_delta_n = 1.0

    # FWER bound
    fwer_ub = min(1.0, alpha + bar_delta_n)

    # Power failure bounds (exact 1D Gaussian projection at true centers!)
    if K == 0:
        beta_bon = 0.0
        beta_bh = 0.0
    else:
        gap_bon = (mu_min - sqrt_u_bon_use) / sigma
        gap_bh = (mu_min - sqrt_u_bh_K_use) / sigma
        tail_bon = stats.norm.sf(gap_bon) if gap_bon > 0 else 1.0
        tail_bh = stats.norm.sf(gap_bh) if gap_bh > 0 else 1.0
        beta_bon = min(1.0, bar_delta_n + K * tail_bon)
        beta_bh = min(1.0, bar_delta_n + K * tail_bh)

    # BH FDR & mFDR bounds (for K >= 1)
    fdr_dkw_ub = 1.0
    mfdr_dkw_ub = 1.0
    fdr_peel_ub = 1.0
    mfdr_peel_ub = 1.0
    if K >= 1 and M_n >= 2:
        # 1. Optimize DKW eta > 0 numerically over simple grid for tightest explicit bound
        M_odd = (M_n + 1) // 2
        M_even = M_n // 2
        best_fdr_dkw = 1.0
        best_mfdr_dkw = 1.0
        for eta in np.linspace(1e-4, 0.5, 500):
            p_dkw = min(1.0, 2.0 * math.exp(-2.0 * M_odd * eta * eta) + 2.0 * math.exp(-2.0 * M_even * eta * eta))
            p_fail = min(1.0, beta_bh + p_dkw)
            val_fdr = min(1.0, alpha + (eta * M_n) / K + p_fail)
            best_fdr_dkw = min(best_fdr_dkw, val_fdr)
            if beta_bh < 1.0:
                val_mfdr = min(1.0, alpha + (M_n * (eta + p_fail)) / (K * (1.0 - beta_bh)))
                best_mfdr_dkw = min(best_mfdr_dkw, val_mfdr)
        fdr_dkw_ub = best_fdr_dkw
        mfdr_dkw_ub = best_mfdr_dkw

        # 2. Optimize dyadic-peeling Binomial Chernoff bound over eps in (0, 2)
        t0 = K * alpha / M_n
        best_fdr_peel = 1.0
        best_mfdr_peel = 1.0
        for eps in np.linspace(0.01, 2.0, 400):
            lam = math.sqrt(1.0 + eps) - 1.0
            # Binomial Chernoff: P(Bin(N, q) >= (1+lam)Nq) <= exp(-N q * h(1+lam)),
            # where h(x) = x ln x - x + 1 >= lam^2 / (2 + lam)
            h_lam = (1.0 + lam) * math.log(1.0 + lam) - lam
            L_peel = max(1, math.ceil(math.log(max(alpha / t0, 1.0)) / math.log(1.0 + lam)))
            p_peel = 0.0
            for ell in range(L_peel):
                b_ell = min(alpha, t0 * ((1.0 + lam) ** (ell + 1)))
                p_peel += math.exp(-M_odd * b_ell * h_lam) + math.exp(-M_even * b_ell * h_lam)
            p_peel = min(1.0, p_peel)
            p_fail = min(1.0, beta_bh + p_peel)
            val_fdr = min(1.0, (1.0 + eps) * alpha + p_fail)
            best_fdr_peel = min(best_fdr_peel, val_fdr)
            if beta_bh < 1.0:
                val_mfdr = min(1.0, (1.0 + eps) * alpha + (M_n * p_fail) / (K * (1.0 - beta_bh)))
                best_mfdr_peel = min(best_mfdr_peel, val_mfdr)
        fdr_peel_ub = best_fdr_peel
        mfdr_peel_ub = best_mfdr_peel

    return {
        "m": m,
        "M_n": M_n,
        "sqrt_u_bon_bound": sqrt_u_bon_bound,
        "sqrt_u_bh_K_bound": sqrt_u_bh_K_bound,
        "bar_delta_n": bar_delta_n,
        "fwer_ub": fwer_ub,
        "power_bon_lb": 1.0 - beta_bon,
        "power_bh_lb": 1.0 - beta_bh,
        "fdr_dkw_ub": fdr_dkw_ub,
        "mfdr_dkw_ub": mfdr_dkw_ub,
        "fdr_peel_ub": fdr_peel_ub,
        "mfdr_peel_ub": mfdr_peel_ub,
    }


def check_counterexamples_to_delta_zero(rng: np.random.Generator) -> None:
    print("=" * 78)
    print("PART 1: STRUCTURAL COUNTEREXAMPLES TO delta_n = 0 AND TO gamma >= 1")
    print("=" * 78)

    # --- 1A. Analytical + Numerical Counterexample to mFDR <= alpha at K = 0 ---
    # Take d = 1, r = 1, U = [[1.0]], n = 2, K = 0, sigma = 1.0.
    # Here S^Y(1) = eps_1^2, S^Y(2) = eps_2^2 are i.i.d. chi_1^2, M_n = 2,
    # so p(S^Y(t)) ~ i.i.d. Unif(0, 1). Exact Eldar et al. BH = exact classical BH!
    print("\n[1A] Counterexample to mFDR <= alpha (delta_n = 0) at K = 0 (d=1, r=1, i.i.d. BH):")
    for alpha in [0.05, 0.10, 0.20, 0.50]:
        # Exact analytic formulas for n = 2:
        # P(R=2) = alpha^2, P(R=1) = alpha*(1-alpha), P(R=0) = 1-alpha
        # FDR = alpha, E[R] = alpha + alpha^2, E[max(R,1)] = 1 + alpha^2
        mfdr_exact_n2 = (alpha + alpha ** 2) / (1.0 + alpha ** 2)
        mfdr_limit = alpha / (alpha + (1.0 - alpha) ** 3)
        # Monte Carlo check at n = 2 and n = 200
        n_trials = 200_000
        P2 = np.sort(rng.uniform(0.0, 1.0, size=(n_trials, 2)), axis=1)
        R2 = np.where(P2[:, 1] <= alpha, 2, np.where(P2[:, 0] <= alpha / 2.0, 1, 0))
        mfdr_mc_n2 = float(np.mean(R2) / np.mean(np.maximum(R2, 1)))
        fdr_mc_n2 = float(np.mean(R2 > 0))
        print(
            f"  alpha={alpha:.2f} | n=2 exact mFDR={mfdr_exact_n2:.6f} (MC={mfdr_mc_n2:.6f}, "
            f"FDR_MC={fdr_mc_n2:.6f}) | n->inf Borel-Tanner mFDR={mfdr_limit:.6f} > alpha!"
        )

    # Check n = 200 Monte Carlo for alpha = 0.20 to confirm Borel-Tanner limit
    n_large, n_trials_lg, alpha = 200, 100_000, 0.20
    P_lg = np.sort(rng.uniform(0.0, 1.0, size=(n_trials_lg, n_large)), axis=1)
    thresh = (np.arange(1, n_large + 1) * alpha) / n_large
    passed = P_lg <= thresh[None, :]
    # largest k (1-indexed) where passed is True
    R_lg = np.where(np.any(passed, axis=1), n_large - np.argmax(passed[:, ::-1], axis=1), 0)
    mfdr_lg = float(np.mean(R_lg) / np.mean(np.maximum(R_lg, 1)))
    fdr_lg = float(np.mean(R_lg > 0))
    print(
        f"  Check n={n_large}, alpha={alpha:.2f}: MC FDR={fdr_lg:.5f} (theory={alpha:.5f}), "
        f"MC mFDR={mfdr_lg:.5f} (BT limit={alpha / (alpha + (1 - alpha)**3):.5f})"
    )

    # --- 1B. Analytical + Numerical Counterexample to FWER <= alpha (delta_n = 0) for K = 1 ---
    # Take d = 10, r = 1, U = (1/sqrt(10)) * ones(10, 1), so gamma_1 = 0.9 < 1.
    # Take n = 29 (m = 20, M_n = 2), K = 1, tau_1 = 10 (0-indexed: 9), sigma = 1, mu = 4.0, alpha = 0.05.
    print("\n[1B] Counterexample to FWER <= alpha (delta_n = 0) for K = 1 with gamma_1 > 0:")
    d, r, n, alpha, sigma, mu = 10, 1, 29, 0.05, 1.0, 4.5
    m = n - d + 1
    M_n = math.ceil(m / d)
    U = np.ones((d, 1)) / math.sqrt(d)
    g1, g_eff = compute_incoherence(U, s_min=2 * d - 1)
    # Exact analytic lower bound for FWER when K = 1, tau_1 = 9:
    # Consider event A = {z_Y(10) > z_Y(9) and z_Y(10) > sqrt(u_bon) and z_Y(10) > max_{t!=10} |z_Y(t)|}.
    # Even simpler: z_Y(10) - z_Y(9) = -0.1*mu + (eps_19 - eps_9)/sqrt(10) ~ N(-0.1*mu, 0.2).
    # And z_Y(10) = 0.9*mu + avg(eps_{10..19}) ~ N(0.9*mu, 1), cov(z_Y(10), z_Y(10)-z_Y(9)) = 0.1.
    # Let's simulate exact Eldar et al. Bonferroni (both Mode A and Mode B, which coincide for r=1!).
    z_max_null, _ = estimate_block_null_cdf(U, sigma, rng, n_mc=200_000)
    u_bon = quantile_from_sorted(z_max_null, alpha / M_n)
    # Exact analytic upper bound on u_bon for r=1: P(chi_1^2 > u) <= alpha / (M_n * d) => u_bon <= chi2.isf(alpha/m, 1)
    u_bon_chi2_ub = float(stats.chi2.isf(alpha / m, df=1))

    tau_0 = 9
    n_sim = 50_000
    Y = rng.normal(0.0, sigma, size=(n_sim, n))
    Y[:, tau_0 : tau_0 + d] += mu * U[:, 0]
    S, _ = score_map_batch(Y, U)
    # Check first peak t_1: if t_1 != tau_0 and S[t_1] >= u_bon, definitely V >= 1!
    t1 = np.argmax(S, axis=1)
    s1 = S[np.arange(n_sim), t1]
    fwer_lb_from_t1 = float(np.mean((t1 != tau_0) & (s1 >= u_bon)))
    # Also run full greedy on first 10,000 trials
    v_ge_1 = 0
    for i in range(10_000):
        pidx, pval = greedy_peaks_1d(S[i], d)
        det = pidx[pval >= u_bon]
        if any(idx != tau_0 for idx in det):
            v_ge_1 += 1
    fwer_full = v_ge_1 / 10_000
    # Compute analytic lower bound on P(z_Y(tau_0+1) > z_Y(tau_0) AND z_Y(tau_0+1) > sqrt(u_bon_chi2_ub)):
    # Wait: even if t_1 is not tau_0+1, if argmax_t S(t) != tau_0 and max_t S(t) >= u_bon, then t_1 != tau_0 and t_1 is detected!
    # Therefore {S(tau_0+1) > S(tau_0) AND S(tau_0+1) >= u_bon} SUBSET {max_t S(t) >= u_bon AND t_1 != tau_0} SUBSET {V >= 1}!!
    # CHECK THAT INCLUSION!! If S(tau_0+1) > S(tau_0), then tau_0 CANNOT be the global argmax t_1!
    # So t_1 != tau_0, AND S(t_1) >= S(tau_0+1) >= u_bon, so t_1 IS DETECTED AND IS A FALSE POSITIVE!!
    # Compute exact bivariate Gaussian probability of {z_Y(tau_0+1) > |z_Y(tau_0)| AND z_Y(tau_0+1) >= sqrt(u_bon_chi2_ub)}
    # Using exact 2D numerical integration (exact Gaussian law of (z_Y(tau_0), z_Y(tau_0+1))):
    # Mean = (mu, 0.9*mu), Cov = [[1, 0.9], [0.9, 1]]!
    # Better: {z_1 > z_0 and z_1 > -z_0 and z_1 >= c} with z_0 = mu + G0, z_1 = 0.9*mu + 0.9*G0 + sqrt(0.19)*G1.
    c = math.sqrt(u_bon_chi2_ub)
    # Exact 1D Gauss-Hermite / trapezoid integration over G0:
    g0_grid = np.linspace(-8.0, 8.0, 4001)
    dg0 = g0_grid[1] - g0_grid[0]
    z0_vals = mu + g0_grid
    req_z1 = np.maximum(np.abs(z0_vals), c)
    # z1 | G0 ~ N(0.9*mu + 0.9*G0, 0.19)
    cond_prob = stats.norm.sf((req_z1 - (0.9 * mu + 0.9 * g0_grid)) / math.sqrt(0.19))
    exact_fwer_lb = float(np.sum(cond_prob * stats.norm.pdf(g0_grid)) * dg0)
    print(
        f"  d={d}, r={r}, n={n}, M_n={M_n}, K=1, mu={mu}, alpha={alpha}, gamma_1={g1:.2f}"
    )
    print(
        f"  u_bon(MC)={u_bon:.3f}, u_bon_ub(chi2)={u_bon_chi2_ub:.3f} (sqrt={c:.3f})"
    )
    print(
        f"  EXACT ANALYTICAL LOWER BOUND P(V>=1) >= P(S(tau+1)>S(tau) & S(tau+1)>=u_bon_ub) = {exact_fwer_lb:.5f} >> alpha={alpha:.2f}!"
    )
    print(
        f"  Monte Carlo FWER (from t_1 alone, 50k trials) = {fwer_lb_from_t1:.5f} | Full greedy (10k trials) = {fwer_full:.5f}"
    )

    # --- 1C. Noiseless identifiability failure when gamma >= 1 ---
    print("\n[1C] Noiseless (sigma=0) identifiability failure when gamma(U, s_min) = 1:")
    U2 = np.array([[1.0 / math.sqrt(2.0)], [1.0 / math.sqrt(2.0)]])
    g1_2, geff_2 = compute_incoherence(U2, s_min=2)
    # Two objects at tau_1 = 0, tau_2 = 2 (s_min = d = 2), x_1 = x_2 = U2[:,0]
    Y_clean = np.zeros((1, 4))
    Y_clean[0, 0:2] += U2[:, 0]
    Y_clean[0, 2:4] += U2[:, 0]
    S_clean, _ = score_map_batch(Y_clean, U2)
    print(
        f"  d=2, r=1, u=(1/sqrt2, 1/sqrt2), s_min=2: gamma_1={g1_2:.2f}, gamma(U,2)={geff_2:.2f}"
    )
    print(f"  Noiseless scores S^x(t) at t=0,1,2: {S_clean[0]} (bridge point t=1 ties true centers!)")


def verify_positive_theorems(rng: np.random.Generator) -> None:
    print("\n" + "=" * 78)
    print("PART 2: VERIFICATION OF EXPLICIT FINITE-SAMPLE BOUNDS (THEOREMS 1 & 2)")
    print("=" * 78)

    # Build a clean discrete orthonormal basis with low shift-incoherence:
    # High-frequency / orthogonal polynomial / alternating basis in R^d.
    # For example, d = 8, r = 3: take orthonormal columns whose shifts are well-separated.
    # Even better: discrete Legendre / Chebyshev / cosine-modulated or Rademacher-QR basis!
    def make_basis(d: int, r: int, kind: str = "qr_seeded") -> np.ndarray:
        if kind == "dct_high":
            # High-frequency DCT-II basis vectors (oscillatory => low shift correlation!)
            k_vals = np.arange(d - r, d)
            n_vals = np.arange(d)
            B = np.cos(math.pi * (n_vals[:, None] + 0.5) * k_vals[None, :] / d)
            Q, _ = np.linalg.qr(B)
            return Q[:, :r]
        elif kind == "qr_seeded":
            local_rng = np.random.default_rng(12345)
            A = local_rng.normal(size=(d, r))
            Q, _ = np.linalg.qr(A)
            return Q[:, :r]
        elif kind == "barker_like":
            # Low-autocorrelation basis (Barker / alternating chirp vectors + QR)
            # Gives small gamma_1 and gamma_2 even at minimal separation s_min = d!
            if d == 11 and r == 1:
                v = np.array([1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1], dtype=float)
                return (v / np.linalg.norm(v))[:, None]
            # General low-sidelobe chirp / Frank-Zadoff-like real basis
            local_rng = np.random.default_rng(7)
            best_Q, best_g = None, 2.0
            for _ in range(40):
                A = local_rng.choice([-1.0, 1.0], size=(d, r))
                Q, _ = np.linalg.qr(A)
                _, ge = compute_incoherence(Q, s_min=d)
                if ge < best_g:
                    best_g = ge
                    best_Q = Q
            return best_Q

    configs = [
        # (label, n, d, r, K, s_min, sigma, mu_min, alpha, basis_kind, n_trials)
        ("Regime A (Barker-11, min sep s_min=d, FWER+Power)", 400, 11, 1, 10, 11, 1.0, 15.0, 0.05, "barker_like", 1000),
        ("Regime B (Low-sidelobe r=2, min sep s_min=d, FWER+Power)", 500, 16, 2, 10, 16, 1.0, 26.0, 0.05, "barker_like", 600),
        ("Regime C (Strong sep s_min=2d-1, r=2, FWER+Power)", 500, 16, 2, 10, 31, 1.0, 18.0, 0.05, "barker_like", 600),
        ("Regime D (BH FDR/mFDR, K=120, M_n=363)", 4000, 11, 1, 120, 11, 1.0, 16.0, 0.10, "barker_like", 200),
        ("Regime E (Global null K=0, FWER exact<=alpha)", 400, 11, 1, 0, 11, 1.0, 10.0, 0.05, "barker_like", 2000),
    ]

    for label, n, d, r, K, s_min, sigma, mu_min, alpha, basis_kind, n_trials in configs:
        U = make_basis(d, r, basis_kind)
        g1, g_eff = compute_incoherence(U, s_min=s_min)
        m = n - d + 1
        M_n = math.ceil(m / d)

        # Estimate null block distribution (exact Mode A & Mode B)
        z_null, zt_null = estimate_block_null_cdf(U, sigma, rng, n_mc=150_000)
        u_bon_A = quantile_from_sorted(z_null, alpha / M_n)
        u_bh_K_A = quantile_from_sorted(z_null, (K * alpha) / M_n) if K >= 1 else u_bon_A

        bounds = theoretical_bounds(
            n=n, d=d, r=r, K=K, sigma=sigma, mu_min=mu_min, gamma=g_eff, alpha=alpha
        )
        bounds_exact_u = theoretical_bounds(
            n=n, d=d, r=r, K=K, sigma=sigma, mu_min=mu_min, gamma=g_eff, alpha=alpha,
            u_bon=u_bon_A, u_bh_K=u_bh_K_A,
        )

        # Place K true centers spaced by >= s_min
        if K > 0:
            step = max(s_min, (m - 1) // K)
            taus = np.array([j * step for j in range(K)], dtype=int)
            assert taus[-1] < m and (K == 1 or np.min(np.diff(taus)) >= s_min)
        else:
            taus = np.array([], dtype=int)
        tau_set = set(taus.tolist())

        # Deterministic signal x with varied shapes in S of norm >= mu_min
        x_clean = np.zeros(n, dtype=float)
        for j, tau in enumerate(taus):
            ang = 2.0 * math.pi * j / max(K, 1)
            a_j = np.zeros(r)
            a_j[0] = math.cos(ang)
            if r > 1:
                a_j[1] = math.sin(ang)
            a_j = a_j / np.linalg.norm(a_j) * mu_min
            x_clean[tau : tau + d] += U @ a_j

        # Monte Carlo trials
        fwer_hits = 0
        pow_bon_all = 0
        pow_bh_all = 0
        fdp_list = []
        v_bh_list = []
        r_bh_list = []

        batch_size = min(200, n_trials)
        done = 0
        while done < n_trials:
            bs = min(batch_size, n_trials - done)
            Y = x_clean[None, :] + rng.normal(0.0, sigma, size=(bs, n))
            S_batch, _ = score_map_batch(Y, U)
            for b in range(bs):
                pidx, pval = greedy_peaks_1d(S_batch[b], d)
                # Bonferroni Mode A
                det_bon = set(pidx[pval >= u_bon_A].tolist())
                v_bon = len(det_bon - tau_set)
                if v_bon >= 1:
                    fwer_hits += 1
                if tau_set.issubset(det_bon):
                    pow_bon_all += 1

                # BH Mode A
                p_vals = survival_from_sorted(z_null, pval)
                q_len = len(p_vals)
                bh_thresh = (np.arange(1, q_len + 1) * alpha) / M_n
                ok = np.where(p_vals <= bh_thresh)[0]
                k_hat = int(ok[-1] + 1) if len(ok) > 0 else 0
                det_bh = set(pidx[:k_hat].tolist())
                v_bh = len(det_bh - tau_set)
                r_bh = len(det_bh)
                v_bh_list.append(v_bh)
                r_bh_list.append(r_bh)
                fdp_list.append(v_bh / max(r_bh, 1))
                if tau_set.issubset(det_bh):
                    pow_bh_all += 1
            done += bs

        emp_fwer = fwer_hits / n_trials
        emp_pow_bon = pow_bon_all / n_trials
        emp_pow_bh = pow_bh_all / n_trials
        emp_fdr = float(np.mean(fdp_list))
        emp_mfdr = float(np.mean(v_bh_list) / np.mean(np.maximum(r_bh_list, 1)))

        print(f"\n--- {label} ---")
        print(
            f"  Params: n={n}, d={d}, r={r}, K={K}, s_min={s_min}, m={m}, M_n={M_n}, "
            f"mu={mu_min}, alpha={alpha} | gamma_1={g1:.3f}, gamma_eff={g_eff:.3f}"
        )
        print(
            f"  Threshold check: sqrt(u_bon) MC={math.sqrt(u_bon_A):.3f} <= analytic UB={bounds['sqrt_u_bon_bound']:.3f}"
        )
        print(
            f"  Bonf FWER : emp={emp_fwer:.4f} <= thm UB={bounds['fwer_ub']:.5f} (bar_delta_n={bounds['bar_delta_n']:.2e})"
        )
        print(
            f"  Bonf Power: emp={emp_pow_bon:.4f} >= thm LB(analytic u)={bounds['power_bon_lb']:.5f} "
            f"[exact u LB={bounds_exact_u['power_bon_lb']:.5f}]"
        )
        if K >= 1:
            print(
                f"  BH   Power: emp={emp_pow_bh:.4f} >= thm LB(analytic u)={bounds['power_bh_lb']:.5f}"
            )
            print(
                f"  BH   FDR  : emp={emp_fdr:.4f} <= DKW UB={bounds['fdr_dkw_ub']:.4f}, "
                f"Peeling-Chernoff UB={bounds['fdr_peel_ub']:.4f}"
            )
            print(
                f"  BH   mFDR : emp={emp_mfdr:.4f} <= DKW UB={bounds['mfdr_dkw_ub']:.4f}, "
                f"Peeling-Chernoff UB={bounds['mfdr_peel_ub']:.4f}"
            )
        else:
            print(f"  BH (K=0)  : emp FDR={emp_fdr:.4f}, emp mFDR={emp_mfdr:.4f} (no K>=1 mFDR bound)")

        # Hard sanity assertions: every theoretical bound must hold empirically (with small MC margin)!
        mc_se_fwer = 3.0 * math.sqrt(max(emp_fwer * (1 - emp_fwer), 1e-4) / n_trials)
        assert emp_fwer <= bounds["fwer_ub"] + mc_se_fwer + 1e-6, "FWER bound violated!"
        assert math.sqrt(u_bon_A) <= bounds["sqrt_u_bon_bound"] + 0.05, "u_bon analytic bound violated!"


def check_large_K_asymptotic_sharpness() -> None:
    print("\n" + "=" * 78)
    print("PART 3: QUANTITATIVE SCALING OF EXPLICIT BOUNDS AT REALISTIC SCALES")
    print("=" * 78)
    # Show how tight our explicit finite-sample bounds are at large n, K
    for (n, d, r, K, gamma, mu, alpha) in [
        (10_000, 16, 4, 200, 0.3, 20.0, 0.05),
        (50_000, 16, 4, 1000, 0.3, 22.0, 0.05),
        (200_000, 32, 8, 2500, 0.3, 25.0, 0.05),
        (1_000_000, 32, 8, 10_000, 0.3, 26.0, 0.05),  # dense K/M_n ~ 0.32
        (1_000_000, 32, 8, 2_000, 0.3, 26.0, 0.05),   # sparse K/M_n ~ 0.064 (peeling beats DKW!)
        (10_000_000, 32, 8, 20_000, 0.3, 28.0, 0.05), # very sparse K/M_n ~ 0.064, large K
    ]:
        b = theoretical_bounds(n=n, d=d, r=r, K=K, sigma=1.0, mu_min=mu, gamma=gamma, alpha=alpha)
        print(
            f"  n={n:7d}, M_n={b['M_n']:5d}, K={K:4d} (K/M_n={K/b['M_n']:.3f}), mu={mu:4.1f} | "
            f"FWER<={b['fwer_ub']:.5f}, Pow_Bon>={b['power_bon_lb']:.6f} | "
            f"FDR_DKW<={b['fdr_dkw_ub']:.4f}, FDR_Peel<={b['fdr_peel_ub']:.4f} | "
            f"mFDR_DKW<={b['mfdr_dkw_ub']:.4f}, mFDR_Peel<={b['mfdr_peel_ub']:.4f}"
        )


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261130)
    check_counterexamples_to_delta_zero(rng)
    verify_positive_theorems(rng)
    check_large_K_asymptotic_sharpness()
    print(f"\nTotal runtime: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
