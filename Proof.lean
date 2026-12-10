import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

open scoped Classical BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function

namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

/-!
# Finite-Sample Error-Rate Control and Power Guarantees under the Linear Subspace Model

Self-contained Lean 4 formalization of the discrete 1D Eldar–Mor Waknin–Davenport–Bendory–
Schwartzman–Shkolnisky peak-detection procedure under the linear subspace model:
- Explicit finite-sample Bonferroni FWER control (with exact δ_n = 0 when K = 0 or γ₁(U) = 0)
  and simultaneous exact support-recovery power for both Mode A (exact score block-max) and
  Mode B (coordinate-max surrogate);
- Explicit finite-sample Benjamini–Hochberg (BH) simultaneous exact support-recovery power,
  FDR, and mFDR control for both calibration modes;
- Exact sharpness obstructions establishing when δ_n = 0 is impossible and why γ(U, s_min) < 1
  is strictly necessary.
-/

/-! ## Section 0A: Self-Contained Exponential and Natural Logarithm -/


/-- Power series term `x^n / n!` for the real exponential function. -/
noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma factorial_pos_real (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

lemma expTerm_tail_le (x : ℝ) (K : ℕ) (hK : 2 * |x| ≤ (K : ℝ) + 1) :
    ∀ m : ℕ, |expTerm x (K + m)| ≤ |expTerm x K| * ((1 / 2 : ℝ) ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : |expTerm x (K + (m + 1))| =
        |expTerm x (K + m)| * (|x| / ((K + m + 1 : ℕ) : ℝ)) := by
      unfold expTerm
      have hfac : ((K + (m + 1)).factorial : ℝ) =
          ((K + m + 1 : ℕ) : ℝ) * ((K + m).factorial : ℝ) := by
        have : K + (m + 1) = (K + m) + 1 := by omega
        rw [this, Nat.factorial_succ]
        push_cast
        ring
      have hpow : x ^ (K + (m + 1)) = x ^ (K + m) * x := by
        have : K + (m + 1) = (K + m) + 1 := by omega
        rw [this, pow_succ]
      rw [hpow, hfac, abs_div, abs_div, abs_mul, abs_mul]
      have hp1 : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((K + m).factorial : ℝ) := factorial_pos_real (K + m)
      rw [abs_of_pos hp1, abs_of_pos hp2]
      ring
    rw [hstep, pow_succ]
    have hratio : |x| / ((K + m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hden : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have hKm : (K : ℝ) + 1 ≤ ((K + m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      linarith
    have hnonneg : 0 ≤ |expTerm x (K + m)| := abs_nonneg _
    calc |expTerm x (K + m)| * (|x| / ((K + m + 1 : ℕ) : ℝ))
        ≤ |expTerm x (K + m)| * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left hratio hnonneg
      _ ≤ (|expTerm x K| * (1 / 2) ^ m) * (1 / 2) := by
          exact mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = |expTerm x K| * ((1 / 2) ^ m * (1 / 2)) := by ring

lemma summable_norm_expTerm (x : ℝ) : Summable (fun n : ℕ => ‖expTerm x n‖) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * |x|)
  rw [← summable_nat_add_iff K]
  have hgeom : Summable (fun m : ℕ => |expTerm x K| * ((1 / 2 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hgeom
  rw [Real.norm_eq_abs, add_comm m K]
  exact expTerm_tail_le x K (by linarith) m

lemma summable_expTerm (x : ℝ) : Summable (expTerm x) :=
  (summable_norm_expTerm x).of_norm

/-- Real exponential function defined directly via its globally convergent Taylor series. -/
noncomputable def expReal (x : ℝ) : ℝ := ∑' n : ℕ, expTerm x n

lemma expReal_zero : expReal 0 = 1 := by
  unfold expReal
  rw [(summable_expTerm 0).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, expTerm 0 (n + 1)) = 0 := by
    have hzero : (fun n : ℕ => expTerm 0 (n + 1)) = fun _ => (0 : ℝ) := by
      ext n
      simp [expTerm, zero_pow (Nat.succ_ne_zero n)]
    rw [hzero, tsum_zero]
  simp [expTerm]

/-- Bijection between `Σ k, Fin (k + 1)` and `ℕ × ℕ` grouping pairs by sum `a + b = k`. -/
def antidiagSigmaEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  left_inv := by
    rintro ⟨k, ⟨a, ha⟩⟩
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv := by
    rintro ⟨a, b⟩
    ext <;> simp

lemma sum_expTerm_antidiag (x y : ℝ) (k : ℕ) :
    ∑ a : Fin (k + 1), expTerm x a.1 * expTerm y (k - a.1) = expTerm (x + y) k := by
  unfold expTerm
  have hfac_pos : (k.factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real k)
  rw [eq_div_iff hfac_pos, Finset.sum_mul, add_pow]
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hak : a < k + 1 := Finset.mem_range.mp ha
  simp only [dif_pos hak]
  have hch : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ k)
  have ha_ne : (a.factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real a)
  have hka_ne : ((k - a).factorial : ℝ) ≠ 0 := ne_of_gt (factorial_pos_real (k - a))
  field_simp [ha_ne, hka_ne]
  rw [← hch]
  ring

lemma expReal_add (x y : ℝ) : expReal (x + y) = expReal x * expReal y := by
  unfold expReal
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_expTerm x) (summable_norm_expTerm y)]
  have hprod_sum : Summable (fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2) := by
    have hnorm : Summable (fun p : ℕ × ℕ => ‖expTerm x p.1 * expTerm y p.2‖) := by
      have hmul : Summable (fun p : ℕ × ℕ => ‖expTerm x p.1‖ * ‖expTerm y p.2‖) :=
        (summable_norm_expTerm x).mul_of_nonneg (summable_norm_expTerm y)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      simpa [norm_mul] using hmul
    exact hnorm.of_norm
  let g : (Σ k : ℕ, Fin (k + 1)) → ℝ :=
    fun p => expTerm x p.2.1 * expTerm y (p.1 - p.2.1)
  have hreidx : (∑' p : ℕ × ℕ, expTerm x p.1 * expTerm y p.2) = ∑' p : (Σ k : ℕ, Fin (k + 1)), g p :=
    (Equiv.tsum_eq antidiagSigmaEquiv (fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2)).symm
  have hsig : Summable g :=
    (antidiagSigmaEquiv.summable_iff (f := fun p : ℕ × ℕ => expTerm x p.1 * expTerm y p.2)).mpr hprod_sum
  have hsplit : (∑' p : (Σ k : ℕ, Fin (k + 1)), g p) = ∑' k : ℕ, ∑' a : Fin (k + 1), g ⟨k, a⟩ :=
    Summable.tsum_sigma' (fun k => (hasSum_fintype (fun a : Fin (k + 1) => g ⟨k, a⟩)).summable) hsig
  rw [hreidx, hsplit]
  congr 1
  ext k
  rw [tsum_fintype]
  exact (sum_expTerm_antidiag x y k).symm

lemma expReal_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ expReal x := by
  unfold expReal
  rw [(summable_expTerm x).tsum_eq_zero_add]
  have hs1 : Summable (fun n : ℕ => expTerm x (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_expTerm x)
  rw [hs1.tsum_eq_zero_add]
  have htail_nonneg : 0 ≤ ∑' n : ℕ, x ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ) := by
    refine tsum_nonneg fun n => ?_
    exact div_nonneg (pow_nonneg hx _) (le_of_lt (factorial_pos_real _))
  simp only [zero_add, expTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  linarith

lemma expReal_ge_one_add_sq {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ expReal x := by
  unfold expReal
  have hs0 : Summable (expTerm x) := summable_expTerm x
  have hle : ∑ n ∈ Finset.range 3, expTerm x n ≤ ∑' n : ℕ, expTerm x n :=
    hs0.sum_le_tsum (Finset.range 3) (fun n _ =>
      div_nonneg (pow_nonneg hx n) (le_of_lt (factorial_pos_real n)))
  have hsum : ∑ n ∈ Finset.range 3, expTerm x n = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm,
      Nat.factorial]
    ring
  linarith

lemma expReal_one_gt_163_div_60 : (163 : ℝ) / 60 < expReal 1 := by
  unfold expReal
  have hs0 : Summable (expTerm 1) := summable_expTerm 1
  have hle : ∑ n ∈ Finset.range 7, expTerm 1 n ≤ ∑' n : ℕ, expTerm 1 n :=
    hs0.sum_le_tsum (Finset.range 7) (fun n _ =>
      div_nonneg (pow_nonneg zero_le_one n) (le_of_lt (factorial_pos_real n)))
  have hsum : ∑ n ∈ Finset.range 7, expTerm 1 n = (1957 : ℝ) / 720 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, expTerm,
      Nat.factorial]
    norm_num
  linarith

lemma expReal_pos (x : ℝ) : 0 < expReal x := by
  by_cases hx : 0 ≤ x
  · linarith [expReal_ge_one_add_of_nonneg hx]
  · push_neg at hx
    have hmul : expReal x * expReal (-x) = 1 := by
      rw [← expReal_add, add_neg_cancel, expReal_zero]
    have hpos : 0 < expReal (-x) := by
      linarith [expReal_ge_one_add_of_nonneg (by linarith : 0 ≤ -x)]
    nlinarith

lemma expReal_neg (x : ℝ) : expReal (-x) = (expReal x)⁻¹ := by
  have hmul : expReal x * expReal (-x) = 1 := by
    rw [← expReal_add, add_neg_cancel, expReal_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma expReal_sub (x y : ℝ) : expReal (x - y) = expReal x / expReal y := by
  rw [sub_eq_add_neg, expReal_add, expReal_neg, div_eq_mul_inv]

lemma expReal_strictMono : StrictMono expReal := by
  intro x y hxy
  have hdiff : 1 < expReal (y - x) := by
    have hge := expReal_ge_one_add_of_nonneg (by linarith : 0 ≤ y - x)
    linarith
  have hpos := expReal_pos x
  have hmul : expReal y = expReal x * expReal (y - x) := by
    rw [← expReal_add]; congr 1; ring
  rw [hmul]
  nlinarith

lemma expReal_mono : Monotone expReal := expReal_strictMono.monotone

lemma one_add_le_expReal (x : ℝ) : 1 + x ≤ expReal x := by
  by_cases hx0 : 0 ≤ x
  · exact expReal_ge_one_add_of_nonneg hx0
  · by_cases hx1 : x ≤ -1
    · linarith [expReal_pos x]
    · push_neg at hx0 hx1
      set u := -x
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u < 1 := by linarith
      have hle_geom : expReal u ≤ (1 - u)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hu0 hu1]
        unfold expReal
        refine (summable_expTerm u).tsum_le_tsum (fun n => ?_)
          (summable_geometric_of_lt_one hu0 hu1)
        unfold expTerm
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
        exact div_le_self (pow_nonneg hu0 n) hfac
      have h1u : 0 < 1 - u := by linarith
      have hexpu : 0 < expReal u := expReal_pos u
      have hinv : 1 - u ≤ (expReal u)⁻¹ := by
        rw [le_inv_comm₀ h1u hexpu]
        exact hle_geom
      have hneg : (expReal u)⁻¹ = expReal x := by
        rw [← expReal_neg]
        simp [u]
      rw [hneg] at hinv
      linarith

lemma expReal_convex {a b p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expReal (p * a + (1 - p) * b) ≤ p * expReal a + (1 - p) * expReal b := by
  set m := p * a + (1 - p) * b
  have ha : expReal m * (1 + (a - m)) ≤ expReal a := by
    have h1 := one_add_le_expReal (a - m)
    have h2 : expReal a = expReal m * expReal (a - m) := by
      rw [← expReal_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt (expReal_pos m))
  have hb : expReal m * (1 + (b - m)) ≤ expReal b := by
    have h1 := one_add_le_expReal (b - m)
    have h2 : expReal b = expReal m * expReal (b - m) := by
      rw [← expReal_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (le_of_lt (expReal_pos m))
  have hcomb :
      p * (expReal m * (1 + (a - m))) + (1 - p) * (expReal m * (1 + (b - m))) ≤
      p * expReal a + (1 - p) * expReal b := by
    exact add_le_add (mul_le_mul_of_nonneg_left ha hp0)
      (mul_le_mul_of_nonneg_left hb (by linarith))
  have hlhs :
      p * (expReal m * (1 + (a - m))) + (1 - p) * (expReal m * (1 + (b - m))) = expReal m := by
    simp only [m]
    ring
  linarith

lemma two_pow_mul_factorial_le_double_factorial (k : ℕ) :
    2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have hstep : 2 * (k + 1) ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
    calc 2 ^ k * 2 * ((k + 1) * k.factorial)
        = (2 * (k + 1)) * (2 ^ k * k.factorial) := by ring
      _ ≤ ((2 * k + 1 + 1) * (2 * k + 1)) * (2 * k).factorial :=
          Nat.mul_le_mul hstep ih
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

lemma cosh_le_expReal_sq_div_two (u : ℝ) :
    (expReal u + expReal (-u)) / 2 ≤ expReal (u ^ 2 / 2) := by
  let f : ℕ → ℝ := fun n => expTerm u n + expTerm (-u) n
  have hsum : expReal u + expReal (-u) = ∑' n : ℕ, f n := by
    unfold expReal
    exact ((summable_expTerm u).tsum_add (summable_expTerm (-u))).symm
  have hf_sum : Summable f := (summable_expTerm u).add (summable_expTerm (-u))
  have hs_even : Summable (fun k : ℕ => f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hs_odd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n :=
    tsum_even_add_odd hs_even hs_odd
  have hodd_zero : (∑' k : ℕ, f (2 * k + 1)) = 0 := by
    have hz : (fun k : ℕ => f (2 * k + 1)) = fun _ => (0 : ℝ) := by
      ext k
      dsimp only [f, expTerm]
      rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]
      ring
    rw [hz, tsum_zero]
  have heven_eq : (fun k : ℕ => f (2 * k) / 2) =
      fun k : ℕ => u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    ext k
    dsimp only [f, expTerm]
    rw [neg_pow, Even.neg_one_pow ⟨k, by omega⟩]
    ring
  have hcosh_eq : (expReal u + expReal (-u)) / 2 =
      ∑' k : ℕ, u ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [hsum, ← hsplit, hodd_zero, add_zero, ← tsum_div_const, heven_eq]
  rw [hcosh_eq]
  unfold expReal
  have hse2 : Summable (fun k : ℕ => u ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    rw [← heven_eq]
    exact hs_even.div_const 2
  refine hse2.tsum_le_tsum (fun k => ?_) (summable_expTerm (u ^ 2 / 2))
  unfold expTerm
  have hpow : (u ^ 2 / 2) ^ k / (k.factorial : ℝ) = u ^ (2 * k) / ((2 ^ k * k.factorial : ℕ) : ℝ) := by
    rw [div_pow, ← pow_mul]
    push_cast
    ring
  rw [hpow]
  have hnum : 0 ≤ u ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg u) k
  have hden1 : (0 : ℝ) < ((2 ^ k * k.factorial : ℕ) : ℝ) := by positivity
  have hden2 : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_double_factorial k
  exact div_le_div_of_nonneg_left hnum hden1 hden2

lemma abs_expReal_sub_one_le {h : ℝ} (hh : |h| ≤ 1 / 2) : |expReal h - 1| ≤ 2 * |h| := by
  by_cases h0 : 0 ≤ h
  · have hge : 1 ≤ expReal h := by linarith [one_add_le_expReal h]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg h0]
    have hneg_ge : 1 - h ≤ expReal (-h) := by linarith [one_add_le_expReal (-h)]
    have hmul : expReal h * expReal (-h) = 1 := by
      rw [← expReal_add, add_neg_cancel, expReal_zero]
    have hhalf : 1 / 2 ≤ 1 - h := by rw [abs_of_nonneg h0] at hh; linarith
    have hexph : expReal h * (1 - h) ≤ 1 := by
      calc expReal h * (1 - h) ≤ expReal h * expReal (-h) :=
            mul_le_mul_of_nonneg_left hneg_ge (le_of_lt (expReal_pos h))
        _ = 1 := hmul
    nlinarith
  · push_neg at h0
    have hle : expReal h ≤ 1 := by
      rw [← expReal_zero]
      exact expReal_mono (le_of_lt h0)
    rw [abs_of_nonpos (by linarith), abs_of_neg h0]
    linarith [one_add_le_expReal h]

lemma expReal_continuous : Continuous expReal := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  refine ⟨min (1 / 2) (ε / (4 * expReal x₀)), by positivity [expReal_pos x₀], ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx ⊢
  have hh1 : |x - x₀| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hx (min_le_left _ _))
  have hh2 : |x - x₀| < ε / (4 * expReal x₀) := lt_of_lt_of_le hx (min_le_right _ _)
  have hfac : expReal x - expReal x₀ = expReal x₀ * (expReal (x - x₀) - 1) := by
    have : expReal x = expReal x₀ * expReal (x - x₀) := by
      rw [← expReal_add]; congr 1; ring
    linarith
  rw [hfac, abs_mul, abs_of_pos (expReal_pos x₀)]
  have hbound := abs_expReal_sub_one_le hh1
  have hpos := expReal_pos x₀
  have h1 : expReal x₀ * |expReal (x - x₀) - 1| ≤ expReal x₀ * (2 * |x - x₀|) :=
    mul_le_mul_of_nonneg_left hbound (le_of_lt hpos)
  have h2 : expReal x₀ * (2 * |x - x₀|) < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 4 * expReal x₀)).mp hh2
    linarith
  linarith

lemma expReal_surj {y : ℝ} (hy : 0 < y) : ∃ x : ℝ, expReal x = y := by
  set b := max 0 y
  set a := -(max 0 y⁻¹)
  have hab : a ≤ b := by
    have h1 : 0 ≤ max 0 y := le_max_left _ _
    have h2 : 0 ≤ max 0 y⁻¹ := le_max_left _ _
    linarith
  have hfa : expReal a ≤ y := by
    rw [show a = -(max 0 y⁻¹) from rfl, expReal_neg]
    have hge : y⁻¹ ≤ expReal (max 0 y⁻¹) := by
      have := one_add_le_expReal (max 0 y⁻¹)
      have := le_max_right (0 : ℝ) y⁻¹
      linarith
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
    have := (inv_le_inv₀ (expReal_pos _) hyinv).mpr hge
    simpa using this
  have hfb : y ≤ expReal b := by
    have := one_add_le_expReal b
    have := le_max_right (0 : ℝ) y
    linarith
  have hmem : y ∈ Set.Icc (expReal a) (expReal b) := ⟨hfa, hfb⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab expReal_continuous.continuousOn hmem
  exact ⟨x, hx⟩

/-- Natural logarithm defined as the unique inverse of `expReal` on `(0, ∞)` (and `0` elsewhere). -/
noncomputable def logReal (y : ℝ) : ℝ :=
  if h : 0 < y then Classical.choose (expReal_surj h) else 0

lemma expReal_logReal {y : ℝ} (hy : 0 < y) : expReal (logReal y) = y := by
  unfold logReal
  rw [dif_pos hy]
  exact Classical.choose_spec (expReal_surj hy)

lemma logReal_expReal (x : ℝ) : logReal (expReal x) = x :=
  expReal_strictMono.injective (expReal_logReal (expReal_pos x))

lemma logReal_one : logReal 1 = 0 := by
  rw [← expReal_zero, logReal_expReal]

lemma logReal_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logReal (a * b) = logReal a + logReal b := by
  apply expReal_strictMono.injective
  rw [expReal_logReal (mul_pos ha hb), expReal_add, expReal_logReal ha, expReal_logReal hb]

lemma logReal_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logReal (a / b) = logReal a - logReal b := by
  apply expReal_strictMono.injective
  rw [expReal_logReal (div_pos ha hb), expReal_sub, expReal_logReal ha, expReal_logReal hb]

lemma logReal_nonneg {y : ℝ} (hy : 1 ≤ y) : 0 ≤ logReal y := by
  by_contra hlt
  push_neg at hlt
  have : expReal (logReal y) < expReal 0 := expReal_strictMono hlt
  rw [expReal_logReal (by linarith), expReal_zero] at this
  linarith

lemma logReal_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : logReal a ≤ logReal b := by
  by_contra hlt
  push_neg at hlt
  have : expReal (logReal b) < expReal (logReal a) := expReal_strictMono hlt
  rw [expReal_logReal ha, expReal_logReal (lt_of_lt_of_le ha hab)] at this
  linarith


/-! ## Section 0B: Self-Contained Borel σ-Algebras, Probability Measures, Products, and Lebesgue Integration -/

/-! ### Section 1: Borel σ-Algebras, Probability Measures, Dyadic Expectation, and Products -/

/-- The Borel σ-algebra generated by open sets of a topological space. -/
def borelMS (α : Type*) [TopologicalSpace α] : MeasurableSpace α :=
  MeasurableSpace.generateFrom {s : Set α | IsOpen s}

scoped instance instMeasurableSpaceReal : MeasurableSpace ℝ := borelMS ℝ

lemma measurableSet_of_isOpen {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsOpen s) :
    @MeasurableSet α (borelMS α) s :=
  MeasurableSpace.measurableSet_generateFrom hs

lemma measurableSet_of_isClosed {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsClosed s) :
    @MeasurableSet α (borelMS α) s := by
  simpa using (@measurableSet_of_isOpen α _ sᶜ hs.isOpen_compl).compl

lemma measurable_of_continuous_borel {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) :
    @Measurable α β (borelMS α) (borelMS β) f := by
  intro s hs
  induction hs with
  | basic t ht => exact measurableSet_of_isOpen (hf.isOpen_preimage t ht)
  | empty => exact @MeasurableSet.empty α (borelMS α)
  | compl t _ ih => exact ih.compl
  | iUnion g _ ih =>
    simpa [Set.preimage_iUnion] using MeasurableSet.iUnion ih

lemma measurableSet_Ioo_real (a b : ℝ) : MeasurableSet (Set.Ioo a b) :=
  measurableSet_of_isOpen isOpen_Ioo

lemma measurableSet_Icc_real (a b : ℝ) : MeasurableSet (Set.Icc a b) :=
  measurableSet_of_isClosed isClosed_Icc

lemma measurableSet_Ici_real (a : ℝ) : MeasurableSet (Set.Ici a) :=
  measurableSet_of_isClosed isClosed_Ici

lemma measurableSet_Ioi_real (a : ℝ) : MeasurableSet (Set.Ioi a) :=
  measurableSet_of_isOpen isOpen_Ioi

lemma measurableSet_Iic_real (a : ℝ) : MeasurableSet (Set.Iic a) :=
  measurableSet_of_isClosed isClosed_Iic

lemma measurableSet_Iio_real (a : ℝ) : MeasurableSet (Set.Iio a) :=
  measurableSet_of_isOpen isOpen_Iio

lemma measurableSet_Ico_real (a b : ℝ) : MeasurableSet (Set.Ico a b) :=
  (measurableSet_Ici_real a).inter (measurableSet_Iio_real b)

lemma measurableSet_singleton_real (a : ℝ) : MeasurableSet ({a} : Set ℝ) :=
  measurableSet_of_isClosed isClosed_singleton

/-- Borel σ-algebra on `Fin n → ℝ` coincides with the product σ-algebra `MeasurableSpace.pi`. -/
lemma borelMS_pi_fin_eq (n : ℕ) :
    borelMS (Fin n → ℝ) = MeasurableSpace.pi := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    -- Every open set in `Fin n → ℝ` is a countable union of rational open boxes
    let Q := {q : (Fin n → ℚ) × (Fin n → ℚ) |
      (Set.univ.pi fun i => Set.Ioo (q.1 i : ℝ) (q.2 i : ℝ)) ⊆ s}
    have hs_eq : s = ⋃ q ∈ Q, Set.univ.pi (fun i => Set.Ioo ((q.1 i : ℚ) : ℝ) ((q.2 i : ℚ) : ℝ)) := by
      ext x
      constructor
      · intro hx
        have hs' : IsOpen s := hs
        rw [Metric.isOpen_iff] at hs'
        obtain ⟨ε, hε, hball⟩ := hs' x hx
        have hq : ∀ i : Fin n, ∃ a b : ℚ, (a : ℝ) < x i ∧ x i < (b : ℝ) ∧
            x i - (a : ℝ) < ε ∧ (b : ℝ) - x i < ε := by
          intro i
          obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self (x i) hε)
          obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hε)
          exact ⟨a, b, ha2, hb1, by linarith, by linarith⟩
        choose a b ha1 hb1 ha2 hb2 using hq
        refine Set.mem_biUnion (x := (a, b)) ?_ ?_
        · intro y hy
          apply hball
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i
          have hyi := hy i (Set.mem_univ i)
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hyi.1, hyi.2, ha2 i, hb2 i]
        · intro i _
          exact ⟨ha1 i, hb1 i⟩
      · rintro ⟨_, ⟨q, rfl⟩, _, ⟨hq, rfl⟩, hx⟩
        exact hq hx
    rw [hs_eq]
    refine MeasurableSet.biUnion (Set.to_countable Q) fun q _ => ?_
    exact MeasurableSet.univ_pi fun i => measurableSet_Ioo_real _ _
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr ?_
    exact measurable_of_continuous_borel (continuous_apply i)

lemma measurable_of_continuous_fin_real {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Measurable f := by
  rw [← borelMS_pi_fin_eq n]
  exact measurable_of_continuous_borel hf

/-- Kolmogorov probability measure on a measurable space `(α, m)`. -/
structure ProbMeas (α : Type*) [MeasurableSpace α] where
  toFun : Set α → ℝ≥0∞
  empty : toFun ∅ = 0
  univ : toFun Set.univ = 1
  m_iUnion : ∀ f : ℕ → Set α, (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → toFun (⋃ n, f n) = ∑' n, toFun (f n)

instance instCoeFunProbMeas {α : Type*} [MeasurableSpace α] :
    CoeFun (ProbMeas α) (fun _ => Set α → ℝ≥0∞) :=
  ⟨ProbMeas.toFun⟩

namespace ProbMeas

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : ProbMeas α)

lemma union_disjoint {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : μ (s ∪ t) = μ s + μ t := by
  let f : ℕ → Set α := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hf_m : ∀ n, MeasurableSet (f n) := by
    rintro (_ | _ | _)
    · exact hs
    · exact ht
    · exact MeasurableSet.empty
  have hf_d : Pairwise (Disjoint on f) := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact (hij rfl).elim
    · exact hd
    · exact disjoint_empty _
    · exact hd.symm
    · exact (hij rfl).elim
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hunion : (⋃ n, f n) = s ∪ t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨_ | _ | n, hx⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · exact hx.elim
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  rw [← hunion, μ.m_iUnion f hf_m hf_d]
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [f]
  · intro b hb
    rcases b with _ | _ | b
    · simp at hb
    · simp at hb
    · exact μ.empty

lemma mono {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    μ s ≤ μ t := by
  have heq : t = s ∪ (t \ s) := (Set.union_diff_cancel h).symm
  rw [heq, μ.union_disjoint hs (ht.diff hs) disjoint_sdiff_self_right]
  exact le_self_add

lemma le_one {s : Set α} (hs : MeasurableSet s) : μ s ≤ 1 := by
  calc μ s ≤ μ Set.univ := μ.mono hs MeasurableSet.univ (Set.subset_univ s)
    _ = 1 := μ.univ

lemma ne_top {s : Set α} (hs : MeasurableSet s) : μ s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hs)

lemma add_compl {s : Set α} (hs : MeasurableSet s) : μ s + μ sᶜ = 1 := by
  rw [← μ.union_disjoint hs hs.compl disjoint_compl_right, Set.union_compl_self, μ.univ]

lemma compl_eq {s : Set α} (hs : MeasurableSet s) : μ sᶜ = 1 - μ s := by
  have h : μ sᶜ + μ s = 1 := by rw [add_comm, μ.add_compl hs]
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top hs) h

lemma diff_eq {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    μ (s \ t) = μ s - μ t := by
  have heq : s = t ∪ (s \ t) := (Set.union_diff_cancel h).symm
  have hadd : μ (s \ t) + μ t = μ s := by
    rw [add_comm, ← μ.union_disjoint ht (hs.diff ht) disjoint_sdiff_self_right, ← heq]
  exact ENNReal.eq_sub_of_add_eq (μ.ne_top ht) hadd

lemma biUnion_finset_disjoint {ι : Type*} (I : Finset ι) (f : ι → Set α)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) (hd : (I : Set ι).PairwiseDisjoint f) :
    μ (⋃ i ∈ I, f i) = ∑ i ∈ I, μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hma : MeasurableSet (f a) := hm a (Finset.mem_insert_self a s)
    have hms : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [μ.union_disjoint hma hms hdisj, ih]
    · intro i hi; exact hm i (Finset.mem_insert_of_mem hi)
    · exact hd.subset (Finset.subset_insert a s)

lemma iUnion_le (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n)) :
    μ (⋃ n, f n) ≤ ∑' n, μ (f n) := by
  let g : ℕ → Set α := fun n => f n \ ⋃ k < n, f k
  have hgm : ∀ n, MeasurableSet (g n) := fun n =>
    (hf n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => hf k)
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (g i) (g j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_biUnion hlt hxi.1)
  have hunion : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
    · intro hx
      classical
      let n := Nat.find hx
      refine ⟨n, Nat.find_spec hx, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hunion, μ.m_iUnion g hgm hgd]
  exact ENNReal.tsum_le_tsum fun n => μ.mono (hgm n) (hf n) Set.diff_subset

lemma biUnion_finset_le {ι : Type*} (I : Finset ι) (f : ι → Set α)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) :
    μ (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [μ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hma : MeasurableSet (f a) := hm a (Finset.mem_insert_self a s)
    have hms : MeasurableSet (⋃ i ∈ s, f i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hsub : f a ∪ (⋃ i ∈ s, f i) = f a ∪ ((⋃ i ∈ s, f i) \ f a) := by
      ext x; by_cases hx : x ∈ f a <;> simp [hx]
    rw [hsub, μ.union_disjoint hma (hms.diff hma) disjoint_sdiff_self_right]
    calc μ (f a) + μ ((⋃ i ∈ s, f i) \ f a)
        ≤ μ (f a) + μ (⋃ i ∈ s, f i) := by
          gcongr
          exact μ.mono (hms.diff hma) hms Set.diff_subset
      _ ≤ μ (f a) + ∑ i ∈ s, μ (f i) := by
          gcongr
          exact ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))

lemma iUnion_eq_iSup_of_monotone (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n))
    (hmono : Monotone f) : μ (⋃ n, f n) = ⨆ n, μ (f n) := by
  apply le_antisymm
  · let g : ℕ → Set α := fun n => match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
    have hgm : ∀ n, MeasurableSet (g n) := by
      rintro (_ | k)
      · exact hf 0
      · exact (hf (k + 1)).diff (hf k)
    have hgd : Pairwise (Disjoint on g) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rcases j with _ | j
      · omega
      change Disjoint (g i) (g (j + 1))
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hsub : g i ⊆ f j := by
        rcases i with _ | i
        · exact hmono (Nat.zero_le j)
        · exact Set.diff_subset.trans (hmono (Nat.lt_succ_iff.mp hlt))
      exact hxj.2 (hsub hxi)
    have hunion : (⋃ n, g n) = ⋃ n, f n := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨_ | k, hx⟩
        · exact ⟨0, hx⟩
        · exact ⟨k + 1, hx.1⟩
      · intro hx
        classical
        generalize hfind : Nat.find hx = n
        have hspec : x ∈ f n := hfind ▸ Nat.find_spec hx
        rcases n with _ | k
        · exact ⟨0, hspec⟩
        · refine ⟨k + 1, hspec, ?_⟩
          exact Nat.find_min hx (by omega)
    have hsum_range : ∀ N, ∑ k ∈ Finset.range (N + 1), μ (g k) = μ (f N) := by
      intro N
      induction N with
      | zero => simp [g]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have heq : f (N + 1) = f N ∪ g (N + 1) := by
          ext x
          by_cases hx : x ∈ f N
          · simp [hx, hmono (Nat.le_succ N) hx]
          · simp [g, hx]
        rw [heq, μ.union_disjoint (hf N) (hgm (N + 1)) disjoint_sdiff_self_right]
    rw [← hunion, μ.m_iUnion g hgm hgd, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rcases N with _ | N
    · simp
    · rw [hsum_range N]
      exact le_iSup (fun n => μ (f n)) N
  · exact iSup_le fun n => μ.mono (hf n) (MeasurableSet.iUnion hf) (Set.subset_iUnion f n)

lemma iInter_eq_iInf_of_antitone (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n))
    (hanti : Antitone f) : μ (⋂ n, f n) = ⨅ n, μ (f n) := by
  have hc : ∀ n, MeasurableSet (f n)ᶜ := fun n => (hf n).compl
  have hmc : Monotone (fun n => (f n)ᶜ) := fun i j hij => Set.compl_subset_compl.mpr (hanti hij)
  have hu := μ.iUnion_eq_iSup_of_monotone (fun n => (f n)ᶜ) hc hmc
  rw [← Set.compl_iInter, μ.compl_eq (MeasurableSet.iInter hf)] at hu
  have hstep : 1 - μ (⋂ n, f n) = 1 - ⨅ n, μ (f n) := by
    rw [hu]
    have h1 : ∀ n, μ (f n)ᶜ = 1 - μ (f n) := fun n => μ.compl_eq (hf n)
    simp_rw [h1]
    apply le_antisymm
    · exact iSup_le fun n => tsub_le_tsub_left (iInf_le (fun m => μ (f m)) n) (1 : ℝ≥0∞)
    · rw [tsub_le_iff_right]
      by_contra hlt
      push_neg at hlt
      have hle : ∀ n, 1 - μ (f n) ≤ ⨆ k, (1 - μ (f k)) :=
        fun n => le_iSup (fun k => (1 : ℝ≥0∞) - μ (f k)) n
      have hge : ∀ n, 1 - (⨆ k, (1 - μ (f k))) ≤ μ (f n) := by
        intro n
        rw [tsub_le_iff_right]
        calc (1 : ℝ≥0∞) = (1 - μ (f n)) + μ (f n) := (tsub_add_cancel_of_le (μ.le_one (hf n))).symm
          _ ≤ (⨆ k, (1 - μ (f k))) + μ (f n) := add_le_add_left (hle n) _
          _ = μ (f n) + ⨆ k, (1 - μ (f k)) := add_comm _ _
      have hinf : 1 - (⨆ k, (1 - μ (f k))) ≤ ⨅ n, μ (f n) := le_iInf hge
      have hsum : (1 : ℝ≥0∞) ≤ (⨆ k, (1 - μ (f k))) + ⨅ n, μ (f n) := by
        calc (1 : ℝ≥0∞) = (⨆ k, (1 - μ (f k))) + (1 - ⨆ k, (1 - μ (f k))) := by
              rw [add_comm, tsub_add_cancel_of_le (iSup_le fun _ => tsub_le_self)]
          _ ≤ (⨆ k, (1 - μ (f k))) + ⨅ n, μ (f n) := add_le_add_right hinf _
      exact not_lt_of_ge hsum hlt
  have hfin1 : μ (⋂ n, f n) ≤ 1 := μ.le_one (MeasurableSet.iInter hf)
  have hfin2 : (⨅ n, μ (f n)) ≤ 1 := (iInf_le _ 0).trans (μ.le_one (hf 0))
  have hadd : (1 - μ (⋂ n, f n)) + μ (⋂ n, f n) = (1 - ⨅ n, μ (f n)) + ⨅ n, μ (f n) := by
    rw [tsub_add_cancel_of_le hfin1, tsub_add_cancel_of_le hfin2]
  rw [hstep] at hadd
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp hadd

/-- Pushforward of a probability measure along a measurable map. -/
def map (e : α → β) (he : Measurable e) : ProbMeas β where
  toFun s := μ (e ⁻¹' s)
  empty := by simp [μ.empty]
  univ := by simp [μ.univ]
  m_iUnion f hf hd := by
    rw [Set.preimage_iUnion]
    exact μ.m_iUnion (fun n => e ⁻¹' f n) (fun n => he (hf n))
      (fun i j hij => (hd hij).preimage e)

/-- Dirac probability measure concentrated at a point. -/
noncomputable def dirac (x : α) : ProbMeas α where
  toFun s := by classical exact if x ∈ s then 1 else 0
  empty := by simp
  univ := by simp
  m_iUnion f _ hd := by
    classical
    by_cases hx : ∃ n, x ∈ f n
    · obtain ⟨n, hxn⟩ := hx
      rw [if_pos (Set.mem_iUnion.mpr ⟨n, hxn⟩)]
      rw [tsum_eq_single n]
      · simp [hxn]
      · intro k hkn
        have hdisj := hd hkn
        have hxnk : x ∉ f k := fun hxk => Set.disjoint_left.mp hdisj hxk hxn
        simp [hxnk]
    · rw [if_neg (by simpa using hx)]
      have hall : ∀ n, (if x ∈ f n then (1 : ℝ≥0∞) else 0) = 0 := by
        intro n
        exact if_neg fun hxn => hx ⟨n, hxn⟩
      simp [hall]

/-- Uniform probability measure on a nonempty finite discrete measurable space. -/
noncomputable def uniformFintype (γ : Type*) [Fintype γ] [Nonempty γ]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] : ProbMeas γ where
  toFun s := by
    classical
    exact ((Fintype.card γ : ℝ≥0∞)⁻¹) * ∑ x : γ, (dirac x) s
  empty := by simp [dirac]
  univ := by
    classical
    simp only [dirac, Set.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  m_iUnion f hf hd := by
    classical
    simp_rw [fun x : γ => (dirac x).m_iUnion f hf hd]
    rw [ENNReal.tsum_mul_left]
    congr 1
    exact (Summable.tsum_finsetSum (s := Finset.univ) fun _ _ => ENNReal.summable).symm

/-- Uniqueness of probability measures agreeing on a π-system generating the σ-algebra. -/
lemma ext_of_piSystem {μ₁ μ₂ : ProbMeas α} {C : Set (Set α)}
    (hgen : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (heq : ∀ s ∈ C, μ₁ s = μ₂ s) :
    ∀ s, MeasurableSet s → μ₁ s = μ₂ s := by
  refine MeasurableSpace.induction_on_inter hgen hpi (by rw [μ₁.empty, μ₂.empty])
    (fun t ht => heq t ht) (fun t htm ih => ?_) (fun f hfd hfm ih => ?_)
  · rw [μ₁.compl_eq htm, μ₂.compl_eq htm, ih]
  · rw [μ₁.m_iUnion f hfm hfd, μ₂.m_iUnion f hfm hfd]
    exact tsum_congr ih

end ProbMeas

/-! #### Bounded `[0, 1]`-Valued Measurable Functions and Dyadic Expectation -/

/-- A `[0, 1]`-valued function whose upper level sets `{c ≤ f x}` and `{c < f x}` are measurable. -/
def IsUnitMeasurable {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) : Prop :=
  (∀ x, f x ≤ 1) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x}) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c < f x})

namespace IsUnitMeasurable

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

lemma of_const (c : ℝ≥0∞) (hc : c ≤ 1) : IsUnitMeasurable (fun _ : α => c) := by
  refine ⟨fun _ => hc, fun a => ?_, fun a => ?_⟩
  · by_cases h : a ≤ c <;> simp [h]
  · by_cases h : a < c <;> simp [h]

lemma of_indicator {s : Set α} (hs : MeasurableSet s) (c : ℝ≥0∞) (hc : c ≤ 1) :
    IsUnitMeasurable (fun x => if x ∈ s then c else 0) := by
  refine ⟨fun x => by dsimp only; split_ifs <;> simp [hc], fun a => ?_, fun a => ?_⟩
  · by_cases h0 : a = 0
    · subst h0; simp
    · by_cases hac : a ≤ c
      · have : {x | a ≤ if x ∈ s then c else 0} = s := by
          ext x; by_cases hx : x ∈ s <;> simp [hx, hac, h0]
        rw [this]; exact hs
      · have : {x | a ≤ if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s <;> simp [hx, hac, h0]
        rw [this]; exact MeasurableSet.empty
  · by_cases hac : a < c
    · have : {x | a < if x ∈ s then c else 0} = s := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hac]
      rw [this]; exact hs
    · have : {x | a < if x ∈ s then c else 0} = ∅ := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hac]
      rw [this]; exact MeasurableSet.empty

lemma comp {f : β → ℝ≥0∞} {e : α → β} (hf : IsUnitMeasurable f) (he : Measurable e) :
    IsUnitMeasurable (fun x => f (e x)) :=
  ⟨fun x => hf.1 (e x), fun c => he (hf.2.1 c), fun c => he (hf.2.2 c)⟩

lemma one_sub {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsUnitMeasurable (fun x => 1 - f x) := by
  refine ⟨fun _ => tsub_le_self, fun c => ?_, fun c => ?_⟩
  · by_cases hc : c ≤ 1
    · have : {x | c ≤ 1 - f x} = {x | 1 - c < f x}ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
        have hf1 : f x ≤ 1 := hf.1 x
        have h1ne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
        have hfxne : f x ≠ ⊤ := ne_top_of_le_ne_top h1ne hf1
        have hcne : c ≠ ⊤ := ne_top_of_le_ne_top h1ne hc
        constructor
        · intro h
          rw [ENNReal.le_sub_iff_add_le_right hfxne hf1] at h
          rw [ENNReal.le_sub_iff_add_le_right hcne hc]
          rwa [add_comm]
        · intro h
          rw [ENNReal.le_sub_iff_add_le_right hcne hc] at h
          rw [ENNReal.le_sub_iff_add_le_right hfxne hf1]
          rwa [add_comm]
      rw [this]; exact (hf.2.2 (1 - c)).compl
    · have : {x | c ≤ 1 - f x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt tsub_le_self (not_le.mp hc)
      rw [this]; exact MeasurableSet.empty
  · by_cases hc : c < 1
    · have : {x | c < 1 - f x} = {x | 1 - c ≤ f x}ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
        have hf1 : f x ≤ 1 := hf.1 x
        have hfxne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hf1
        have hcne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
        have h1c_ne : 1 - c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
        have h1f_ne : 1 - f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
        rw [← ENNReal.toReal_lt_toReal hcne h1f_ne, ← ENNReal.toReal_lt_toReal hfxne h1c_ne,
          ENNReal.toReal_sub_of_le hf1 ENNReal.one_ne_top,
          ENNReal.toReal_sub_of_le hc.le ENNReal.one_ne_top]
        constructor <;> intro h <;> linarith
      rw [this]; exact (hf.2.1 (1 - c)).compl
    · have : {x | c < 1 - f x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans tsub_le_self (not_lt.mp hc)
      rw [this]; exact MeasurableSet.empty

lemma iSup {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsUnitMeasurable (fun x => ⨆ n, f n x) := by
  have hle : ∀ x, (⨆ n, f n x) ≤ 1 := fun x => iSup_le fun n => (hf n).1 x
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < ⨆ n, f n x} := by
    intro c
    have : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by
      ext x; simp [lt_iSup_iff]
    rw [this]; exact MeasurableSet.iUnion fun n => (hf n).2.2 c
  refine ⟨hle, fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hctop : c = ⊤
    · subst hctop
      have : {x | (⊤ : ℝ≥0∞) ≤ ⨆ n, f n x} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (hle x) ENNReal.one_lt_top
      rw [this]; exact MeasurableSet.empty
    · have : {x | c ≤ ⨆ n, f n x} = ⋂ k : ℕ, {x | c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h k
          refine lt_of_lt_of_le ?_ h
          exact ENNReal.sub_lt_self hctop hc0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
        · intro h
          by_contra hlt'
          push_neg at hlt'
          obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - ⨆ n, f n x := by
            have hpos : 0 < c - ⨆ n, f n x := tsub_pos_of_lt hlt'
            have hne : c - ⨆ n, f n x ≠ ⊤ := ne_top_of_le_ne_top hctop tsub_le_self
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
            refine ⟨k, ?_⟩
            have hcast : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1; norm_cast
            rw [hcast, ← ENNReal.ofReal_toReal hne]
            exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne) |>.mpr hk
          have hcontra := h k
          have hsub : (⨆ n, f n x) ≤ c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            have h1 : (⨆ n, f n x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c := by
              have hle1 : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c - ⨆ n, f n x := hk.le
              have hne_s : (⨆ n, f n x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hle x)
              calc (⨆ n, f n x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
                  ≤ (⨆ n, f n x) + (c - ⨆ n, f n x) := add_le_add_right hle1 _
                _ = c := add_tsub_cancel_of_le hlt'.le
            exact ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by simp)) h1
          exact not_lt_of_ge hsub hcontra
      rw [this]; exact MeasurableSet.iInter fun k => hlt _

lemma iInf {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsUnitMeasurable (fun x => ⨅ n, f n x) := by
  have h1 : (fun x => ⨅ n, f n x) = fun x => 1 - (⨆ n, (1 - f n x)) := by
    ext x
    have hfin : (⨅ n, f n x) ≤ 1 := (iInf_le (fun n => f n x) 0).trans ((hf 0).1 x)
    have hsup : (⨆ n, (1 - f n x)) = 1 - ⨅ n, f n x := by
      apply le_antisymm
      · exact iSup_le fun n => tsub_le_tsub_left (iInf_le (fun m => f m x) n) (1 : ℝ≥0∞)
      · rw [tsub_le_iff_right]
        by_contra hlt
        push_neg at hlt
        have hge : ∀ n, 1 - (⨆ k, (1 - f k x)) ≤ f n x := by
          intro n
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = (1 - f n x) + f n x := (tsub_add_cancel_of_le ((hf n).1 x)).symm
            _ ≤ (⨆ k, (1 - f k x)) + f n x := add_le_add_left (le_iSup (fun k => 1 - f k x) n) _
            _ = f n x + ⨆ k, (1 - f k x) := add_comm _ _
        have hsum : (1 : ℝ≥0∞) ≤ (⨆ k, (1 - f k x)) + ⨅ n, f n x := by
          calc (1 : ℝ≥0∞) = (⨆ k, (1 - f k x)) + (1 - ⨆ k, (1 - f k x)) := by
                rw [add_comm, tsub_add_cancel_of_le (iSup_le fun _ => tsub_le_self)]
            _ ≤ (⨆ k, (1 - f k x)) + ⨅ n, f n x := add_le_add_right (le_iInf hge) _
        exact not_lt_of_ge hsum hlt
    rw [hsup]
    have hadd : (1 - (1 - ⨅ n, f n x)) + (1 - ⨅ n, f n x) = (⨅ n, f n x) + (1 - ⨅ n, f n x) := by
      rw [tsub_add_cancel_of_le tsub_le_self, add_comm, tsub_add_cancel_of_le hfin]
    exact ((ENNReal.add_left_inj (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp hadd).symm
  rw [h1]
  exact (iSup fun n => (hf n).one_sub).one_sub

lemma min_one_add {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    IsUnitMeasurable (fun x => min 1 (f x + g x)) := by
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < min 1 (f x + g x)} := by
    intro c
    by_cases hc : c < 1
    · have heq : {x | c < min 1 (f x + g x)} =
          ⋃ (q : ℚ × ℚ) (_ : (0 : ℝ) ≤ q.1 ∧ (0 : ℝ) ≤ q.2 ∧
            c < ENNReal.ofReal (q.1 : ℝ) + ENNReal.ofReal (q.2 : ℝ)),
          ({x | ENNReal.ofReal (q.1 : ℝ) < f x} ∩ {x | ENNReal.ofReal (q.2 : ℝ) < g x}) ∪
          ({x | (0 : ℝ) = q.1 ∧ c < g x}) ∪ ({x | (0 : ℝ) = q.2 ∧ c < f x}) := by
        ext x
        simp only [lt_min_iff, hc, true_and, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_union,
          Set.mem_inter_iff]
        constructor
        · intro hfg
          by_cases hf0 : f x = 0
          · refine ⟨(0, 1), ⟨by norm_num, by norm_num, ?_⟩,
              Or.inl (Or.inr ⟨by norm_num, by simpa [hf0] using hfg⟩)⟩
            simpa using hc
          · by_cases hg0 : g x = 0
            · refine ⟨(1, 0), ⟨by norm_num, by norm_num, ?_⟩,
                Or.inr ⟨by norm_num, by simpa [hg0] using hfg⟩⟩
              simpa using hc
            · have hf_ne : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf.1 x)
              have hg_ne : g x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hg.1 x)
              have hc_ne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc le_top)
              have hsum_real : c.toReal < (f x).toReal + (g x).toReal := by
                rw [← ENNReal.toReal_add hf_ne hg_ne]
                exact (ENNReal.toReal_lt_toReal hc_ne (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩)).mpr hfg
              set ε := ((f x).toReal + (g x).toReal - c.toReal) / 2 with hε_def
              have hε : 0 < ε := by rw [hε_def]; linarith
              have hfpos : 0 < (f x).toReal := ENNReal.toReal_pos hf0 hf_ne
              have hgpos : 0 < (g x).toReal := ENNReal.toReal_pos hg0 hg_ne
              obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (max_lt hfpos (sub_lt_self (f x).toReal hε))
              obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (max_lt hgpos (sub_lt_self (g x).toReal hε))
              have hq1_0 : (0 : ℝ) ≤ q1 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1a)
              have hq2_0 : (0 : ℝ) ≤ q2 := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq2a)
              have hq1_e : (f x).toReal - ε < q1 := lt_of_le_of_lt (le_max_right _ _) hq1a
              have hq2_e : (g x).toReal - ε < q2 := lt_of_le_of_lt (le_max_right _ _) hq2a
              have hq_sum_gt : c.toReal < (q1 : ℝ) + (q2 : ℝ) := by rw [hε_def] at hq1_e hq2_e; linarith
              have hq_sum_pos : 0 < (q1 : ℝ) + (q2 : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq_sum_gt
              refine ⟨(q1, q2), ⟨hq1_0, hq2_0, ?_⟩, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
              · rw [← ENNReal.ofReal_add hq1_0 hq2_0, ← ENNReal.ofReal_toReal hc_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hq_sum_pos).mpr hq_sum_gt
              · rw [← ENNReal.ofReal_toReal hf_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hfpos).mpr hq1b
              · rw [← ENNReal.ofReal_toReal hg_ne]
                exact (ENNReal.ofReal_lt_ofReal_iff hgpos).mpr hq2b
        · rintro ⟨q, ⟨_, _, hqc⟩, (⟨hfq, hgq⟩ | ⟨_, hcg⟩) | ⟨_, hcf⟩⟩
          · exact lt_of_lt_of_le hqc (add_le_add hfq.le hgq.le)
          · exact lt_of_lt_of_le hcg le_add_self
          · exact lt_of_lt_of_le hcf le_self_add
      rw [heq]
      refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
      refine ((hf.2.2 _).inter (hg.2.2 _)).union ?_ |>.union ?_
      · by_cases h0 : (0 : ℝ) = q.1 <;> simp [h0, hg.2.2]
      · by_cases h0 : (0 : ℝ) = q.2 <;> simp [h0, hf.2.2]
    · have : {x | c < min 1 (f x + g x)} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc)
      rw [this]; exact MeasurableSet.empty
  -- Deduce `c ≤ min 1 (f + g)` from `<` via countable intersection
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hctop : c = ⊤
    · subst hctop
      have : {x | (⊤ : ℝ≥0∞) ≤ min 1 (f x + g x)} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
      rw [this]; exact MeasurableSet.empty
    · have : {x | c ≤ min 1 (f x + g x)} =
          ⋂ k : ℕ, {x | c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < min 1 (f x + g x)} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h k
          exact lt_of_lt_of_le
            (ENNReal.sub_lt_self hctop hc0 (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) h
        · intro h
          by_contra hlt'
          push_neg at hlt'
          have hpos : 0 < c - min 1 (f x + g x) := tsub_pos_of_lt hlt'
          have hne : c - min 1 (f x + g x) ≠ ⊤ := ne_top_of_le_ne_top hctop tsub_le_self
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
          have hk' : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < c - min 1 (f x + g x) := by
            have hcast : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
              congr 1; norm_cast
            rw [hcast, ← ENNReal.ofReal_toReal hne]
            exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).mpr hk
          have hsub : min 1 (f x + g x) ≤ c - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            have h1 : min 1 (f x + g x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ c :=
              calc min 1 (f x + g x) + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
                  ≤ min 1 (f x + g x) + (c - min 1 (f x + g x)) := add_le_add_right hk'.le _
                _ = c := add_tsub_cancel_of_le hlt'.le
            exact ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.mpr (by simp)) h1
          exact not_lt_of_ge hsub (h k)
      rw [this]; exact MeasurableSet.iInter fun k => hlt _

lemma add_of_le_one {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hle : ∀ x, f x + g x ≤ 1) : IsUnitMeasurable (fun x => f x + g x) := by
  have heq : (fun x => f x + g x) = fun x => min 1 (f x + g x) := by
    ext x; exact (min_eq_right (hle x)).symm
  rw [heq]; exact hf.min_one_add hg

lemma ofReal_min_one {h : α → ℝ} (hh : Measurable h) :
    IsUnitMeasurable (fun x => min 1 (ENNReal.ofReal (h x))) := by
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, fun c => ?_⟩
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hc1 : c ≤ 1
      · have hc_ne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc1
        have heq' : {x | c ≤ min 1 (ENNReal.ofReal (h x))} = h ⁻¹' Set.Ici c.toReal := by
          ext x
          simp only [le_min_iff, hc1, true_and, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro hle
            have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_ne
            by_contra hlt
            push_neg at hlt
            have : ENNReal.ofReal (h x) < ENNReal.ofReal c.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
            rw [ENNReal.ofReal_toReal hc_ne] at this
            exact not_lt_of_ge hle this
          · intro hge
            rw [← ENNReal.ofReal_toReal hc_ne]
            exact ENNReal.ofReal_le_ofReal hge
        rw [heq']; exact hh (measurableSet_Ici_real c.toReal)
      · have : {x | c ≤ min 1 (ENNReal.ofReal (h x))} = ∅ := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (min_le_left _ _) (not_le.mp hc1)
        rw [this]; exact MeasurableSet.empty
  · by_cases hc1 : c < 1
    · have hc_ne : c ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hc1 le_top)
      have heq : {x | c < min 1 (ENNReal.ofReal (h x))} = h ⁻¹' Set.Ioi c.toReal := by
        ext x
        simp only [lt_min_iff, hc1, true_and, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hlt
          by_contra hle
          push_neg at hle
          have : ENNReal.ofReal (h x) ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hle
          rw [ENNReal.ofReal_toReal hc_ne] at this
          exact not_le_of_gt hlt this
        · intro hgt
          have hpos : 0 < h x := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
          rw [← ENNReal.ofReal_toReal hc_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [heq]; exact hh (measurableSet_Ioi_real c.toReal)
    · have : {x | c < min 1 (ENNReal.ofReal (h x))} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc1)
      rw [this]; exact MeasurableSet.empty

end IsUnitMeasurable

/-- Lower dyadic layer-cake sum `2^{-n} ∑_{k=0}^{2^n-1} μ{ (k+1)/2^n ≤ f }`. -/
noncomputable def dyadicL {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}

/-- Upper dyadic layer-cake sum `2^{-n} ∑_{k=0}^{2^n-1} μ{ k/2^n < f }`. -/
noncomputable def dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
    ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}

/-- Expectation of a `[0, 1]`-valued measurable function under a probability measure `μ`. -/
noncomputable def probExpect {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, dyadicL n μ f

private lemma ennreal_two_pow_ne_zero (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))

private lemma ennreal_two_pow_ne_top (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.natCast_ne_top _

private lemma ennreal_div_two_pow_double (m n : ℕ) :
    ((2 * m : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) =
      (m : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  have h1 : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) = 2 * ((2 ^ n : ℕ) : ℝ≥0∞) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_ofNat, h1,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

private lemma sum_range_two_mul (M : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑ j ∈ Finset.range (2 * M), g j = ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_assoc]

private lemma ennreal_div_lt_div_of_lt {a b : ℕ} (hab : a < b) (n : ℕ) :
    ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, mul_comm ((b : ℕ) : ℝ≥0∞)]
  exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n))
    (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)) (by exact_mod_cast hab)

lemma dyadicL_le_dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicL n μ f ≤ dyadicU n μ f := by
  unfold dyadicL dyadicU
  gcongr with k _
  refine μ.mono (hf.2.1 _) (hf.2.2 _) fun x hx => ?_
  exact lt_of_lt_of_le (ennreal_div_lt_div_of_lt (Nat.lt_succ_self k) n) hx

lemma dyadicU_le_dyadicL_add {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU n μ f ≤ dyadicL n μ f + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold dyadicU dyadicL
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have hsum : ∑ k ∈ Finset.range (2 ^ n),
      μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}
      ≤ (∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) + 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, Finset.sum_range_succ']
    calc (∑ k ∈ Finset.range m, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) < f x}) +
          μ {x | ((0 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) < f x}
        ≤ (∑ k ∈ Finset.range m, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) ≤ f x}) + 1 := by
          refine add_le_add ?_ (μ.le_one (hf.2.2 _))
          exact Finset.sum_le_sum fun k _ => μ.mono (hf.2.2 _) (hf.2.1 _) fun x (hx : _ < f x) => le_of_lt hx
      _ ≤ (∑ k ∈ Finset.range (m + 1), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((m + 1 : ℕ) : ℝ≥0∞) ≤ f x}) + 1 := by
          refine add_le_add_left ?_ 1
          rw [Finset.sum_range_succ]
          exact le_self_add
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x}
      ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ((∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) + 1) := by
        gcongr
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        (∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [mul_add, mul_one]

lemma dyadicL_mono_step {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicL n μ f ≤ dyadicL (n + 1) μ f := by
  unfold dyadicL
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  rw [hpow, sum_range_two_mul]
  have hinv : ((2 * 2 ^ n : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm]
  rw [hinv, mul_assoc]
  have h2 : ∀ k ∈ Finset.range (2 ^ n),
      2 * μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} ≤
      μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} +
      μ {x | ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
    intro k _
    have heq : ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) =
        ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, ← pow_succ' 2 n, ennreal_div_two_pow_double]
    have hle1 : ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤
        ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← heq]
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ (2 * k + 1)) _
    rw [two_mul (μ _), heq]
    gcongr
    exact μ.mono (hf.2.1 _) (hf.2.1 _) fun x hx => le_trans hle1 hx
  have hsum := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at hsum
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}
      = (2 : ℝ≥0∞)⁻¹ * (2 * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        rw [mul_left_comm (2 : ℝ≥0∞)]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n),
          (μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} +
           μ {x | ((2 * k + 1 + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) ≤ f x})) := by
        gcongr

lemma dyadicU_anti_step {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU (n + 1) μ f ≤ dyadicU n μ f := by
  unfold dyadicU
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  rw [hpow, sum_range_two_mul]
  have hinv : ((2 * 2 ^ n : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_comm]
  rw [hinv, mul_assoc]
  have h2 : ∀ k ∈ Finset.range (2 ^ n),
      μ {x | ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} +
      μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} ≤
      2 * μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x} := by
    intro k _
    have heq : ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) =
        ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← pow_succ' 2 n, ennreal_div_two_pow_double]
    have hle1 : ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
        ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) := by
      rw [← heq]
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.le_succ (2 * k)) _
    rw [two_mul (μ _), heq]
    gcongr
    exact μ.mono (hf.2.2 _) (hf.2.2 _) fun x hx => lt_of_le_of_lt hle1 hx
  have hsum := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at hsum
  calc (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n),
          (μ {x | ((2 * k : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x} +
           μ {x | ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * 2 ^ n : ℕ) : ℝ≥0∞) < f x}))
      ≤ (2 : ℝ≥0∞)⁻¹ * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x})) := by
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ * (2 * (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x})) := by
        rw [mul_left_comm (2 : ℝ≥0∞)]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f x} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

lemma dyadicL_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : Monotone (fun n => dyadicL n μ f) :=
  monotone_nat_of_le_succ fun n => dyadicL_mono_step n μ hf

lemma dyadicU_anti {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : Antitone (fun n => dyadicU n μ f) :=
  antitone_nat_of_succ_le fun n => dyadicU_anti_step n μ hf

lemma dyadicL_le_probExpect {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : dyadicL n μ f ≤ probExpect μ f :=
  le_iSup (fun m => dyadicL m μ f) n

lemma probExpect_le_dyadicU {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : probExpect μ f ≤ dyadicU n μ f := by
  refine iSup_le fun m => ?_
  calc dyadicL m μ f ≤ dyadicL (max m n) μ f := dyadicL_mono μ hf (le_max_left m n)
    _ ≤ dyadicU (max m n) μ f := dyadicL_le_dyadicU _ μ hf
    _ ≤ dyadicU n μ f := dyadicU_anti μ hf (le_max_right m n)

lemma dyadicU_le_probExpect_add {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    dyadicU n μ f ≤ probExpect μ f + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
  (dyadicU_le_dyadicL_add n μ hf).trans (add_le_add_left (dyadicL_le_probExpect n μ f) _)

lemma probExpect_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) : probExpect μ f ≤ 1 := by
  calc probExpect μ f ≤ dyadicU 0 μ f := probExpect_le_dyadicU 0 μ hf
    _ ≤ 1 := by
      simp only [dyadicU, pow_zero, Nat.cast_one, inv_one, one_mul, Finset.range_one,
        Finset.sum_singleton, Nat.cast_zero, ENNReal.zero_div]
      exact μ.le_one (hf.2.2 0)

lemma probExpect_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) (h : ∀ x, f x ≤ g x) :
    probExpect μ f ≤ probExpect μ g := by
  refine iSup_le fun n => le_trans ?_ (dyadicL_le_probExpect n μ g)
  unfold dyadicL
  gcongr with k _
  exact μ.mono (hf.2.1 _) (hg.2.1 _) fun x hx => le_trans hx (h x)

lemma le_of_forall_add_inv_two_pow {a b : ℝ≥0∞}
    (h : ∀ n : ℕ, a ≤ b + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) : a ≤ b := by
  by_cases hb : b = ⊤
  · subst hb; exact le_top
  · by_contra hlt
    push_neg at hlt
    have hpos : 0 < a - b := tsub_pos_of_lt hlt
    by_cases ha : a = ⊤
    · subst ha
      have h0 := h 0
      simp only [pow_zero, Nat.cast_one, inv_one, top_le_iff] at h0
      exact absurd h0 (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.one_ne_top⟩)
    · have hne : a - b ≠ ⊤ := ne_top_of_le_ne_top ha tsub_le_self
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hne)
      have h2k : k + 1 ≤ 2 ^ (k + 1) := le_of_lt (Nat.lt_two_pow_self)
      have hinv_lt : ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < a - b := by
        have hcast : ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_le_inv]
          exact_mod_cast h2k
        refine lt_of_le_of_lt hcast ?_
        have h1 : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          congr 1; norm_cast
        rw [h1, ← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hpos.ne' hne)).mpr hk
      have hle := h (k + 1)
      have hlt2 : b + ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < a := by
        have h1 : b + ((2 ^ (k + 1) : ℕ) : ℝ≥0∞)⁻¹ < b + (a - b) :=
          ENNReal.add_lt_add_left hb hinv_lt
        rwa [add_tsub_cancel_of_le hlt.le] at h1
      exact not_lt_of_ge hle hlt2

lemma probExpect_indicator {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) (c : ℝ≥0∞) (hc : c ≤ 1) :
    probExpect μ (fun x => if x ∈ s then c else 0) = c * μ s := by
  have hf := IsUnitMeasurable.of_indicator hs c hc
  apply le_antisymm
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    refine le_trans (probExpect_le_dyadicU n μ hf) ?_
    unfold dyadicU
    have hsplit : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < if x ∈ s then c else 0} =
        if ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c then μ s else 0 := by
      intro k _
      by_cases hkc : ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c
      · rw [if_pos hkc]
        congr 1; ext x; by_cases hx : x ∈ s
        · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, hkc]
        · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, not_lt_zero]
      · rw [if_neg hkc]
        have : {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s
          · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, hkc, Set.mem_empty_iff_false]
          · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, not_lt_zero, Set.mem_empty_iff_false]
        rw [this, μ.empty]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc]
    set cnt := ((Finset.range (2 ^ n)).filter fun k =>
      ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).card
    have hcnt : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) ≤ c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      by_cases h0 : cnt = 0
      · simp [h0]
      · have hne : ((Finset.range (2 ^ n)).filter fun k =>
            ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        set m := ((Finset.range (2 ^ n)).filter fun k =>
          ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c).max' hne
        have hm_mem := Finset.max'_mem _ hne
        have hm_lt : ((m : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < c := (Finset.mem_filter.mp hm_mem).2
        have hcnt_le : cnt ≤ m + 1 := by
          calc cnt ≤ (Finset.range (m + 1)).card := by
                refine Finset.card_le_card fun k hk => Finset.mem_range.mpr ?_
                exact Nat.lt_succ_of_le (Finset.le_max' _ k hk)
            _ = m + 1 := Finset.card_range _
        calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞)
            ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) := by gcongr
          _ = ((m : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_comm, div_eq_mul_inv]
          _ ≤ c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := add_le_add_left hm_lt.le _
    calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) * μ s
        ≤ (c + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) * μ s := mul_le_mul_left hcnt _
      _ = c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * μ s := add_mul _ _ _
      _ ≤ c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * 1 := by gcongr; exact μ.le_one hs
      _ = c * μ s + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [mul_one]
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    have hsplit : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ if x ∈ s then c else 0} =
        if ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c then μ s else 0 := by
      intro k _
      have hnz : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact (ENNReal.div_pos (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
          (ennreal_two_pow_ne_top n)).ne'
      by_cases hkc : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c
      · rw [if_pos hkc]
        congr 1; ext x; by_cases hx : x ∈ s
        · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, hkc]
        · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, nonpos_iff_eq_zero, hnz]
      · rw [if_neg hkc]
        have : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ if x ∈ s then c else 0} = ∅ := by
          ext x; by_cases hx : x ∈ s
          · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, hkc, Set.mem_empty_iff_false]
          · simp only [Set.mem_setOf_eq, hx, ↓reduceIte, nonpos_iff_eq_zero, hnz, Set.mem_empty_iff_false]
        rw [this, μ.empty]
    have hL : dyadicL n μ (fun x => if x ∈ s then c else 0) =
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          (((Finset.range (2 ^ n)).filter fun k =>
            ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c).card : ℝ≥0∞) * μ s := by
      unfold dyadicL
      rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc]
    set cnt := ((Finset.range (2 ^ n)).filter fun k =>
      ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c).card
    have hc_le : c ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
      by_cases hfull : cnt = 2 ^ n
      · rw [hfull, ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)]
        exact le_trans hc le_self_add
      · have hlt : cnt < 2 ^ n := lt_of_le_of_ne
          (le_trans (Finset.card_filter_le _ _) (by simp)) hfull
        have hnot : ¬ (((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c) := by
          intro hmem
          have hsub : Finset.range (cnt + 1) ⊆ (Finset.range (2 ^ n)).filter fun k =>
              ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ c := by
            intro k hk
            rw [Finset.mem_range] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            refine le_trans ?_ hmem
            exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_of_lt hk) _
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this
          omega
        have hltc : c < ((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := not_le.mp hnot
        calc c ≤ ((cnt + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := hltc.le
          _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, add_mul, one_mul, mul_comm]
    calc c * μ s
        ≤ (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (cnt : ℝ≥0∞) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) * μ s :=
          mul_le_mul_left hc_le _
      _ = dyadicL n μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * μ s := by
          rw [add_mul, hL]
      _ ≤ probExpect μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * 1 := by
          gcongr
          · exact dyadicL_le_probExpect n μ _
          · exact μ.le_one hs
      _ = probExpect μ (fun x => if x ∈ s then c else 0) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [mul_one]

lemma probExpect_const {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (c : ℝ≥0∞) (hc : c ≤ 1) : probExpect μ (fun _ => c) = c := by
  simpa [μ.univ] using probExpect_indicator μ MeasurableSet.univ c hc

lemma probExpect_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (e : α → β) (he : Measurable e) (f : β → ℝ≥0∞) :
    probExpect (μ.map e he) f = probExpect μ (fun x => f (e x)) := by
  rfl

/-- Monotone Convergence Theorem for `[0, 1]`-valued measurable functions. -/
lemma probExpect_iSup_of_monotone {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ m, IsUnitMeasurable (f m))
    (hmono : ∀ m x, f m x ≤ f (m + 1) x) :
    probExpect μ (fun x => ⨆ m, f m x) = ⨆ m, probExpect μ (f m) := by
  have hsup : IsUnitMeasurable (fun x => ⨆ m, f m x) := IsUnitMeasurable.iSup hf
  apply le_antisymm
  · refine le_of_forall_add_inv_two_pow fun n => ?_
    refine le_trans (probExpect_le_dyadicU n μ hsup) ?_
    unfold dyadicU
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ⨆ m, f m x} =
        ⨆ m, μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x} := by
      intro k _
      have heq : {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < ⨆ m, f m x} =
          ⋃ m, {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x} := by
        ext x; simp [lt_iSup_iff]
      rw [heq]
      refine μ.iUnion_eq_iSup_of_monotone _ (fun m => (hf m).2.2 _) ?_
      exact monotone_nat_of_le_succ fun m x hx => lt_of_lt_of_le hx (hmono m x)
    rw [Finset.sum_congr rfl hterm]
    -- Finite sum of monotone iSups equals iSup of finite sums
    have hsum_sup : ∀ (I : Finset ℕ) (g : ℕ → ℕ → ℝ≥0∞),
        (∀ k, Monotone (g k)) →
        ∑ k ∈ I, ⨆ m, g k m = ⨆ m, ∑ k ∈ I, g k m := by
      intro I g hg
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        apply le_antisymm
        · rw [ENNReal.iSup_add]
          simp_rw [ENNReal.add_iSup]
          refine iSup_le fun m1 => iSup_le fun m2 => ?_
          calc g a m1 + ∑ k ∈ s, g k m2
              ≤ g a (max m1 m2) + ∑ k ∈ s, g k (max m1 m2) := by
                gcongr
                · exact hg a (le_max_left m1 m2)
                · exact hg _ (le_max_right m1 m2)
            _ = ∑ k ∈ insert a s, g k (max m1 m2) :=
                (Finset.sum_insert (f := fun k => g k (max m1 m2)) ha).symm
            _ ≤ ⨆ m, ∑ k ∈ insert a s, g k m := le_iSup (fun m => ∑ k ∈ insert a s, g k m) (max m1 m2)
        · refine iSup_le fun m => ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (le_iSup (g a) m) (le_iSup (fun m => ∑ k ∈ s, g k m) m)
    have hsum_apply := hsum_sup (Finset.range (2 ^ n))
      (fun k m => μ {x | ((k : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) < f m x})
      (fun k => monotone_nat_of_le_succ fun m =>
        μ.mono ((hf m).2.2 _) ((hf (m + 1)).2.2 _) fun x hx => lt_of_lt_of_le hx (hmono m x))
    rw [hsum_apply]
    rw [ENNReal.mul_iSup]
    refine iSup_le fun m => ?_
    calc dyadicU n μ (f m) ≤ probExpect μ (f m) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
          dyadicU_le_probExpect_add n μ (hf m)
      _ ≤ (⨆ j, probExpect μ (f j)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
          add_le_add_left (le_iSup (fun j => probExpect μ (f j)) m) _
  · exact iSup_le fun m => probExpect_mono μ (hf m) hsup fun x => le_iSup (fun j => f j x) m

/-- Reverse Fatou's Lemma for `[0, 1]`-valued measurable functions. -/
lemma limsup_probExpect_le {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ m, IsUnitMeasurable (f m)) :
    Filter.limsup (fun m => probExpect μ (f m)) Filter.atTop ≤
      probExpect μ (fun x => Filter.limsup (fun m => f m x) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  have hrhs : (fun x => Filter.limsup (fun m => f m x) Filter.atTop) =
      fun x => ⨅ M : ℕ, ⨆ m ≥ M, f m x := by
    ext x; exact Filter.limsup_eq_iInf_iSup_of_nat
  rw [hrhs]
  let h : ℕ → α → ℝ≥0∞ := fun M x => ⨆ k : ℕ, f (M + k) x
  have hh_eq : ∀ M x, (⨆ m ≥ M, f m x) = h M x := by
    intro M x
    apply le_antisymm
    · refine iSup₂_le fun m hm => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact le_iSup (fun k => f (M + k) x) k
    · exact iSup_le fun k => le_iSup₂_of_le (M + k) (Nat.le_add_right M k) le_rfl
  simp_rw [hh_eq]
  have hh_meas : ∀ M, IsUnitMeasurable (h M) := fun M => IsUnitMeasurable.iSup fun k => hf (M + k)
  have hh_anti : ∀ M x, h (M + 1) x ≤ h M x := fun M x =>
    iSup_le fun k => by
      have : M + 1 + k = M + (k + 1) := by omega
      rw [this]; exact le_iSup (fun j => f (M + j) x) (k + 1)
  have hg_meas : IsUnitMeasurable (fun x => ⨅ M, h M x) := IsUnitMeasurable.iInf hh_meas
  refine le_of_forall_add_inv_two_pow fun n => ?_
  have h1 : (⨅ M : ℕ, ⨆ m ≥ M, probExpect μ (f m)) ≤ ⨅ M : ℕ, probExpect μ (h M) := by
    refine le_iInf fun M => iInf_le_of_le M ?_
    refine iSup₂_le fun m hm => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact probExpect_mono μ (hf (M + k)) (hh_meas M) fun x => le_iSup (fun j => f (M + j) x) k
  refine le_trans h1 ?_
  have h2 : (⨅ M : ℕ, probExpect μ (h M)) ≤
      (⨅ M : ℕ, dyadicL n μ (h M)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    have hstep : ∀ M, probExpect μ (h M) ≤ dyadicL n μ (h M) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := fun M =>
      (probExpect_le_dyadicU n μ (hh_meas M)).trans (dyadicU_le_dyadicL_add n μ (hh_meas M))
    calc (⨅ M, probExpect μ (h M))
        ≤ ⨅ M, (dyadicL n μ (h M) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) := le_iInf fun M => (iInf_le _ M).trans (hstep M)
      _ = (⨅ M, dyadicL n μ (h M)) + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.iInf_add.symm
  refine le_trans h2 ?_
  gcongr
  -- Show `⨅ M, dyadicL n μ (h M) = dyadicL n μ (fun x => ⨅ M, h M x)`
  have hinf_eq : (⨅ M, dyadicL n μ (h M)) ≤ dyadicL n μ (fun x => ⨅ M, h M x) := by
    unfold dyadicL
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        ⨅ M, μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x} =
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ⨅ M, h M x} := by
      intro k _
      have heq : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ ⨅ M, h M x} =
          ⋂ M, {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x} := by
        ext x; simp [le_iInf_iff]
      rw [heq]
      exact (μ.iInter_eq_iInf_of_antitone _ (fun M => (hh_meas M).2.1 _)
        (antitone_nat_of_succ_le fun M x hx => le_trans hx (hh_anti M x))).symm
    have hsum_inf : ∀ (I : Finset ℕ) (g : ℕ → ℕ → ℝ≥0∞),
        (∀ k, Antitone (g k)) →
        ⨅ M, ∑ k ∈ I, g k M = ∑ k ∈ I, ⨅ M, g k M := by
      intro I g hg
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ← ih]
        apply le_antisymm
        · rw [ENNReal.iInf_add]
          simp_rw [ENNReal.add_iInf]
          refine le_iInf fun m1 => le_iInf fun m2 => ?_
          refine iInf_le_of_le (max m1 m2) ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (hg a (le_max_left m1 m2))
            (Finset.sum_le_sum fun k _ => hg k (le_max_right m1 m2))
        · refine le_iInf fun m => ?_
          rw [Finset.sum_insert ha]
          exact add_le_add (iInf_le _ m) (iInf_le _ m)
    rw [← ENNReal.mul_iInf (by simp)]
    have hsum_apply := hsum_inf (Finset.range (2 ^ n))
      (fun k M => μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ h M x})
      (fun k => antitone_nat_of_succ_le fun M =>
        μ.mono ((hh_meas (M + 1)).2.1 _) ((hh_meas M).2.1 _) fun x hx => le_trans hx (hh_anti M x))
    rw [hsum_apply]
    rw [Finset.sum_congr rfl hterm]
  exact hinf_eq.trans (dyadicL_le_probExpect n μ _)

/-- Discrete floor `stepNat n f x = #{k < 2^n | (k+1)/2^n ≤ f x}` satisfies
`2^n * dyadicL n μ f = ∑_{a=0}^{2^n} a * μ{stepNat = a}`. -/
private noncomputable def stepNat {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) : ℕ :=
  ((Finset.range (2 ^ n)).filter fun k =>
    ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x).card

private lemma stepNat_le {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) :
    stepNat n f x ≤ 2 ^ n :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma stepNat_ge_iff {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) {k : ℕ}
    (hk : k < 2 ^ n) :
    k + 1 ≤ stepNat n f x ↔ ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := by
  classical
  unfold stepNat
  set S := (Finset.range (2 ^ n)).filter fun j =>
    ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x
  constructor
  · intro hcard
    by_contra hnot
    have hsub : S ⊆ Finset.range k := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rw [Finset.mem_range]
      by_contra hge
      push_neg at hge
      apply hnot
      refine le_trans ?_ hj.2
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_succ hge) _
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range k)
    omega
  · intro hle
    have hsub : Finset.range (k + 1) ⊆ S := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      refine le_trans ?_ hle
      exact ENNReal.div_le_div_right (by exact_mod_cast Nat.succ_le_of_lt hj) _
    simpa using Finset.card_le_card hsub

private lemma stepNat_div_le {α : Type*} (n : ℕ) (f : α → ℝ≥0∞) (x : α) :
    ((stepNat n f x : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := by
  rcases h : stepNat n f x with _ | k
  · simp
  · have hlt : k < 2 ^ n := by have := stepNat_le n f x; omega
    exact (stepNat_ge_iff n f x hlt).mp (by omega)

private lemma lt_stepNat_succ_div {α : Type*} (n : ℕ) {f : α → ℝ≥0∞} {x : α} (hf1 : f x ≤ 1) :
    f x < ((stepNat n f x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
  by_cases hfull : stepNat n f x = 2 ^ n
  · rw [hfull]
    refine lt_of_le_of_lt hf1 ?_
    have h1 : (1 : ℝ≥0∞) = ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      (ENNReal.div_self (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)).symm
    rw [h1]
    exact ennreal_div_lt_div_of_lt (Nat.lt_succ_self (2 ^ n)) n
  · have hlt : stepNat n f x < 2 ^ n := lt_of_le_of_ne (stepNat_le n f x) hfull
    by_contra hge
    push_neg at hge
    have := (stepNat_ge_iff n f x hlt).mpr hge
    omega

private lemma measurableSet_stepNat_eq {α : Type*} [MeasurableSpace α] (n : ℕ)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (a : ℕ) :
    MeasurableSet {x | stepNat n f x = a} := by
  by_cases ha : a ≤ 2 ^ n
  · by_cases ha0 : a = 0
    · subst ha0
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      have : {x | stepNat n f x = 0} = {x | ((1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
        rw [← stepNat_ge_iff n f x hpos]
        omega
      rw [this]; exact (hf.2.1 _).compl
    · by_cases hafull : a = 2 ^ n
      · subst hafull
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have : {x | stepNat n f x = 2 ^ n} = {x | ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
          ext x
          simp only [Set.mem_setOf_eq]
          have hlt : m < 2 ^ n := by omega
          have h1 := stepNat_ge_iff n f x hlt
          have hm' : m + 1 = 2 ^ n := hm.symm
          rw [hm'] at h1
          have hle := stepNat_le n f x
          constructor <;> intro h
          · exact h1.mp (by omega)
          · have := h1.mpr h; omega
        rw [this]; exact hf.2.1 _
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have hlt1 : m < 2 ^ n := by omega
        have hlt2 : a < 2 ^ n := lt_of_le_of_ne ha hafull
        have : {x | stepNat n f x = a} =
            {x | ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} \
            {x | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_diff]
          have h1 := stepNat_ge_iff n f x hlt1
          have hm' : m + 1 = a := hm.symm
          rw [hm'] at h1
          have h2 := stepNat_ge_iff n f x hlt2
          rw [← h1, ← h2]
          omega
        rw [this]; exact (hf.2.1 _).diff (hf.2.1 _)
  · have : {x | stepNat n f x = a} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have := stepNat_le n f x; omega
    rw [this]; exact MeasurableSet.empty

private lemma sum_stepNat_eq_dyadicL {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    ∑ a ∈ Finset.range (2 ^ n + 1), (a : ℝ≥0∞) * μ {x | stepNat n f x = a} =
      ∑ k ∈ Finset.range (2 ^ n), μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} := by
  have hpart : ∀ k ∈ Finset.range (2 ^ n),
      μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} =
      ∑ a ∈ (Finset.range (2 ^ n + 1)).filter (fun a => k + 1 ≤ a),
        μ {x | stepNat n f x = a} := by
    intro k hk
    have hlt := Finset.mem_range.mp hk
    have heq : {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x} =
        ⋃ a ∈ (Finset.range (2 ^ n + 1)).filter (fun a => k + 1 ≤ a),
          {x | stepNat n f x = a} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
      rw [← stepNat_ge_iff n f x hlt]
      constructor
      · intro h; exact ⟨stepNat n f x, ⟨Nat.lt_succ_of_le (stepNat_le n f x), h⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
    rw [heq]
    refine μ.biUnion_finset_disjoint _ _ (fun a _ => measurableSet_stepNat_eq n hf a) ?_
    intro a1 _ a2 _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hne (h1.symm.trans h2)
  rw [Finset.sum_congr rfl hpart]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.range (2 ^ n)).filter (fun k => k + 1 ≤ a) = Finset.range a := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-- Per-level subadditivity of `dyadicL` for `min 1 (f + g)`. -/
private lemma dyadicL_min_one_add_le {α : Type*} [MeasurableSpace α] (n : ℕ) (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    dyadicL n μ (fun x => min 1 (f x + g x)) ≤
      dyadicL n μ f + dyadicL n μ g + ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hfg := hf.min_one_add hg
  let A : ℕ → Set α := fun a => {x | stepNat n f x = a}
  let B : ℕ → Set α := fun b => {x | stepNat n g x = b}
  let C : ℕ → Set α := fun c => {x | stepNat n (fun x => min 1 (f x + g x)) x = c}
  have hAm : ∀ a, MeasurableSet (A a) := measurableSet_stepNat_eq n hf
  have hBm : ∀ b, MeasurableSet (B b) := measurableSet_stepNat_eq n hg
  have hCm : ∀ c, MeasurableSet (C c) := measurableSet_stepNat_eq n hfg
  set R := Finset.range (2 ^ n + 1)
  have hpartA : ∀ a ∈ R, μ (A a) = ∑ b ∈ R, μ (A a ∩ B b) := by
    intro a _
    have heq : A a = ⋃ b ∈ R, (A a ∩ B b) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
      exact ⟨fun hx => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun b => A a ∩ B b) (fun b _ => (hAm a).inter (hBm b)) ?_
    intro b1 _ b2 _ hne
    change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  have hpartB : ∀ b ∈ R, μ (B b) = ∑ a ∈ R, μ (A a ∩ B b) := by
    intro b _
    have heq : B b = ⋃ a ∈ R, (A a ∩ B b) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
      exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl, hx⟩,
        fun ⟨_, _, _, hx⟩ => hx⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun a => A a ∩ B b) (fun a _ => (hAm a).inter (hBm b)) ?_
    intro a1 _ a2 _ hne
    change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  have hpartC : ∀ c ∈ R, μ (C c) = ∑ a ∈ R, ∑ b ∈ R, μ (C c ∩ (A a ∩ B b)) := by
    intro c _
    have h1 : C c = ⋃ a ∈ R, (C c ∩ A a) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
      exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ => hx⟩
    conv_lhs => rw [h1]
    rw [μ.biUnion_finset_disjoint R (fun a => C c ∩ A a) (fun a _ => (hCm c).inter (hAm a)) (by
      intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : C c ∩ A a = ⋃ b ∈ R, (C c ∩ (A a ∩ B b)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
      exact ⟨fun ⟨hc, ha⟩ => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hc, ha, rfl⟩,
        fun ⟨_, _, hc, ha, _⟩ => ⟨hc, ha⟩⟩
    conv_lhs => rw [h2]
    refine μ.biUnion_finset_disjoint R (fun b => C c ∩ (A a ∩ B b)) (fun b _ => (hCm c).inter ((hAm a).inter (hBm b))) ?_
    intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hne (h1.symm.trans h2)
  have hpartAB : ∀ a ∈ R, ∀ b ∈ R, μ (A a ∩ B b) = ∑ c ∈ R, μ (C c ∩ (A a ∩ B b)) := by
    intro a _ b _
    have heq : A a ∩ B b = ⋃ c ∈ R, (C c ∩ (A a ∩ B b)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, C]
      exact ⟨fun h => ⟨stepNat n (fun x => min 1 (f x + g x)) x,
        Nat.lt_succ_of_le (stepNat_le n _ x), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    conv_lhs => rw [heq]
    refine μ.biUnion_finset_disjoint R (fun c => C c ∩ (A a ∩ B b)) (fun c _ => (hCm c).inter ((hAm a).inter (hBm b))) ?_
    intro c1 _ c2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
  have hbound_c : ∀ a b c, (C c ∩ (A a ∩ B b)).Nonempty → c ≤ a + b + 1 := by
    rintro a b c ⟨x, hcx, hax, hbx⟩
    have hc_le : ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x + g x :=
      (hcx ▸ stepNat_div_le n (fun x => min 1 (f x + g x)) x).trans (min_le_right _ _)
    have hfa : f x < ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      hax ▸ lt_stepNat_succ_div n (hf.1 x)
    have hgb : g x < ((b + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
      hbx ▸ lt_stepNat_succ_div n (hg.1 x)
    have hsum_lt : ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) <
        ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
      calc ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x + g x := hc_le
        _ < ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) +
            ((b + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := ENNReal.add_lt_add hfa hgb
        _ = ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.add_div]; congr 1; push_cast; ring
    have hlt_nat : c < a + b + 2 := by
      by_contra hge; push_neg at hge
      have : ((a + b + 2 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          ((c : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by gcongr
      exact not_le_of_gt hsum_lt this
    omega
  have hcore : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) ≤
      (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1 := by
    have h1 : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) =
        ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
      calc ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
          = ∑ c ∈ R, ∑ a ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            rw [hpartC c hc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ a ∈ R, ∑ c ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := Finset.sum_comm
        _ = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : ∀ a ∈ R, ∀ b ∈ R,
        ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) ≤
        ((a : ℝ≥0∞) + (b : ℝ≥0∞) + 1) * μ (A a ∩ B b) := by
      intro a ha b hb
      rw [hpartAB a ha b hb, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hne : (C c ∩ (A a ∩ B b)).Nonempty
      · have hle := hbound_c a b c hne
        gcongr; exact_mod_cast hle
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]
    have h3 : ∑ a ∈ R, ∑ b ∈ R, ((a : ℝ≥0∞) + (b : ℝ≥0∞) + 1) * μ (A a ∩ B b) =
        (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1 := by
      have hsum_ab : ∑ a ∈ R, ∑ b ∈ R, μ (A a ∩ B b) = 1 := by
        have : ∑ a ∈ R, ∑ b ∈ R, μ (A a ∩ B b) = ∑ a ∈ R, μ (A a) :=
          Finset.sum_congr rfl fun a ha => (hpartA a ha).symm
        rw [this, ← μ.biUnion_finset_disjoint R A (fun a _ => hAm a) (by
          intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.symm.trans h2))]
        have huniv : (⋃ a ∈ R, A a) = Set.univ := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_univ, iff_true, R, A]
          exact ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl⟩
        rw [huniv, μ.univ]
      have hsumA : ∑ a ∈ R, ∑ b ∈ R, (a : ℝ≥0∞) * μ (A a ∩ B b) = ∑ a ∈ R, (a : ℝ≥0∞) * μ (A a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.mul_sum, ← hpartA a ha]
      have hsumB : ∑ a ∈ R, ∑ b ∈ R, (b : ℝ≥0∞) * μ (A a ∩ B b) = ∑ b ∈ R, (b : ℝ≥0∞) * μ (B b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.mul_sum, ← hpartB b hb]
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      rw [hsumA, hsumB, hsum_ab]
    rw [h1, ← h3]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h2 a ha b hb
  unfold dyadicL
  rw [← sum_stepNat_eq_dyadicL n μ hfg, ← sum_stepNat_eq_dyadicL n μ hf,
    ← sum_stepNat_eq_dyadicL n μ hg]
  calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
      ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ((∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) + 1) := by gcongr
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) +
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [mul_add, mul_add, mul_one]

/-- Subadditivity of `probExpect` for `min 1 (f + g)`. -/
lemma probExpect_min_one_add_le {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g) :
    probExpect μ (fun x => min 1 (f x + g x)) ≤ probExpect μ f + probExpect μ g := by
  have hfg := hf.min_one_add hg
  refine iSup_le fun n => le_of_forall_add_inv_two_pow fun m => ?_
  calc dyadicL n μ (fun x => min 1 (f x + g x))
      ≤ dyadicL (max n m) μ (fun x => min 1 (f x + g x)) := dyadicL_mono μ hfg (le_max_left n m)
    _ ≤ dyadicL (max n m) μ f + dyadicL (max n m) μ g + ((2 ^ (max n m) : ℕ) : ℝ≥0∞)⁻¹ :=
        dyadicL_min_one_add_le (max n m) μ hf hg
    _ ≤ probExpect μ f + probExpect μ g + ((2 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
        refine add_le_add (add_le_add (dyadicL_le_probExpect _ μ f) (dyadicL_le_probExpect _ μ g)) ?_
        exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_max_right n m))

/-- Additivity of `probExpect` when `f + g ≤ 1`. -/
lemma probExpect_add_of_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hle : ∀ x, f x + g x ≤ 1) :
    probExpect μ (fun x => f x + g x) = probExpect μ f + probExpect μ g := by
  have hfg := hf.add_of_le_one hg hle
  apply le_antisymm
  · have hmin : (fun x => f x + g x) = fun x => min 1 (f x + g x) := by
      ext x; exact (min_eq_right (hle x)).symm
    rw [hmin]; exact probExpect_min_one_add_le μ hf hg
  · -- Lower bound: `dyadicL n f + dyadicL n g ≤ dyadicL n (f + g)` for every `n`
    have hlow : ∀ n, dyadicL n μ f + dyadicL n μ g ≤ dyadicL n μ (fun x => f x + g x) := by
      intro n
      let A : ℕ → Set α := fun a => {x | stepNat n f x = a}
      let B : ℕ → Set α := fun b => {x | stepNat n g x = b}
      let C : ℕ → Set α := fun c => {x | stepNat n (fun x => f x + g x) x = c}
      have hAm : ∀ a, MeasurableSet (A a) := measurableSet_stepNat_eq n hf
      have hBm : ∀ b, MeasurableSet (B b) := measurableSet_stepNat_eq n hg
      have hCm : ∀ c, MeasurableSet (C c) := measurableSet_stepNat_eq n hfg
      set R := Finset.range (2 ^ n + 1)
      have hpartA : ∀ a ∈ R, μ (A a) = ∑ b ∈ R, μ (A a ∩ B b) := by
        intro a _
        have heq : A a = ⋃ b ∈ R, (A a ∩ B b) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
          exact ⟨fun hx => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hx, rfl⟩,
            fun ⟨_, _, hx, _⟩ => hx⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun b => A a ∩ B b) (fun b _ => (hAm a).inter (hBm b)) ?_
        intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      have hpartB : ∀ b ∈ R, μ (B b) = ∑ a ∈ R, μ (A a ∩ B b) := by
        intro b _
        have heq : B b = ⋃ a ∈ R, (A a ∩ B b) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
          exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), rfl, hx⟩,
            fun ⟨_, _, _, hx⟩ => hx⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun a => A a ∩ B b) (fun a _ => (hAm a).inter (hBm b)) ?_
        intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
      have hpartC : ∀ c ∈ R, μ (C c) = ∑ a ∈ R, ∑ b ∈ R, μ (C c ∩ (A a ∩ B b)) := by
        intro c _
        have h1 : C c = ⋃ a ∈ R, (C c ∩ A a) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, A]
          exact ⟨fun hx => ⟨stepNat n f x, Nat.lt_succ_of_le (stepNat_le n f x), hx, rfl⟩,
            fun ⟨_, _, hx, _⟩ => hx⟩
        conv_lhs => rw [h1]
        rw [μ.biUnion_finset_disjoint R (fun a => C c ∩ A a) (fun a _ => (hCm c).inter (hAm a)) (by
          intro a1 _ a2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2))]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2 : C c ∩ A a = ⋃ b ∈ R, (C c ∩ (A a ∩ B b)) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, B]
          exact ⟨fun ⟨hc, ha⟩ => ⟨stepNat n g x, Nat.lt_succ_of_le (stepNat_le n g x), hc, ha, rfl⟩,
            fun ⟨_, _, hc, ha, _⟩ => ⟨hc, ha⟩⟩
        conv_lhs => rw [h2]
        refine μ.biUnion_finset_disjoint R (fun b => C c ∩ (A a ∩ B b)) (fun b _ => (hCm c).inter ((hAm a).inter (hBm b))) ?_
        intro b1 _ b2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact hne (h1.symm.trans h2)
      have hpartAB : ∀ a ∈ R, ∀ b ∈ R, μ (A a ∩ B b) = ∑ c ∈ R, μ (C c ∩ (A a ∩ B b)) := by
        intro a _ b _
        have heq : A a ∩ B b = ⋃ c ∈ R, (C c ∩ (A a ∩ B b)) := by
          ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, R, C]
          exact ⟨fun h => ⟨stepNat n (fun x => f x + g x) x,
            Nat.lt_succ_of_le (stepNat_le n _ x), rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
        conv_lhs => rw [heq]
        refine μ.biUnion_finset_disjoint R (fun c => C c ∩ (A a ∩ B b)) (fun c _ => (hCm c).inter ((hAm a).inter (hBm b))) ?_
        intro c1 _ c2 _ hne; change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
      have hbound_ab : ∀ a b c, (C c ∩ (A a ∩ B b)).Nonempty → a + b ≤ c := by
        rintro a b c ⟨x, hcx, hax, hbx⟩
        have hfa : ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x := hax ▸ stepNat_div_le n f x
        have hgb : ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x := hbx ▸ stepNat_div_le n g x
        have hlt : f x + g x < ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) :=
          hcx ▸ lt_stepNat_succ_div n (hle x)
        have hsum_lt : ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) <
            ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
          calc ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)
              = ((a : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) +
                ((b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, ENNReal.add_div]
            _ ≤ f x + g x := add_le_add hfa hgb
            _ < ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := hlt
        have hlt_nat : a + b < c + 1 := by
          by_contra hge; push_neg at hge
          have : ((c + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              ((a + b : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by gcongr
          exact not_le_of_gt hsum_lt this
        omega
      have hcore : (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) ≤
          ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) := by
        have h1 : ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c) =
            ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
          calc ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c)
              = ∑ c ∈ R, ∑ a ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := by
                refine Finset.sum_congr rfl fun c hc => ?_
                rw [hpartC c hc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
            _ = ∑ a ∈ R, ∑ c ∈ R, ∑ b ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) := Finset.sum_comm
            _ = ∑ a ∈ R, ∑ b ∈ R, ∑ c ∈ R, (c : ℝ≥0∞) * μ (C c ∩ (A a ∩ B b)) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have h3 : ∑ a ∈ R, ∑ b ∈ R, ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * μ (A a ∩ B b) =
            (∑ a ∈ R, (a : ℝ≥0∞) * μ (A a)) + (∑ b ∈ R, (b : ℝ≥0∞) * μ (B b)) := by
          have hsumA : ∑ a ∈ R, ∑ b ∈ R, (a : ℝ≥0∞) * μ (A a ∩ B b) = ∑ a ∈ R, (a : ℝ≥0∞) * μ (A a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.mul_sum, ← hpartA a ha]
          have hsumB : ∑ a ∈ R, ∑ b ∈ R, (b : ℝ≥0∞) * μ (A a ∩ B b) = ∑ b ∈ R, (b : ℝ≥0∞) * μ (B b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [← Finset.mul_sum, ← hpartB b hb]
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [hsumA, hsumB]
        rw [h1, ← h3]
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hpartAB a ha b hb, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hne : (C c ∩ (A a ∩ B b)).Nonempty
        · have hle' := hbound_ab a b c hne
          gcongr; exact_mod_cast hle'
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, μ.empty, mul_zero, mul_zero]
      unfold dyadicL
      rw [← sum_stepNat_eq_dyadicL n μ hfg, ← sum_stepNat_eq_dyadicL n μ hf,
        ← sum_stepNat_eq_dyadicL n μ hg, ← mul_add]
      gcongr
    unfold probExpect
    rw [ENNReal.iSup_add]
    simp_rw [ENNReal.add_iSup]
    refine iSup_le fun n1 => iSup_le fun n2 => ?_
    calc dyadicL n1 μ f + dyadicL n2 μ g
        ≤ dyadicL (max n1 n2) μ f + dyadicL (max n1 n2) μ g :=
          add_le_add (dyadicL_mono μ hf (le_max_left n1 n2)) (dyadicL_mono μ hg (le_max_right n1 n2))
      _ ≤ dyadicL (max n1 n2) μ (fun x => f x + g x) := hlow (max n1 n2)
      _ ≤ ⨆ n, dyadicL n μ (fun x => f x + g x) := le_iSup (fun n => dyadicL n μ (fun x => f x + g x)) (max n1 n2)

lemma probExpect_le_add_of_le_add {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g h : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    (hh : IsUnitMeasurable h) (hle : ∀ x, f x ≤ g x + h x) :
    probExpect μ f ≤ probExpect μ g + probExpect μ h := by
  calc probExpect μ f ≤ probExpect μ (fun x => min 1 (g x + h x)) :=
        probExpect_mono μ hf (hg.min_one_add hh) fun x => le_min (hf.1 x) (hle x)
    _ ≤ probExpect μ g + probExpect μ h := probExpect_min_one_add_le μ hg hh

lemma probExpect_finset_sum_of_le_one {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ I, IsUnitMeasurable (f i))
    (hle : ∀ x, ∑ i ∈ I, f i x ≤ 1) :
    probExpect μ (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, probExpect μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact probExpect_const μ 0 (zero_le 1)
  | insert a s ha ih =>
    have hfa : IsUnitMeasurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsUnitMeasurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hle_s : ∀ x, ∑ i ∈ s, f i x ≤ 1 := fun x => by
      have hx := hle x
      rw [Finset.sum_insert ha] at hx
      exact (le_add_self (a := ∑ i ∈ s, f i x) (b := f a x)).trans hx
    have hsum_m : IsUnitMeasurable (fun x => ∑ i ∈ s, f i x) := by
      clear ih hfa hle ha hf
      induction s using Finset.induction_on with
      | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le 1)
      | insert b t hb iht =>
        have hfb := hfs b (Finset.mem_insert_self b t)
        have hft : ∀ i ∈ t, IsUnitMeasurable (f i) := fun i hi => hfs i (Finset.mem_insert_of_mem hi)
        have hlet : ∀ x, ∑ i ∈ t, f i x ≤ 1 := fun x => by
          have hx := hle_s x
          rw [Finset.sum_insert hb] at hx
          exact (le_add_self (a := ∑ i ∈ t, f i x) (b := f b x)).trans hx
        simpa [Finset.sum_insert hb] using hfb.add_of_le_one (iht hft hlet)
          (fun x => by simpa [Finset.sum_insert hb] using hle_s x)
    simp_rw [Finset.sum_insert ha]
    rw [probExpect_add_of_le_one μ hfa hsum_m (fun x => by simpa [Finset.sum_insert ha] using hle x),
      ih hfs hle_s]

lemma probExpect_tsum_of_le_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n))
    (hle : ∀ x, ∑' n, f n x ≤ 1) :
    probExpect μ (fun x => ∑' n, f n x) = ∑' n, probExpect μ (f n) := by
  have hpart_le : ∀ N x, ∑ k ∈ Finset.range N, f k x ≤ 1 := fun N x =>
    (ENNReal.sum_le_tsum (Finset.range N)).trans (hle x)
  have hpart_m : ∀ N, IsUnitMeasurable (fun x => ∑ k ∈ Finset.range N, f k x) := by
    intro N
    induction N with
    | zero => simpa using IsUnitMeasurable.of_const 0 (zero_le 1)
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add_of_le_one (hf N) fun x => by simpa [Finset.sum_range_succ] using hpart_le (N + 1) x
  have htsum_sup : (fun x => ∑' n, f n x) = fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, f k x := by
    ext x; exact ENNReal.tsum_eq_iSup_nat
  rw [htsum_sup, probExpect_iSup_of_monotone μ hpart_m (fun N x => by
    rw [Finset.sum_range_succ]; exact le_self_add)]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  exact probExpect_finset_sum_of_le_one μ (Finset.range N) f (fun k _ => hf k) (hpart_le N)

/-! #### Product Probability Measures and Tonelli's Theorem -/

lemma isPiSystem_prod_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    IsPiSystem (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}) := by
  rintro _ ⟨s1, hs1, t1, ht1, rfl⟩ _ ⟨s2, hs2, t2, ht2, rfl⟩ _
  rw [Set.prod_inter_prod]
  exact ⟨s1 ∩ s2, hs1.inter hs2, t1 ∩ t2, ht1.inter ht2, rfl⟩

lemma isUnitMeasurable_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : ProbMeas β) {E : Set (α × β)} (hE : MeasurableSet E) :
    IsUnitMeasurable (fun x => ν {y | (x, y) ∈ E}) := by
  refine MeasurableSpace.induction_on_inter
    (s := Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod_measurable ?_ ?_ ?_ ?_ E hE
  · simpa [ν.empty] using IsUnitMeasurable.of_const 0 (zero_le 1)
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    have heq : (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = fun x => if x ∈ s then ν t else 0 := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, ν.empty]
    rw [heq]
    exact IsUnitMeasurable.of_indicator hs (ν t) (ν.le_one ht)
  · intro t htm ih
    have heq : (fun x => ν {y | (x, y) ∈ tᶜ}) = fun x => 1 - ν {y | (x, y) ∈ t} := by
      ext x
      have hms : MeasurableSet {y | (x, y) ∈ t} := htm.preimage (measurable_prodMk_left)
      exact ν.compl_eq hms
    rw [heq]; exact ih.one_sub
  · intro f hfd hfm ih
    have heq : (fun x => ν {y | (x, y) ∈ ⋃ n, f n}) = fun x => ∑' n, ν {y | (x, y) ∈ f n} := by
      ext x
      have hu : {y | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y | (x, y) ∈ f n} := by ext y; simp
      rw [hu]
      refine ν.m_iUnion _ (fun n => (hfm n).preimage measurable_prodMk_left) ?_
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro y hyi hyj
      exact Set.disjoint_left.mp (hfd hij) hyi hyj
    have hle : ∀ x, ∑' n, ν {y | (x, y) ∈ f n} ≤ 1 := by
      intro x
      rw [← congr_fun heq x]
      exact ν.le_one ((MeasurableSet.iUnion hfm).preimage measurable_prodMk_left)
    have hpart_m : ∀ N, IsUnitMeasurable (fun x => ∑ k ∈ Finset.range N, ν {y | (x, y) ∈ f k}) := by
      intro N
      induction N with
      | zero => simpa using IsUnitMeasurable.of_const 0 (zero_le 1)
      | succ N ihN =>
        simp_rw [Finset.sum_range_succ]
        exact ihN.add_of_le_one (ih N) fun x =>
          (ENNReal.sum_le_tsum (Finset.range (N + 1))).trans (hle x) |>.trans_eq rfl |>
            fun h => by simpa [Finset.sum_range_succ] using h
    rw [heq]
    have hsup : (fun x => ∑' n, ν {y | (x, y) ∈ f n}) =
        fun x => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ν {y | (x, y) ∈ f k} := by
      ext x; exact ENNReal.tsum_eq_iSup_nat
    rw [hsup]; exact IsUnitMeasurable.iSup hpart_m

/-- Product probability measure `μ ⊗ ν` on `α × β`. -/
noncomputable def prodProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) : ProbMeas (α × β) where
  toFun E := probExpect μ (fun x => ν {y | (x, y) ∈ E})
  empty := by simpa [ν.empty] using probExpect_const μ 0 (zero_le 1)
  univ := by simpa [ν.univ] using probExpect_const μ 1 le_rfl
  m_iUnion f hf hd := by
    have hslice : ∀ x, ν {y | (x, y) ∈ ⋃ n, f n} = ∑' n, ν {y | (x, y) ∈ f n} := by
      intro x
      have hu : {y | (x, y) ∈ ⋃ n, f n} = ⋃ n, {y | (x, y) ∈ f n} := by ext y; simp
      rw [hu]
      refine ν.m_iUnion _ (fun n => (hf n).preimage measurable_prodMk_left) ?_
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]; intro y hyi hyj
      exact Set.disjoint_left.mp (hd hij) hyi hyj
    simp_rw [hslice]
    refine probExpect_tsum_of_le_one μ (fun n => isUnitMeasurable_slice ν (hf n)) fun x => ?_
    rw [← hslice x]
    exact ν.le_one ((MeasurableSet.iUnion hf).preimage measurable_prodMk_left)

lemma prodProb_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    prodProb μ ν (s ×ˢ t) = μ s * ν t := by
  change probExpect μ (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = μ s * ν t
  have heq : (fun x => ν {y | (x, y) ∈ s ×ˢ t}) = fun x => if x ∈ s then ν t else 0 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx, ν.empty]
  rw [heq, probExpect_indicator μ hs (ν t) (ν.le_one ht), mul_comm]

lemma prodProb_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {E : Set (α × β)} (hE : MeasurableSet E) :
    prodProb μ ν E = probExpect ν (fun y => μ {x | (x, y) ∈ E}) := by
  have hswap : (prodProb ν μ).map Prod.swap measurable_swap E =
      probExpect ν (fun y => μ {x | (x, y) ∈ E}) := rfl
  rw [← hswap]
  refine ProbMeas.ext_of_piSystem generateFrom_prod.symm
    isPiSystem_prod_measurable ?_ E hE
  rintro _ ⟨s, hs, t, ht, rfl⟩
  rw [prodProb_prod μ ν hs ht]
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by ext ⟨y, x⟩; simp [and_comm]
  show μ s * ν t = prodProb ν μ (Prod.swap ⁻¹' (s ×ˢ t))
  rw [hpre, prodProb_prod ν μ ht hs, mul_comm]

lemma isUnitMeasurable_probExpect_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    IsUnitMeasurable (fun x => probExpect ν (fun y => F (x, y))) := by
  unfold probExpect
  refine IsUnitMeasurable.iSup fun n => ?_
  unfold dyadicL
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
    intro k _
    have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
    set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
    have hc1 : c ≤ 1 := by
      rw [ENNReal.inv_le_one]
      exact_mod_cast Nat.one_le_two_pow
    have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
    have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
    refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by simpa using hc1), fun a => ?_, fun a => ?_⟩
    · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
          {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
        ext x; simp only [Set.mem_setOf_eq, ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt), mul_comm]
      rw [this]; exact hslice.2.1 _
    · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
          {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
        ext x
        simp only [Set.mem_setOf_eq]
        constructor
        · intro h
          rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
        · intro h
          rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
      rw [this]; exact hslice.2.2 _
  have hsum_eq : (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Finset.range (2 ^ n), ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) =
      fun x => ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} := by
    ext x; rw [Finset.mul_sum]
  rw [hsum_eq]
  have hle_sum : ∀ (I : Finset ℕ), I ⊆ Finset.range (2 ^ n) →
      IsUnitMeasurable (fun x => ∑ k ∈ I, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
    intro I hI
    classical
    induction I using Finset.induction_on with
    | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le 1)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (hterm a (hI (Finset.mem_insert_self a s))).add_of_le_one
        (ih ((Finset.subset_insert a s).trans hI)) fun x => ?_
      have hfold : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} +
          ∑ k ∈ s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
          ∑ k ∈ insert a s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
        (Finset.sum_insert (f := fun k => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) ha).symm
      rw [hfold, ← Finset.mul_sum]
      calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ insert a s,
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
          ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ insert a s, (1 : ℝ≥0∞) := by
            gcongr with k _
            exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
        _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((insert a s).card : ℝ≥0∞) := by simp
        _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞) := by
            gcongr
            exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
        _ = 1 := ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
  exact hle_sum (Finset.range (2 ^ n)) Subset.rfl

/-- Tonelli's theorem for `[0, 1]`-valued measurable functions on `α × β`. -/
lemma probExpect_prodProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    probExpect (prodProb μ ν) F = probExpect μ (fun x => probExpect ν (fun y => F (x, y))) := by
  have h_dyadic : ∀ n, dyadicL n (prodProb μ ν) F =
      probExpect μ (fun x => dyadicL n ν (fun y => F (x, y))) := by
    intro n
    unfold dyadicL
    have h_inner : ∀ x, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ n), ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
        ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
      fun x => Finset.mul_sum _ _ _
    simp_rw [h_inner]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro k _
      have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
      set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
      have hc1 : c ≤ 1 := by rw [ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow
      have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
      have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
      refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by simpa using hc1), fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_setOf_eq, ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt), mul_comm]
        rw [this]; exact hslice.2.1 _
      · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_setOf_eq]
          constructor <;> intro h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
        rw [this]; exact hslice.2.2 _
    have hle : ∀ x, ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} ≤ 1 := by
      intro x
      rw [← Finset.mul_sum]
      calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
          ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range (2 ^ n), (1 : ℝ≥0∞) := by
            gcongr with k _
            exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            exact ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
    rw [probExpect_finset_sum_of_le_one μ (Finset.range (2 ^ n)) _ hterm hle, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ with hc_def
    set g : α → ℝ≥0∞ := fun x => ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
    have hg : IsUnitMeasurable g := isUnitMeasurable_slice ν (hF.2.1 _)
    change c * probExpect μ g = probExpect μ (fun x => c * g x)
    have hscale : ∀ m, dyadicL (m + n) μ (fun x => c * g x) = c * dyadicL m μ g := by
      intro m
      unfold dyadicL
      have hpow : 2 ^ (m + n) = 2 ^ m * 2 ^ n := pow_add 2 m n
      have hsplit : ∑ j ∈ Finset.range (2 ^ (m + n)),
          μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) ≤ c * g x} =
          ∑ j ∈ Finset.range (2 ^ m),
          μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ m : ℕ) : ℝ≥0∞) ≤ g x} := by
        have hsub : Finset.range (2 ^ m) ⊆ Finset.range (2 ^ (m + n)) :=
          Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m n))
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; ext x; simp only [Set.mem_setOf_eq, hc_def]
          have hcnz : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
          have hcnt : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
          have hrewrite : ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) =
              ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * (((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ m : ℕ) : ℝ≥0∞)) := by
            rw [hpow, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m)) (Or.inl (ennreal_two_pow_ne_top m)),
              mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
          rw [hrewrite]
          exact ENNReal.mul_le_mul_iff_right hcnz hcnt
        · intro j _ hjnot
          rw [Finset.mem_range] at hjnot
          have hge : 2 ^ m ≤ j := not_lt.mp hjnot
          have hempty : {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) ≤ c * g x} = ∅ := by
            ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
            calc c * g x ≤ c * 1 := mul_le_mul_right (hg.1 x) c
              _ = ((2 ^ m : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) := by
                  rw [mul_one, hc_def, hpow, Nat.cast_mul, ENNReal.div_eq_inv_mul,
                    ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m)) (Or.inl (ennreal_two_pow_ne_top m)),
                    mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc,
                    ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero m) (ennreal_two_pow_ne_top m), mul_one]
              _ < ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (m + n) : ℕ) : ℝ≥0∞) :=
                  ennreal_div_lt_div_of_lt (Nat.lt_succ_of_le hge) (m + n)
          rw [hempty, μ.empty]
      rw [hsplit, hpow, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (ennreal_two_pow_ne_zero m)) (Or.inl (ennreal_two_pow_ne_top m)),
        mul_comm (((2 ^ m : ℕ) : ℝ≥0∞)⁻¹), mul_assoc]
    have hcg : IsUnitMeasurable (fun x => c * g x) := hterm k hk
    unfold probExpect
    rw [ENNReal.mul_iSup]
    apply le_antisymm
    · exact iSup_le fun m => by rw [← hscale m]; exact le_iSup (fun j => dyadicL j μ (fun x => c * g x)) (m + n)
    · refine iSup_le fun m => ?_
      calc dyadicL m μ (fun x => c * g x)
          ≤ dyadicL (m + n) μ (fun x => c * g x) := dyadicL_mono μ hcg (Nat.le_add_right m n)
        _ = c * dyadicL m μ g := hscale m
        _ ≤ ⨆ j, c * dyadicL j μ g := le_iSup (fun j => c * dyadicL j μ g) m
  have hdyadic_m : ∀ n, IsUnitMeasurable (fun x => dyadicL n ν (fun y => F (x, y))) := by
    intro n
    have hinner : (fun x => dyadicL n ν (fun y => F (x, y))) =
        fun x => ∑ k ∈ Finset.range (2 ^ n), ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} := by
      ext x; exact Finset.mul_sum _ _ _
    rw [hinner]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        IsUnitMeasurable (fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro k _
      have hslice := isUnitMeasurable_slice ν (hF.2.1 (((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞)))
      set c : ℝ≥0∞ := ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹
      have hc1 : c ≤ 1 := by rw [ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow
      have hcnz : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n)
      have hcnt : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)
      refine ⟨fun x => (mul_le_mul_right (hslice.1 x) c).trans (by simpa using hc1), fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c ≤ ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_setOf_eq, ENNReal.div_le_iff_le_mul (Or.inl hcnz) (Or.inl hcnt), mul_comm]
        rw [this]; exact hslice.2.1 _
      · have : {x | a < c * ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} =
            {x | a / c < ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}} := by
          ext x; simp only [Set.mem_setOf_eq]
          constructor <;> intro h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm]; exact h
          · rw [ENNReal.div_lt_iff (Or.inl hcnz) (Or.inl hcnt), mul_comm] at h; exact h
        rw [this]; exact hslice.2.2 _
    have hle_sum : ∀ (I : Finset ℕ), I ⊆ Finset.range (2 ^ n) →
        IsUnitMeasurable (fun x => ∑ k ∈ I, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) := by
      intro I hI
      classical
      induction I using Finset.induction_on with
      | empty => simpa using IsUnitMeasurable.of_const 0 (zero_le 1)
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine (hterm a (hI (Finset.mem_insert_self a s))).add_of_le_one
          (ih ((Finset.subset_insert a s).trans hI)) fun x => ?_
        have hfold : ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((a + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} +
            ∑ k ∈ s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} =
            ∑ k ∈ insert a s, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)} :=
          (Finset.sum_insert (f := fun k => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
            ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}) ha).symm
        rw [hfold, ← Finset.mul_sum]
        calc ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ insert a s,
              ν {y | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ F (x, y)}
            ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ insert a s, (1 : ℝ≥0∞) := by
              gcongr with k _
              exact ν.le_one ((hF.2.1 _).preimage measurable_prodMk_left)
          _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((insert a s).card : ℝ≥0∞) := by simp
          _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ n : ℕ) : ℝ≥0∞) := by
              gcongr; exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
          _ = 1 := ENNReal.inv_mul_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n)
    exact hle_sum (Finset.range (2 ^ n)) Subset.rfl
  calc probExpect (prodProb μ ν) F
      = ⨆ n, dyadicL n (prodProb μ ν) F := rfl
    _ = ⨆ n, probExpect μ (fun x => dyadicL n ν (fun y => F (x, y))) := by
        simp_rw [h_dyadic]
    _ = probExpect μ (fun x => ⨆ n, dyadicL n ν (fun y => F (x, y))) :=
        (probExpect_iSup_of_monotone μ hdyadic_m fun n x =>
          dyadicL_mono_step n ν (hF.comp measurable_prodMk_left)).symm
    _ = probExpect μ (fun x => probExpect ν (fun y => F (x, y))) := rfl

lemma probExpect_prodProb_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β) {F : α × β → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    probExpect (prodProb μ ν) F = probExpect ν (fun y => probExpect μ (fun x => F (x, y))) := by
  have hswap : probExpect (prodProb μ ν) F = probExpect ((prodProb ν μ).map Prod.swap measurable_swap) F := by
    unfold probExpect dyadicL
    refine iSup_congr fun n => ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact prodProb_symm μ ν (hF.2.1 _)
  rw [hswap, probExpect_map, probExpect_prodProb ν μ (hF.comp measurable_swap)]
  rfl

/-- Finite product probability measure on `∀ i : Fin n, X i`. -/
noncomputable def finPiProb : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)],
    (∀ i, ProbMeas (X i)) → ProbMeas (∀ i, X i)
  | 0, _, _, _ => ProbMeas.dirac (fun i => Fin.elim0 i)
  | n + 1, _X, _, μ =>
      (prodProb (μ 0) (finPiProb (fun i : Fin n => μ i.succ))).map
        (fun p => Fin.cons p.1 p.2)
        (measurable_pi_iff.mpr fun i => Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i)

lemma finPiProb_univ_pi : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbMeas (X i)) (S : ∀ i, Set (X i)) (_hS : ∀ i, MeasurableSet (S i)),
    finPiProb μ (Set.univ.pi S) = ∏ i : Fin n, μ i (S i)
  | 0, _, _, _, _, _ => by
      simp [finPiProb, ProbMeas.dirac]
  | n + 1, X, _, μ, S, hS => by
      change prodProb (μ 0) (finPiProb (fun i : Fin n => μ i.succ))
        ((fun p : X 0 × (∀ i : Fin n, X i.succ) => Fin.cons p.1 p.2) ⁻¹' Set.univ.pi S) = _
      have hpre : (fun p : X 0 × (∀ i : Fin n, X i.succ) => Fin.cons p.1 p.2) ⁻¹' Set.univ.pi S =
          S 0 ×ˢ Set.univ.pi (fun i : Fin n => S i.succ) := by
        ext ⟨x0, xs⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h; exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
        · rintro ⟨h0, hs⟩ i; exact Fin.cases (by simpa using h0) (fun j => by simpa using hs j) i
      rw [hpre, prodProb_prod (μ 0) _ (hS 0) (MeasurableSet.univ_pi fun i => hS i.succ),
        finPiProb_univ_pi (fun i : Fin n => μ i.succ) (fun i => S i.succ) (fun i => hS i.succ),
        Fin.prod_univ_succ]

lemma isPiSystem_univ_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] :
    IsPiSystem (Set.range fun S : (i : ι) → {s : Set (X i) // MeasurableSet s} =>
      Set.univ.pi fun i => (S i).1) := by
  rintro _ ⟨S1, rfl⟩ _ ⟨S2, rfl⟩ _
  refine ⟨fun i => ⟨(S1 i).1 ∩ (S2 i).1, (S1 i).2.inter (S2 i).2⟩, ?_⟩
  ext x; simp [forall_and]

lemma generateFrom_univ_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom
        (Set.range fun S : (i : ι) → {s : Set (X i) // MeasurableSet s} =>
          Set.univ.pi fun i => (S i).1) := by
  apply le_antisymm
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s hs => ?_
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨fun j => if h : j = i then ⟨h ▸ s, h ▸ hs⟩ else ⟨Set.univ, MeasurableSet.univ⟩, ?_⟩
    ext x
    simp only [Set.mem_univ_pi, Set.mem_preimage]
    constructor
    · intro h; simpa using h i
    · intro hx j
      by_cases h : j = i
      · subst h; simpa using hx
      · simp [h]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, rfl⟩
    exact MeasurableSet.univ_pi fun i => (S i).2

/-- Splitting `finPiProb` on `Fin (n + 1)` at an arbitrary coordinate `j : Fin (n + 1)` via
`MeasurableEquiv.piFinSuccAbove`. -/
lemma finPiProb_piFinSuccAbove {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbMeas (X i)) (j : Fin (n + 1)) {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    finPiProb μ E =
      (prodProb (μ j) (finPiProb (fun k : Fin n => μ (j.succAbove k)))).map
        (MeasurableEquiv.piFinSuccAbove X j).symm
        (MeasurableEquiv.piFinSuccAbove X j).symm.measurable E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  rw [finPiProb_univ_pi μ (fun i => (S i).1) (fun i => (S i).2)]
  change ∏ i : Fin (n + 1), μ i (S i).1 =
    prodProb (μ j) (finPiProb fun k => μ (j.succAbove k))
      ((MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' Set.univ.pi fun i => (S i).1)
  have hpre : (MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' (Set.univ.pi fun i => (S i).1) =
      (S j).1 ×ˢ Set.univ.pi (fun k : Fin n => (S (j.succAbove k)).1) := by
    ext ⟨xj, xs⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun k => by simpa using h (j.succAbove k)⟩
    · rintro ⟨hj, hs⟩ i
      by_cases hij : i = j
      · subst hij; simpa using hj
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        simpa using hs k
  rw [hpre, prodProb_prod (μ j) _ (S j).2 (MeasurableSet.univ_pi fun k => (S (j.succAbove k)).2),
    finPiProb_univ_pi (fun k => μ (j.succAbove k)) (fun k => (S (j.succAbove k)).1)
      (fun k => (S (j.succAbove k)).2),
    Fin.prod_univ_succAbove _ j]

/-! ### Section 2: Carathéodory Extension and Compact Cantor Product Probability Measures -/

section CantorProduct

/-- Self-contained Carathéodory measurability predicate for an `OuterMeasure`. -/
private def IsCarath {α : Type*} (m : MeasureTheory.OuterMeasure α) (s : Set α) : Prop :=
  ∀ t : Set α, m (t ∩ s) + m (t \ s) ≤ m t

private lemma isCarath_iff_eq {α : Type*} {m : MeasureTheory.OuterMeasure α} {s : Set α} :
    IsCarath m s ↔ ∀ t : Set α, m (t ∩ s) + m (t \ s) = m t := by
  constructor
  · intro h t
    exact le_antisymm (h t) (MeasureTheory.measure_le_inter_add_diff m t s)
  · intro h t; exact (h t).le

private lemma isCarath_empty {α : Type*} (m : MeasureTheory.OuterMeasure α) : IsCarath m ∅ := by
  intro t; simp

private lemma isCarath_compl {α : Type*} {m : MeasureTheory.OuterMeasure α} {s : Set α}
    (hs : IsCarath m s) : IsCarath m sᶜ := by
  intro t
  have h1 : t ∩ sᶜ = t \ s := rfl
  have h2 : t \ sᶜ = t ∩ s := by ext x; simp
  rw [h1, h2, add_comm]
  exact hs t

private lemma isCarath_union {α : Type*} {m : MeasureTheory.OuterMeasure α} {s₁ s₂ : Set α}
    (h1 : IsCarath m s₁) (h2 : IsCarath m s₂) : IsCarath m (s₁ ∪ s₂) := by
  intro t
  have hsplit : m (t ∩ (s₁ ∪ s₂)) ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) := by
    have hsub : t ∩ (s₁ ∪ s₂) ⊆ (t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) := by
      intro x ⟨hx, hx12⟩
      by_cases h : x ∈ s₁
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨⟨hx, h⟩, hx12.resolve_left h⟩
    exact (m.mono hsub).trans (MeasureTheory.measure_union_le _ _)
  have hdiff : t \ (s₁ ∪ s₂) = (t \ s₁) \ s₂ := by ext x; simp [not_or, and_assoc]
  calc m (t ∩ (s₁ ∪ s₂)) + m (t \ (s₁ ∪ s₂))
      ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂) := by
        rw [hdiff]; exact add_le_add_left hsplit _
    _ = m (t ∩ s₁) + (m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂)) := add_assoc _ _ _
    _ ≤ m (t ∩ s₁) + m (t \ s₁) := add_le_add_right (h2 (t \ s₁)) _
    _ ≤ m t := h1 t

private lemma isCarath_biUnion_finset {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (N : ℕ) :
    IsCarath m (⋃ k ∈ Finset.range N, f k) := by
  induction N with
  | zero => simpa using isCarath_empty m
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    rw [heq]; exact isCarath_union ih (hf N)

private lemma isCarath_disjoint_sum {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f))
    (t : Set α) (N : ℕ) :
    m (t ∩ ⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, m (t ∩ f k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    have h1 := (isCarath_iff_eq.mp (hf N)) (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N))
    have ha : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) ∩ f N = t ∩ f N := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨⟨ht, _⟩, hfn⟩ => ⟨ht, hfn⟩, fun ⟨ht, hfn⟩ => ⟨⟨ht, Or.inr hfn⟩, hfn⟩⟩
    have hb : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) \ f N = t ∩ ⋃ k ∈ Finset.range N, f k := by
      ext x; simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ht, ⟨k, hk, hxk⟩ | hxn⟩, hnot⟩
        · exact ⟨ht, k, hk, hxk⟩
        · exact (hnot hxn).elim
      · rintro ⟨ht, k, hk, hxk⟩
        refine ⟨⟨ht, Or.inl ⟨k, hk, hxk⟩⟩, fun hxn => ?_⟩
        exact Set.disjoint_left.mp (hd (Nat.ne_of_lt hk)) hxk hxn
    rw [heq, ← h1, ha, hb, ih, Finset.sum_range_succ, add_comm]

private lemma isCarath_iUnion_disjoint {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f)) :
    IsCarath m (⋃ n, f n) ∧ ∀ t : Set α, m (t ∩ ⋃ n, f n) = ∑' n, m (t ∩ f n) := by
  have hsum_le : ∀ t : Set α, (∑' n, m (t ∩ f n)) + m (t \ ⋃ n, f n) ≤ m t := by
    intro t
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
    refine iSup_le fun N => ?_
    rw [← isCarath_disjoint_sum f hf hd t N]
    have hsub : t \ (⋃ n, f n) ⊆ t \ (⋃ k ∈ Finset.range N, f k) := by
      intro x ⟨ht, hnot⟩
      refine ⟨ht, fun hx => hnot ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
      exact ⟨hx.choose, hx.choose_spec.2⟩
    exact (add_le_add_right (m.mono hsub) _).trans (isCarath_biUnion_finset f hf N t)
  have hle_sum : ∀ t : Set α, m (t ∩ ⋃ n, f n) ≤ ∑' n, m (t ∩ f n) := by
    intro t
    rw [Set.inter_iUnion]
    exact MeasureTheory.measure_iUnion_le (fun n => t ∩ f n)
  refine ⟨fun t => (add_le_add_left (hle_sum t) _).trans (hsum_le t), fun t => ?_⟩
  apply le_antisymm (hle_sum t)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← isCarath_disjoint_sum f hf hd t N]
  refine m.mono fun x ⟨ht, hx⟩ => ⟨ht, ?_⟩
  simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
  exact ⟨hx.choose, hx.choose_spec.2⟩

private lemma isCarath_iUnion {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) : IsCarath m (⋃ n, f n) := by
  let g : ℕ → Set α := fun n => f n \ ⋃ k ∈ Finset.range n, f k
  have hgm : ∀ n, IsCarath m (g n) := fun n => by
    have hdiff : g n = ((f n)ᶜ ∪ ⋃ k ∈ Finset.range n, f k)ᶜ := by
      ext x; simp [g]
    rw [hdiff]
    exact isCarath_compl (isCarath_union (isCarath_compl (hf n)) (isCarath_biUnion_finset f hf n))
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (g i) (g j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
  have hunion : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
    · intro hx
      refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hunion]
  exact (isCarath_iUnion_disjoint g hgm hgd).1

/-- Build a `ProbMeas` from an `OuterMeasure` whose Carathéodory sets contain all measurable sets. -/
private def probMeasOfOuter {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.OuterMeasure α) (huniv : m Set.univ = 1)
    (hcar : ∀ s, MeasurableSet s → IsCarath m s) : ProbMeas α where
  toFun s := m s
  empty := m.empty
  univ := huniv
  m_iUnion f hf hd := by
    have h := (isCarath_iUnion_disjoint f (fun n => hcar (f n) (hf n)) hd).2 Set.univ
    simpa [Set.univ_inter] using h

/-- Cylinder representation `(F, S)` on `∀ i : ι, X i`. -/
private abbrev Cyl {ι : Type*} (X : ι → Type*) :=
  Σ F : Finset ι, Set (∀ i : F, X i.1)

private def cylSet {ι : Type*} {X : ι → Type*} (C : Cyl X) : Set (∀ i, X i) :=
  {x | (fun i : C.1 => x i.1) ∈ C.2}

private noncomputable def cylProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) : ℝ≥0∞ :=
  ∑ y : (∀ i : C.1, X i.1), if y ∈ C.2 then ∏ i : C.1, w i.1 {y i} else 0

private lemma cylProb_sum_univ {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) :
    ∑ y : (∀ i : F, X i.1), ∏ i : F, w i.1 {y i} = 1 := by
  rw [← Fintype.prod_sum (fun (i : F) (v : X i.1) => w i.1 {v})]
  refine Finset.prod_eq_one fun i _ => ?_
  have hpart : (⋃ v ∈ (Finset.univ : Finset (X i.1)), ({v} : Set (X i.1))) = Set.univ := by
    ext v; simp
  have hsum := (w i.1).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X i.1)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
  rw [hpart, (w i.1).univ] at hsum
  exact hsum.symm

private lemma cylProb_refine {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂)
    (S : Set (∀ i : F₁, X i.1)) :
    cylProb w ⟨F₂, {y | (fun i : F₁ => y ⟨i.1, hsub i.2⟩) ∈ S}⟩ = cylProb w ⟨F₁, S⟩ := by
  unfold cylProb
  let e : (∀ i : F₂, X i.1) ≃ (∀ i : F₁, X i.1) × (∀ i : {j : F₂ // j.1 ∉ F₁}, X i.1.1) :=
    { toFun := fun y => (fun i => y ⟨i.1, hsub i.2⟩, fun j => y j.1)
      invFun := fun p i => if hi : i.1 ∈ F₁ then p.1 ⟨i.1, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun y => by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · dsimp; exact dif_pos i.2
        · dsimp; exact dif_neg i.2 }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  have hcond : ∀ y2 : (∀ i : {j : F₂ // j.1 ∉ F₁}, X i.1.1),
      ((fun i : F₁ => e.symm (y1, y2) ⟨i.1, hsub i.2⟩) ∈ S) ↔ y1 ∈ S := by
    intro y2
    have heq : (fun i : F₁ => e.symm (y1, y2) ⟨i.1, hsub i.2⟩) = y1 := by
      ext i
      change (if hi : i.1 ∈ F₁ then y1 ⟨i.1, hi⟩ else y2 ⟨⟨i.1, hsub i.2⟩, hi⟩) = y1 i
      exact dif_pos i.2
    rw [heq]
  simp only [Set.mem_setOf_eq]
  by_cases hy1 : y1 ∈ S
  · simp_rw [if_pos ((hcond _).mpr hy1), if_pos hy1]
    have hprod : ∀ y2 : (∀ i : {j : F₂ // j.1 ∉ F₁}, X i.1.1),
        ∏ i : F₂, w i.1 {e.symm (y1, y2) i} =
        (∏ i : F₁, w i.1 {y1 i}) * ∏ j : {j : F₂ // j.1 ∉ F₁}, w j.1.1 {y2 j} := by
      intro y2
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (p := fun i : F₂ => i.1 ∈ F₁)
        (f := fun i : F₂ => w i.1 {e.symm (y1, y2) i})
      rw [← hsplit]
      congr 1
      · refine Fintype.prod_equiv
          { toFun := fun i : {i : F₂ // i.1 ∈ F₁} => ⟨i.1.1, i.2⟩
            invFun := fun i : F₁ => ⟨⟨i.1, hsub i.2⟩, i.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun i => ?_
        have hval : e.symm (y1, y2) i.1 = y1 ⟨i.1.1, i.2⟩ := by
          change (if hi : i.1.1 ∈ F₁ then y1 ⟨i.1.1, hi⟩ else y2 ⟨i.1, hi⟩) = y1 ⟨i.1.1, i.2⟩
          exact dif_pos i.2
        rw [hval]; rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hval : e.symm (y1, y2) j.1 = y2 j := by
          change (if hi : j.1.1 ∈ F₁ then y1 ⟨j.1.1, hi⟩ else y2 ⟨j.1, hi⟩) = y2 j
          exact dif_neg j.2
        rw [hval]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : ∑ y2 : (∀ j : {j : F₂ // j.1 ∉ F₁}, X j.1.1),
        ∏ j : {j : F₂ // j.1 ∉ F₁}, w j.1.1 {y2 j} = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : F₂ // j.1 ∉ F₁}) (v : X j.1.1) => w j.1.1 {v})]
      refine Finset.prod_eq_one fun j _ => ?_
      have hpart : (⋃ v ∈ (Finset.univ : Finset (X j.1.1)), ({v} : Set (X j.1.1))) = Set.univ := by
        ext v; simp
      have hsum := (w j.1.1).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X j.1.1)))
        (fun _ _ => MeasurableSet.of_discrete)
        (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
      rw [hpart, (w j.1.1).univ] at hsum
      exact hsum.symm
    rw [hsum1, mul_one]
  · simp_rw [if_neg (fun h => hy1 ((hcond _).mp h)), if_neg hy1, Finset.sum_const_zero]

private lemma cylProb_mono_of_subset {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {C : Cyl X} {J : Finset ℕ} (D : ℕ → Cyl X)
    (hcov : cylSet C ⊆ ⋃ j ∈ J, cylSet (D j)) :
    cylProb w C ≤ ∑ j ∈ J, cylProb w (D j) := by
  let F : Finset ι := C.1 ∪ J.biUnion (fun j => (D j).1)
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : ∀ j ∈ J, (D j).1 ⊆ F := fun j hj =>
    (Finset.subset_biUnion_of_mem (fun j => (D j).1) hj).trans Finset.subset_union_right
  rw [← cylProb_refine w hCF C.2, ← Finset.sum_attach J (fun j => cylProb w (D j))]
  have hDref : ∑ j ∈ J.attach, cylProb w (D j.1) =
      ∑ j ∈ J.attach, cylProb w ⟨F, {y | (fun i : (D j.1).1 => y ⟨i.1, hDF j.1 j.2 i.2⟩) ∈ (D j.1).2}⟩ :=
    Finset.sum_congr rfl fun j _ => (cylProb_refine w (hDF j.1 j.2) (D j.1).2).symm
  rw [hDref]
  unfold cylProb
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Set.mem_setOf_eq]
  by_cases hy : (fun i : C.1 => y ⟨i.1, hCF i.2⟩) ∈ C.2
  · rw [if_pos hy]
    let x : ∀ i, X i := fun i => if hi : i ∈ F then y ⟨i, hi⟩ else Classical.arbitrary (X i)
    have hxC : x ∈ cylSet C := by
      show (fun i : C.1 => x i.1) ∈ C.2
      convert hy using 1
      ext i; simp [x, hCF i.2]
    have hxU := hcov hxC
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨j, hj, hxDj⟩ := hxU
    have hyj : (fun i : (D j).1 => y ⟨i.1, hDF j hj i.2⟩) ∈ (D j).2 := by
      change (fun i : (D j).1 => x i.1) ∈ (D j).2 at hxDj
      convert hxDj using 1
      ext i; simp [x, hDF j hj i.2]
    calc ∏ i : F, w i.1 {y i}
        = (if (fun i : (D j).1 => y ⟨i.1, hDF j hj i.2⟩) ∈ (D j).2 then ∏ i : F, w i.1 {y i} else 0) :=
          (if_pos hyj).symm
      _ ≤ ∑ j' ∈ J.attach, if (fun i : (D j'.1).1 => y ⟨i.1, hDF j'.1 j'.2 i.2⟩) ∈ (D j'.1).2
            then ∏ i : F, w i.1 {y i} else 0 :=
          Finset.single_le_sum (f := fun j' : {j // j ∈ J} =>
            if (fun i : (D j'.1).1 => y ⟨i.1, hDF j'.1 j'.2 i.2⟩) ∈ (D j'.1).2
            then ∏ i : F, w i.1 {y i} else 0) (fun _ _ => zero_le _) (Finset.mem_attach J ⟨j, hj⟩)
  · rw [if_neg hy]; exact zero_le _

private lemma cylProb_inter_add_diff {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C D : Cyl X) :
    ∃ (C₁ C₂ : Cyl X),
      cylSet C₁ = cylSet C ∩ cylSet D ∧
      cylSet C₂ = cylSet C \ cylSet D ∧
      cylProb w C₁ + cylProb w C₂ = cylProb w C := by
  let F : Finset ι := C.1 ∪ D.1
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : D.1 ⊆ F := Finset.subset_union_right
  let SC : Set (∀ i : F, X i.1) := {y | (fun i : C.1 => y ⟨i.1, hCF i.2⟩) ∈ C.2}
  let SD : Set (∀ i : F, X i.1) := {y | (fun i : D.1 => y ⟨i.1, hDF i.2⟩) ∈ D.2}
  refine ⟨⟨F, SC ∩ SD⟩, ⟨F, SC \ SD⟩, ?_, ?_, ?_⟩
  · ext x; simp only [cylSet, SC, SD, Set.mem_setOf_eq, Set.mem_inter_iff]
  · ext x; simp only [cylSet, SC, SD, Set.mem_setOf_eq, Set.mem_diff]
  · rw [← cylProb_refine w hCF C.2]
    unfold cylProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hC : y ∈ SC <;> by_cases hD : y ∈ SD <;> simp [hC, hD, SC]

/-- Outer measure generated by finite-dimensional cylinder probabilities on `∀ i : ι, X i`. -/
private noncomputable def cantorOuter {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : MeasureTheory.OuterMeasure (∀ i, X i) where
  measureOf A := ⨅ (C : ℕ → Cyl X) (_ : A ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)
  empty := by
    apply le_antisymm
    · refine (iInf₂_le (f := fun (C : ℕ → Cyl X) (_ : (∅ : Set (∀ i, X i)) ⊆ ⋃ j, cylSet (C j)) =>
        ∑' j, cylProb w (C j)) (fun _ => ⟨∅, ∅⟩) (Set.empty_subset _)).trans ?_
      simp [cylProb]
    · exact zero_le _
  mono {A B} hAB := le_iInf₂ fun C hBC => iInf₂_le C (hAB.trans hBC)
  iUnion_nat A _ := by
    by_cases htop : ∑' n, (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hne : ∀ n, (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) ≠ ⊤ :=
        fun n => ne_top_of_le_ne_top htop (ENNReal.le_tsum n)
      have hex : ∀ n, ∃ C : ℕ → Cyl X, (A n ⊆ ⋃ j, cylSet (C j)) ∧
          ∑' j, cylProb w (C j) ≤
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        have hlt : (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) <
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          refine ENNReal.lt_add_right (hne n) ?_
          exact (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
            (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top (n + 1)))).ne'
        obtain ⟨C, hC⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hcov, hlt'⟩ := iInf_lt_iff.mp hC
        exact ⟨C, hcov, hlt'.le⟩
      choose C hCcov hCsum using hex
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      let D : ℕ → Cyl X := fun k => C (e k).1 (e k).2
      have hDcov : (⋃ n, A n) ⊆ ⋃ k, cylSet (D k) := by
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨n, hxn⟩ := hx
        have hx2 := hCcov n hxn
        simp only [Set.mem_iUnion] at hx2
        obtain ⟨j, hxj⟩ := hx2
        refine ⟨e.symm (n, j), ?_⟩
        simpa [D] using hxj
      refine (iInf₂_le D hDcov).trans ?_
      have htsum_eq : ∑' k, cylProb w (D k) = ∑' n, ∑' j, cylProb w (C n j) := by
        rw [Equiv.tsum_eq e (fun p : ℕ × ℕ => cylProb w (C p.1 p.2)), ENNReal.tsum_prod']
      rw [htsum_eq]
      calc ∑' n, ∑' j, cylProb w (C n j)
          ≤ ∑' n, ((⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹) := ENNReal.tsum_le_tsum hCsum
        _ = (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        _ ≤ (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) + ε := by
              gcongr
              have hgeom : ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
                have hterm : ∀ n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
                  intro n
                  rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                    ENNReal.inv_pow]
                simp_rw [hterm]
                rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
                have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
                  have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
                    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
                  exact (ENNReal.eq_sub_of_add_eq (by simp) h1).symm
                rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
              rw [hgeom, mul_one]

private lemma cantorOuter_cylSet {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) :
    cantorOuter w (cylSet C) = cylProb w C := by
  apply le_antisymm
  · let D : ℕ → Cyl X := fun j => if j = 0 then C else ⟨∅, ∅⟩
    have hcov : cylSet C ⊆ ⋃ j, cylSet (D j) := fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa [D] using hx⟩
    refine (iInf₂_le D hcov).trans ?_
    rw [tsum_eq_single 0]
    · simp [D]
    · intro j hj
      have hDj : D j = ⟨∅, ∅⟩ := if_neg hj
      rw [hDj]; simp [cylProb]
  · refine le_iInf₂ fun D hcov => ?_
    letI : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
    haveI : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
    have hclopen : ∀ E : Cyl X, IsOpen (cylSet E) ∧ IsClosed (cylSet E) := by
      intro E
      have hcont : Continuous (fun x : (∀ i, X i) => fun i : E.1 => x i.1) :=
        continuous_pi fun i => continuous_apply i.1
      exact ⟨isOpen_discrete E.2 |>.preimage hcont, isClosed_discrete E.2 |>.preimage hcont⟩
    have hcomp : IsCompact (cylSet C) := (hclopen C).2.isCompact
    obtain ⟨J, hJcov⟩ := hcomp.elim_finite_subcover (fun j => cylSet (D j))
      (fun j => (hclopen (D j)).1) hcov
    exact (cylProb_mono_of_subset w D hJcov).trans (ENNReal.sum_le_tsum J)

private lemma cantorOuter_isCarath_cyl {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (D : Cyl X) :
    IsCarath (cantorOuter w) (cylSet D) := by
  intro A
  refine le_iInf₂ fun C hAcov => ?_
  choose C1 C2 hC1 hC2 hCsum using fun j => cylProb_inter_add_diff w (C j) D
  have hcov1 : A ∩ cylSet D ⊆ ⋃ j, cylSet (C1 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC1 j]; exact ⟨hxj, hxD⟩⟩
  have hcov2 : A \ cylSet D ⊆ ⋃ j, cylSet (C2 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC2 j]; exact ⟨hxj, hxD⟩⟩
  calc cantorOuter w (A ∩ cylSet D) + cantorOuter w (A \ cylSet D)
      ≤ (∑' j, cylProb w (C1 j)) + (∑' j, cylProb w (C2 j)) :=
        add_le_add (iInf₂_le C1 hcov1) (iInf₂_le C2 hcov2)
    _ = ∑' j, (cylProb w (C1 j) + cylProb w (C2 j)) := ENNReal.tsum_add.symm
    _ = ∑' j, cylProb w (C j) := tsum_congr hCsum

/-- The σ-algebra on `∀ i, X i` is generated by finite-box cylinders `Set.pi F t`. -/
lemma isPiSystem_finset_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] :
    IsPiSystem (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  rintro _ ⟨⟨F1, t1⟩, rfl⟩ _ ⟨⟨F2, t2⟩, rfl⟩ _
  refine ⟨⟨F1 ∪ F2, fun i => (if i ∈ F1 then t1 i else Set.univ) ∩ (if i ∈ F2 then t2 i else Set.univ)⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
  constructor
  · intro h
    refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
    · have := (h i (Or.inl hi1)).1; simpa [hi1] using this
    · have := (h i (Or.inr hi2)).2; simpa [hi2] using this
  · rintro ⟨h1, h2⟩ i (hi1 | hi2)
    · refine ⟨by simp [hi1, h1 i hi1], ?_⟩
      by_cases h : i ∈ F2 <;> simp [h, h2]
    · refine ⟨?_, by simp [hi2, h2 i hi2]⟩
      by_cases h : i ∈ F1 <;> simp [h, h1]

lemma generateFrom_finset_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  apply le_antisymm
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s _ => ?_
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨⟨{i}, fun j => if h : j = i then h ▸ s else Set.univ⟩, ?_⟩
    ext x; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨F, t⟩, rfl⟩
    exact MeasurableSet.pi F.countable_toSet fun i _ => MeasurableSet.of_discrete

/-- Compact Cantor infinite-product probability measure on `∀ i : ι, X i` for any index type `ι`
and finite discrete coordinate spaces `X i`. -/
noncomputable def cantorProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : ProbMeas (∀ i, X i) :=
  probMeasOfOuter (cantorOuter w)
    (by
      have huniv : (Set.univ : Set (∀ i, X i)) = cylSet ⟨∅, Set.univ⟩ := by ext x; simp [cylSet]
      rw [huniv, cantorOuter_cylSet w ⟨∅, Set.univ⟩]
      simp [cylProb])
    (by
      have hcar_alg : MeasurableSpace.pi ≤
          { MeasurableSet' := IsCarath (cantorOuter w)
            measurableSet_empty := isCarath_empty (cantorOuter w)
            measurableSet_compl := fun _ hs => isCarath_compl hs
            measurableSet_iUnion := fun f hf => isCarath_iUnion f hf } := by
        rw [generateFrom_finset_pi]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨⟨F, t⟩, rfl⟩
        have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.1⟩ := by
          ext x; simp [cylSet]
        change IsCarath (cantorOuter w) ((F : Set ι).pi t)
        rw [hcyl]
        exact cantorOuter_isCarath_cyl w _
      exact fun s hs => hcar_alg s hs)

lemma cantorProb_pi {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) (t : ∀ i, Set (X i)) :
    cantorProb w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i) := by
  have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.1⟩ := by
    ext x; simp [cylSet]
  change cantorOuter w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i)
  rw [hcyl, cantorOuter_cylSet w]
  unfold cylProb
  have hprod : ∑ y : (∀ i : F, X i.1),
      (if y ∈ Set.univ.pi (fun i : F => t i.1) then ∏ i : F, w i.1 {y i} else 0) =
      ∏ i : F, ∑ v : X i.1, (if v ∈ t i.1 then w i.1 {v} else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ i : F, y i ∈ t i.1
    · have hy' : y ∈ Set.univ.pi fun i : F => t i.1 := fun i _ => hy i
      rw [if_pos hy']
      exact Finset.prod_congr rfl fun i _ => (if_pos (hy i)).symm
    · have hy' : y ∉ Set.univ.pi fun i : F => t i.1 := fun h => hy fun i => h i (Set.mem_univ i)
      rw [if_neg hy']
      push_neg at hy
      obtain ⟨i0, hi0⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg hi0)).symm
  rw [hprod, ← Finset.prod_attach F (fun i => w i (t i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have heq : t i.1 = ⋃ v ∈ (Finset.univ : Finset (X i.1)).filter (· ∈ t i.1), ({v} : Set (X i.1)) := by
    ext v; simp
  conv_rhs => rw [heq]
  rw [(w i.1).biUnion_finset_disjoint _ (fun v => ({v} : Set (X i.1)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])]
  rw [Finset.sum_filter]

/-- Splitting `cantorProb` along any deterministic predicate `p : ι → Prop`. -/
lemma cantorProb_split_pred {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (p : ι → Prop) [DecidablePred p] {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    cantorProb w E =
      (prodProb (cantorProb (fun i : {i // p i} => w i.1))
        (cantorProb (fun i : {i // ¬ p i} => w i.1))).map
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm.measurable E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  let F1 : Finset {i // p i} := F.subtype p
  let F2 : Finset {i // ¬ p i} := F.subtype (fun i => ¬ p i)
  have hpre : (MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' ((F : Set ι).pi t) =
      ((F1 : Set {i // p i}).pi (fun i => t i.1)) ×ˢ
      ((F2 : Set {i // ¬ p i}).pi (fun i => t i.1)) := by
    ext ⟨x1, x2⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, F1, F2,
      Finset.mem_subtype, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.2] using h i.1 hi,
             fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.2] using h i.1 hi⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hp : p i
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h1 ⟨i, hp⟩ hi
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h2 ⟨i, hp⟩ hi
  change ∏ i ∈ F, w i (t i) = prodProb _ _ ((MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' _)
  rw [hpre, prodProb_prod _ _
    (MeasurableSet.pi F1.countable_toSet fun _ _ => MeasurableSet.of_discrete)
    (MeasurableSet.pi F2.countable_toSet fun _ _ => MeasurableSet.of_discrete),
    cantorProb_pi, cantorProb_pi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not F p (fun i => w i (t i))
  rw [← hsplit]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩, rfl⟩)
      (fun _ _ => rfl)

/-- Reindexing `cantorProb` along an equivalence `e : α ≃ ι`. -/
lemma cantorProb_reindexing {α ι : Type*} {X : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (w : ι → ProbMeas X) (e : α ≃ ι) {E : Set (ι → X)} (hE : MeasurableSet E) :
    cantorProb w E =
      (cantorProb (fun a : α => w (e a))).map (fun f i => f (e.symm i))
        (measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)) E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  change ∏ i ∈ F, w i (t i) = cantorProb (fun a => w (e a)) ((fun f i => f (e.symm i)) ⁻¹' (F : Set ι).pi t)
  have hpre : (fun f : α → X => fun i : ι => f (e.symm i)) ⁻¹' ((F : Set ι).pi t) =
      ((F.map e.symm.toEmbedding : Finset α) : Set α).pi (fun a => t (e a)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro h a ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (e.symm i) ⟨i, hi, rfl⟩
  rw [hpre, cantorProb_pi]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- On an infinite index set, if each coordinate singleton has probability `≤ 1/2`,
every point singleton in the product space has probability `0`. -/
lemma cantorProb_singleton_eq_zero {ι : Type*} [Infinite ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (x : ∀ i, X i) (hw : ∀ i, w i {x i} ≤ (2 : ℝ≥0∞)⁻¹) :
    ∀ _hms : MeasurableSet ({x} : Set (∀ i, X i)), cantorProb w {x} = 0 := by
  intro hms
  apply le_antisymm _ (zero_le _)
  refine le_of_forall_add_inv_two_pow fun n => ?_
  rw [zero_add]
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq ι n
  have hsub : ({x} : Set (∀ i, X i)) ⊆ (F : Set ι).pi (fun i => {x i}) := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; intro i _; rfl
  have hmeasF : MeasurableSet ((F : Set ι).pi (fun i => {x i})) :=
    MeasurableSet.pi F.countable_toSet fun _ _ => MeasurableSet.of_discrete
  calc cantorProb w {x}
      ≤ cantorProb w ((F : Set ι).pi (fun i => {x i})) := (cantorProb w).mono hms hmeasF hsub
    _ = ∏ i ∈ F, w i {x i} := cantorProb_pi w F (fun i => {x i})
    _ ≤ ∏ _i ∈ F, (2 : ℝ≥0∞)⁻¹ := Finset.prod_le_prod' fun i _ => hw i
    _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by rw [Finset.prod_const, hF]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end CantorProduct

/-! ### Section 3: Dyadic Real Expansions, Uniform `[0, 1]` and `[-1/2, 1/2]` Laws, Shift-TV Bound, and Unit-Cube Integral -/

/-- Infinite binary shift space `𝔽_2^ℕ`. -/
abbrev ShiftSpace : Type := ℕ → ZMod 2

/-- Fair coin-flip probability measure on `ShiftSpace = ℕ → ZMod 2`. -/
noncomputable def shiftMeasure : ProbMeas ShiftSpace :=
  cantorProb fun _ : ℕ => ProbMeas.uniformFintype (ZMod 2)

/-- Real number in `[0, 1]` with binary expansion `∑_{ℓ=0}^∞ b_ℓ 2^{-(ℓ+1)}`. -/
noncomputable def dyadicReal (bits : ℕ → ZMod 2) : ℝ :=
  ∑' ℓ : ℕ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)

private lemma zmod2_val_eq_zero_or_one (z : ZMod 2) : z.val = 0 ∨ z.val = 1 := by
  have hlt : z.val < 2 := z.val_lt
  omega

private lemma zmod2_val_le_one (z : ZMod 2) : (z.val : ℝ) ≤ 1 := by
  rcases zmod2_val_eq_zero_or_one z with h | h <;> simp [h]

private lemma zmod2_val_nonneg (z : ZMod 2) : (0 : ℝ) ≤ (z.val : ℝ) :=
  Nat.cast_nonneg _

private lemma summable_inv_two_pow_succ : Summable (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_inv_two_pow_succ : ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1) = 1 := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma tsum_inv_two_pow_tail (m : ℕ) :
    ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (m + j + 1) = ((2 : ℝ)⁻¹) ^ m := by
  have h : (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (m + j + 1)) =
      fun j => ((2 : ℝ)⁻¹) ^ m * ((2 : ℝ)⁻¹) ^ (j + 1) := by
    ext j; rw [add_assoc, pow_add]
  rw [h, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

lemma summable_dyadicTerm (bits : ℕ → ZMod 2) :
    Summable (fun ℓ : ℕ => ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_nonneg (bits : ℕ → ZMod 2) : 0 ≤ dyadicReal bits :=
  tsum_nonneg fun ℓ => by positivity

lemma dyadicReal_le_one (bits : ℕ → ZMod 2) : dyadicReal bits ≤ 1 := by
  rw [← tsum_inv_two_pow_succ]
  refine (summable_dyadicTerm bits).tsum_le_tsum (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_eq_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits = 1 ↔ ∀ ℓ, bits ℓ = 1 := by
  constructor
  · intro h ℓ
    by_contra hne
    have h0 : (bits ℓ).val = 0 := by
      rcases zmod2_val_eq_zero_or_one (bits ℓ) with hv | hv
      · exact hv
      · exfalso; apply hne
        have : (bits ℓ).val = (1 : ZMod 2).val := hv
        exact ZMod.val_injective 2 this
    have hlt : dyadicReal bits < ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) := by
      refine Summable.tsum_lt_tsum (i := ℓ) (fun k => ?_) ?_ (summable_dyadicTerm bits) summable_inv_two_pow_succ
      · calc ((bits k).val : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1)
            ≤ 1 * ((2 : ℝ)⁻¹) ^ (k + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
          _ = ((2 : ℝ)⁻¹) ^ (k + 1) := one_mul _
      · simp only [h0, Nat.cast_zero, zero_mul]; positivity
    rw [tsum_inv_two_pow_succ] at hlt
    linarith
  · intro h
    unfold dyadicReal
    have h1 : ∀ ℓ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
      intro ℓ; rw [h ℓ, ZMod.val_one]; simp
    simp_rw [h1]
    exact tsum_inv_two_pow_succ

lemma dyadicReal_lt_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits < 1 ↔ bits ≠ fun _ => 1 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ heq; exact hne ((dyadicReal_eq_one_iff bits).mpr (fun ℓ => congr_fun heq ℓ))
  · intro hne
    refine ⟨dyadicReal_le_one bits, fun heq => hne (funext ((dyadicReal_eq_one_iff bits).mp heq))⟩

/-- Binary-expansion uniqueness: if two distinct bit sequences have the same `dyadicReal`,
then one is eventually `0` and the other is eventually `1`. -/
lemma dyadicReal_eq_imp_eventually_const {b₁ b₂ : ℕ → ZMod 2}
    (hne : b₁ ≠ b₂) (heq : dyadicReal b₁ = dyadicReal b₂) :
    ∃ n₀ : ℕ, ((∀ ℓ > n₀, b₁ ℓ = 0) ∧ (∀ ℓ > n₀, b₂ ℓ = 1)) ∨
              ((∀ ℓ > n₀, b₁ ℓ = 1) ∧ (∀ ℓ > n₀, b₂ ℓ = 0)) := by
  have hex : ∃ ℓ, b₁ ℓ ≠ b₂ ℓ := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  let n₀ := Nat.find hex
  have hspec : b₁ n₀ ≠ b₂ n₀ := Nat.find_spec hex
  have hmin : ∀ ℓ < n₀, b₁ ℓ = b₂ ℓ := fun ℓ hℓ => by
    by_contra h; exact Nat.find_min hex hℓ h
  -- Helper: assuming `b₁ n₀ = 1` and `b₂ n₀ = 0`, prove `∀ ℓ > n₀, b₁ ℓ = 0 ∧ b₂ ℓ = 1`
  have hdir : ∀ (u v : ℕ → ZMod 2), (∀ ℓ < n₀, u ℓ = v ℓ) → u n₀ = 1 → v n₀ = 0 →
      dyadicReal u = dyadicReal v → (∀ ℓ > n₀, u ℓ = 0) ∧ (∀ ℓ > n₀, v ℓ = 1) := by
    intro u v hpre hu1 hv0 huv
    have hsplit_u := (summable_dyadicTerm u).sum_add_tsum_nat_add (n₀ + 1)
    have hsplit_v := (summable_dyadicTerm v).sum_add_tsum_nat_add (n₀ + 1)
    have hsum_eq : ∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
        ∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [hpre ℓ (Finset.mem_range.mp hℓ)]
    have htail_eq : ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
        ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
      have hu' : dyadicReal u = (∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
          ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_u, Finset.sum_range_succ, hu1, ZMod.val_one]; simp [add_assoc]
      have hv' : dyadicReal v = (∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_v, Finset.sum_range_succ, hv0]; simp
      linarith
    have htu_nn : 0 ≤ ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
      tsum_nonneg fun j => by positivity
    have htv_le : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by
      have hs1 : Summable (fun j : ℕ => ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      calc ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have hpow : j + (n₀ + 1) + 1 = n₀ + 1 + j + 1 := by omega
            rw [hpow]
            calc ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1) := tsum_inv_two_pow_tail (n₀ + 1)
    have htu_zero : ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
      linarith
    have htv_eq : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by linarith
    constructor
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      have hterm0 : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
        have hle := ((summable_dyadicTerm u).comp_injective (add_left_injective (n₀ + 1))).le_tsum j
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
        have hnn : 0 ≤ ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (by positivity)
        have hle' : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
            ∑' i : ℕ, ((u (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) := hle
        linarith
      have hval0 : ((u (j + (n₀ + 1))).val : ℝ) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (by positivity)
      exact ZMod.val_injective 2 (by exact_mod_cast hval0)
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      by_contra hne1
      have h0 : (v (j + (n₀ + 1))).val = 0 := by
        rcases zmod2_val_eq_zero_or_one (v (j + (n₀ + 1))) with hv | hv
        · exact hv
        · exact (hne1 (ZMod.val_injective 2 hv)).elim
      have hs1 : Summable (fun i : ℕ => ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun i : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      have hlt : ∑' i : ℕ, ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) <
          ∑' i : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := by
        refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ hs1 hs2
        · have hpow : i + (n₀ + 1) + 1 = n₀ + 1 + i + 1 := by omega
          rw [hpow]
          calc ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)
              ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) :=
                mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
            _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := one_mul _
        · simp only [h0, Nat.cast_zero, zero_mul]; positivity
      rw [tsum_inv_two_pow_tail (n₀ + 1)] at hlt
      linarith
  rcases zmod2_val_eq_zero_or_one (b₁ n₀) with h1 | h1 <;>
    rcases zmod2_val_eq_zero_or_one (b₂ n₀) with h2 | h2
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim
  · have hb1 : b₁ n₀ = 0 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 1 := ZMod.val_injective 2 h2
    have h := hdir b₂ b₁ (fun ℓ hℓ => (hmin ℓ hℓ).symm) hb2 hb1 heq.symm
    exact ⟨n₀, Or.inr ⟨h.2, h.1⟩⟩
  · have hb1 : b₁ n₀ = 1 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 0 := ZMod.val_injective 2 h2
    exact ⟨n₀, Or.inl (hdir b₁ b₂ hmin hb1 hb2 heq)⟩
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim

/-- Every real number has at most two binary expansions in `ℕ → ZMod 2`. -/
lemma dyadicReal_fiber_finite (a : ℝ) : {b : ℕ → ZMod 2 | dyadicReal b = a}.Finite := by
  by_cases h1 : ∃ b₁ : ℕ → ZMod 2, dyadicReal b₁ = a
  · obtain ⟨b₁, hb1⟩ := h1
    by_cases h2 : ∃ b₂ : ℕ → ZMod 2, dyadicReal b₂ = a ∧ b₂ ≠ b₁
    · obtain ⟨b₂, hb2, hne12⟩ := h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁, b₂} : Set (ℕ → ZMod 2)) := by
        intro b₃ hb3
        by_cases h31 : b₃ = b₁
        · exact Or.inl h31
        · by_cases h32 : b₃ = b₂
          · exact Or.inr h32
          · exfalso
            obtain ⟨n12, h12⟩ := dyadicReal_eq_imp_eventually_const hne12 (hb2.trans hb1.symm)
            obtain ⟨n31, h31'⟩ := dyadicReal_eq_imp_eventually_const h31 (hb3.trans hb1.symm)
            obtain ⟨n32, h32'⟩ := dyadicReal_eq_imp_eventually_const h32 (hb3.trans hb2.symm)
            let N := max n12 (max n31 n32) + 1
            have hN12 : n12 < N := by omega
            have hN31 : n31 < N := by omega
            have hN32 : n32 < N := by omega
            have h01 : (0 : ZMod 2) ≠ 1 := by decide
            rcases h12 with ⟨h2z, h1o⟩ | ⟨h2o, h1z⟩
            · rcases h31' with ⟨h3z, _⟩ | ⟨_, h1z'⟩
              · rcases h32' with ⟨_, h2o'⟩ | ⟨h3o, _⟩
                · exact h01 ((h2z N hN12).symm.trans (h2o' N hN32))
                · exact h01 ((h3z N hN31).symm.trans (h3o N hN32))
              · exact h01 ((h1z' N hN31).symm.trans (h1o N hN12))
            · rcases h31' with ⟨_, h1o'⟩ | ⟨h3o, _⟩
              · exact h01 ((h1z N hN12).symm.trans (h1o' N hN31))
              · rcases h32' with ⟨h3z', _⟩ | ⟨_, h2z'⟩
                · exact h01 ((h3z' N hN32).symm.trans (h3o N hN31))
                · exact h01 ((h2z' N hN32).symm.trans (h2o N hN12))
      exact (Set.finite_singleton b₂ |>.insert b₁).subset hsub
    · push_neg at h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁} : Set (ℕ → ZMod 2)) :=
        fun b hb => by rw [Set.mem_singleton_iff]; exact h2 b hb
      exact (Set.finite_singleton b₁).subset hsub
  · push_neg at h1
    have hempty : {b : ℕ → ZMod 2 | dyadicReal b = a} = ∅ := by
      ext b; simp [h1 b]
    rw [hempty]; exact Set.finite_empty

/-- `borelMS ℝ` is generated by open intervals `Ioo a b`. -/
lemma isPiSystem_Ioo_real :
    IsPiSystem (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  rintro _ ⟨⟨a1, b1⟩, rfl⟩ _ ⟨⟨a2, b2⟩, rfl⟩ _
  exact ⟨⟨max a1 a2, min b1 b2⟩, by ext x; simp; tauto⟩

lemma generateFrom_Ioo_real :
    (borelMS ℝ) = MeasurableSpace.generateFrom (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    have hs' : IsOpen s := hs
    let Q := {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ s}
    have heq : s = ⋃ q ∈ Q, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) := by
      ext x
      constructor
      · intro hx
        rw [Metric.isOpen_iff] at hs'
        obtain ⟨ε, hε, hball⟩ := hs' x hx
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
        refine Set.mem_biUnion (x := (a, b)) (fun y hy => hball ?_) ⟨ha2, hb1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rintro ⟨_, ⟨q, rfl⟩, _, ⟨hq, rfl⟩, hx⟩; exact hq hx
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable Q) fun q _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨((q.1 : ℝ), (q.2 : ℝ)), rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact measurableSet_Ioo_real a b

/-- `dyadicReal` is measurable from `ShiftSpace` to `(ℝ, borelMS ℝ)`. -/
lemma measurable_dyadicReal : Measurable dyadicReal := by
  -- Show preimages of `Ioi a` are measurable, hence `Ioo a b = Ioi a ∩ Iio b` are measurable
  have hIoi : ∀ a : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Ioi a) := by
    intro a
    have heq : dyadicReal ⁻¹' Set.Ioi a =
        ⋃ N : ℕ, {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro h
        have htend := (summable_dyadicTerm b).hasSum.tendsto_sum_nat
        have hev := htend.eventually (isOpen_Ioi.mem_nhds h)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
        exact ⟨N, hN N le_rfl⟩
      · rintro ⟨N, hN⟩
        exact lt_of_lt_of_le hN ((summable_dyadicTerm b).sum_le_tsum (Finset.range N)
          (fun _ _ => by positivity))
    rw [heq]
    refine MeasurableSet.iUnion fun N => ?_
    -- Depends only on the first `N` coordinates `Fin N` -> finite union of cylinders!
    let S : Set (Fin N → ZMod 2) :=
      {v | a < ∑ ℓ : Fin N, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.1 + 1)}
    have hcyl : {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} =
        (fun b : ℕ → ZMod 2 => fun ℓ : Fin N => b ℓ.1) ⁻¹' S := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_preimage, S]
      rw [Fin.sum_univ_eq_sum_range (fun ℓ => ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) N]
    rw [hcyl]
    exact (measurable_pi_iff.mpr fun ℓ => measurable_pi_apply ℓ.1) MeasurableSet.of_discrete
  have hIio : ∀ b : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Iio b) := by
    intro b
    have heq : dyadicReal ⁻¹' Set.Iio b =
        ⋃ k : ℕ, (dyadicReal ⁻¹' Set.Ioi (b - ((k + 1 : ℕ) : ℝ)⁻¹))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ioi, not_lt]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨k, ?_⟩
        rw [one_div] at hk
        have : ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) + 1)⁻¹ := by norm_cast
        rw [this]; linarith
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hIoi _).compl
  show @Measurable ShiftSpace ℝ _ (borelMS ℝ) dyadicReal
  rw [generateFrom_Ioo_real]
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have heq : dyadicReal ⁻¹' Set.Ioo a b = (dyadicReal ⁻¹' Set.Ioi a) ∩ (dyadicReal ⁻¹' Set.Iio b) := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]; exact (hIoi a).inter (hIio b)

/-- Canonical uniform probability measure on `[0, 1]` (Lebesgue measure on `[0, 1]`),
constructed as the pushforward of fair coin flips under `dyadicReal`. -/
noncomputable def unif01 : ProbMeas ℝ :=
  shiftMeasure.map dyadicReal measurable_dyadicReal

/-- Canonical uniform probability measure on `[-1/2, 1/2]`. -/
noncomputable def unifHalf : ProbMeas ℝ :=
  shiftMeasure.map (fun b => dyadicReal b - 1 / 2)
    ((measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp measurable_dyadicReal)

/-- Every singleton in `ShiftSpace` is measurable and has `shiftMeasure = 0`. -/
lemma measurableSet_singleton_shift (b : ShiftSpace) : MeasurableSet ({b} : Set ShiftSpace) := by
  have heq : ({b} : Set ShiftSpace) = ⋂ ℓ : ℕ, (fun x : ShiftSpace => x ℓ) ⁻¹' {b ℓ} := by
    ext x; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) MeasurableSet.of_discrete

private lemma uniformFintype_zmod2_singleton (z : ZMod 2) :
    ProbMeas.uniformFintype (ZMod 2) {z} = (2 : ℝ≥0∞)⁻¹ := by
  simp [ProbMeas.uniformFintype, ProbMeas.dirac, ZMod.card, Finset.filter_eq']

lemma shiftMeasure_singleton (b : ShiftSpace) : shiftMeasure {b} = 0 :=
  cantorProb_singleton_eq_zero _ b (fun ℓ => (uniformFintype_zmod2_singleton (b ℓ)).le)
    (measurableSet_singleton_shift b)

lemma unif01_singleton (a : ℝ) : unif01 {a} = 0 := by
  change shiftMeasure (dyadicReal ⁻¹' {a}) = 0
  have hfin := dyadicReal_fiber_finite a
  have heq : dyadicReal ⁻¹' {a} = ⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace) := by
    ext b; simp [Set.Finite.mem_toFinset]
  rw [heq]
  apply le_antisymm _ (zero_le _)
  calc shiftMeasure (⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace))
      ≤ ∑ b ∈ hfin.toFinset, shiftMeasure {b} :=
        shiftMeasure.biUnion_finset_le hfin.toFinset _ fun b _ => measurableSet_singleton_shift b
    _ = 0 := by simp [shiftMeasure_singleton]

/-- MSB-first `n`-bit binary expansion of `k < 2^n`. -/
private def msbBit (n k : ℕ) (ℓ : Fin n) : ZMod 2 :=
  if Nat.testBit k (n - 1 - ℓ.1) then 1 else 0

private lemma sum_msbBit (n : ℕ) : ∀ k < 2 ^ n,
    ∑ ℓ : Fin n, ((msbBit n k ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.1 + 1) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | succ n ih =>
    intro k hk
    have hq_lt : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfirst : ∑ ℓ : Fin n, ((msbBit (n + 1) k ℓ.castSucc).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.1 + 1) =
        ((k / 2 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← ih (k / 2) hq_lt]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hbit : msbBit (n + 1) k ℓ.castSucc = msbBit n (k / 2) ℓ := by
        unfold msbBit
        simp only [Fin.val_castSucc]
        have hidx : n + 1 - 1 - ℓ.1 = (n - 1 - ℓ.1) + 1 := by omega
        simp only [hidx, Nat.testBit_succ]
      rw [hbit]
    have hlast : ((msbBit (n + 1) k (Fin.last n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + 1) =
        ((k % 2 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
      unfold msbBit
      have h0 : n + 1 - 1 - (Fin.last n).1 = 0 := by simp
      rw [h0, Nat.testBit_zero]
      by_cases hodd : k % 2 = 1
      · simp [hodd, ZMod.val_one, div_eq_mul_inv]
      · have heven : k % 2 = 0 := by omega
        simp [heven]
    rw [hfirst, hlast]
    have hdiv : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hdiv, hpow]
    field_simp

/-- Prefix-bit value of `b` on its first `n` bits as an integer in `{0, ..., 2^n - 1}`. -/
private def prefixNat (n : ℕ) (b : ShiftSpace) : ℕ :=
  ∑ ℓ : Fin n, (b ℓ.1).val * 2 ^ (n - 1 - ℓ.1)

private lemma prefixNat_lt (n : ℕ) (b : ShiftSpace) : prefixNat n b < 2 ^ n := by
  induction n with
  | zero => simp [prefixNat]
  | succ n ih =>
    unfold prefixNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ ℓ : Fin n, (b ℓ.1).val * 2 ^ (n + 1 - 1 - ℓ.1) = 2 * prefixNat n b := by
      unfold prefixNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hidx : n + 1 - 1 - ℓ.1 = (n - 1 - ℓ.1) + 1 := by omega
      rw [hidx, pow_succ]; ring
    have h2 : (b n).val * 2 ^ (n + 1 - 1 - n) ≤ 1 := by
      have hlt := (b n).val_lt
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      omega
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega

private lemma prefixNat_sum_real (n : ℕ) (b : ShiftSpace) :
    ∑ ℓ ∈ Finset.range n, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
      ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold prefixNat
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - ℓ.1) * (2 : ℝ) ^ (ℓ.1 + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  rw [h2n, hpow]
  have hnz : (2 : ℝ) ^ (n - 1 - ℓ.1) ≠ 0 := by positivity
  have hnz2 : (2 : ℝ) ^ (ℓ.1 + 1) ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_assoc (((b ℓ.1).val : ℝ)), mul_inv_cancel₀ hnz, mul_one, inv_pow]

private lemma prefixNat_eq_iff (n : ℕ) (b : ShiftSpace) {k : ℕ} (hk : k < 2 ^ n) :
    prefixNat n b = k ↔ ∀ ℓ : Fin n, b ℓ.1 = msbBit n k ℓ := by
  constructor
  · intro heq
    induction n generalizing k with
    | zero => intro ℓ; exact Fin.elim0 ℓ
    | succ n ih =>
      have hsplit : prefixNat (n + 1) b = 2 * prefixNat n b + (b n).val := by
        conv_lhs => unfold prefixNat
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 : ∑ ℓ : Fin n, (b ℓ.1).val * 2 ^ (n + 1 - 1 - ℓ.1) = 2 * prefixNat n b := by
          unfold prefixNat; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hidx : n + 1 - 1 - ℓ.1 = (n - 1 - ℓ.1) + 1 := by omega
          rw [hidx, pow_succ]; ring
        rw [h1]; simp
      have hbv := (b n).val_lt
      have hdiv : prefixNat n b = k / 2 := by omega
      have hmod : (b n).val = k % 2 := by omega
      have hqlt : k / 2 < 2 ^ n := by have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega
      have hpre := ih hqlt hdiv
      intro ℓ
      refine Fin.lastCases ?_ (fun i => ?_) ℓ
      · unfold msbBit
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
        by_cases h1 : k % 2 = 1
        · rw [if_pos (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
        · rw [if_neg (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_zero]; omega)
      · have hbit : msbBit (n + 1) k i.castSucc = msbBit n (k / 2) i := by
          unfold msbBit
          simp only [Fin.val_castSucc]
          have hidx : n + 1 - 1 - i.1 = (n - 1 - i.1) + 1 := by omega
          simp only [hidx, Nat.testBit_succ]
        rw [hbit]; exact hpre i
  · intro hall
    have hsum : ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← prefixNat_sum_real, ← sum_msbBit n k hk, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hall ℓ]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : ((prefixNat n b : ℕ) : ℝ) = (k : ℝ) := (div_left_inj' h2n).mp hsum
    exact_mod_cast hreal

/-- Exact measure of every dyadic half-open cell `[k / 2^n, (k + 1) / 2^n)` under `unif01`. -/
lemma unif01_Ico_dyadic (n k : ℕ) (hk : k < 2 ^ n) :
    unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  let cyl : Set ShiftSpace := ((Finset.range n : Finset ℕ) : Set ℕ).pi
    (fun ℓ => if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ)
  have hcyl_m : MeasurableSet cyl :=
    MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hcyl_prob : shiftMeasure cyl = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [shiftMeasure, cantorProb_pi]
    have hterm : ∀ ℓ ∈ Finset.range n,
        ProbMeas.uniformFintype (ZMod 2) (if h : ℓ < n then {msbBit n k ⟨ℓ, h⟩} else Set.univ) =
        (2 : ℝ≥0∞)⁻¹ := by
      intro ℓ hℓ
      rw [dif_pos (Finset.mem_range.mp hℓ)]
      exact uniformFintype_zmod2_singleton _
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  -- Compare `dyadicReal ⁻¹' Ico (k/2^n) ((k+1)/2^n)` with `cyl`: they differ only on `dyadicReal ⁻¹' {k/2^n, (k+1)/2^n}`!
  let A := dyadicReal ⁻¹' Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
  let E := (dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}) ∪
           (dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
  have hAm : MeasurableSet A := measurable_dyadicReal (measurableSet_Ico_real _ _)
  have hEm : MeasurableSet E :=
    (measurable_dyadicReal (measurableSet_singleton_real _)).union
    (measurable_dyadicReal (measurableSet_singleton_real _))
  have hE0 : shiftMeasure E = 0 := by
    apply le_antisymm _ (zero_le _)
    have hsub := shiftMeasure.biUnion_finset_le ({0, 1} : Finset ℕ)
      (fun i => if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
                else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))})
      (fun i _ => by dsimp only; split_ifs <;> exact measurable_dyadicReal (measurableSet_singleton_real _))
    have hu : (⋃ i ∈ ({0, 1} : Finset ℕ),
        if i = 0 then dyadicReal ⁻¹' {((k : ℝ) / ((2 ^ n : ℕ) : ℝ))}
        else dyadicReal ⁻¹' {(((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))}) = E := by
      ext x; simp [E]
    rw [hu] at hsub
    refine hsub.trans ?_
    have h0 := unif01_singleton ((k : ℝ) / ((2 ^ n : ℕ) : ℝ))
    have h1 := unif01_singleton (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, ↓reduceIte, one_ne_zero]
    change unif01 _ + unif01 _ ≤ 0
    rw [h0, h1, add_zero]
  have hdiff1 : A ⊆ cyl ∪ E := by
    intro b hb
    by_cases hcylb : b ∈ cyl
    · exact Or.inl hcylb
    · right
      have hne : prefixNat n b ≠ k := by
        intro heq; apply hcylb
        intro ℓ hℓ
        have hlt := Finset.mem_range.mp hℓ
        dsimp only
        rw [dif_pos hlt, Set.mem_singleton_iff]
        exact (prefixNat_eq_iff n b hk).mp heq ⟨ℓ, hlt⟩
      have hdecomp : dyadicReal b = ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
          ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
        unfold dyadicReal
        rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real]
      have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
        tsum_nonneg fun _ => by positivity
      have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
          ((2 ^ n : ℕ) : ℝ)⁻¹ := by
        have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
        have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
        calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
            ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
              refine hs1.tsum_le_tsum (fun j => ?_) hs2
              have : j + n + 1 = n + j + 1 := by omega
              rw [this]
              calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                  ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                    mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
                _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
          _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
          _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
      have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left
        have hle1 : prefixNat n b + 1 ≤ k := hlt
        have hupper : dyadicReal b ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
          rw [hdecomp]
          calc ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) + ((2 ^ n : ℕ) : ℝ)⁻¹ :=
                add_le_add_right htail_le _
            _ = ((prefixNat n b + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
                rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
            _ ≤ (k : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hle1) h2n_pos.le
        exact le_antisymm hupper hb.1
      · exfalso
        have hge1 : k + 1 ≤ prefixNat n b := hgt
        have hlower : (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤ dyadicReal b := by
          rw [hdecomp]
          calc (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
              ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hge1) h2n_pos.le
            _ ≤ ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) +
                ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
                le_add_of_nonneg_right htail_nn
        exact not_le_of_gt hb.2 hlower
  have hdiff2 : cyl ⊆ A ∪ E := by
    intro b hcylb
    have heq_pre : prefixNat n b = k := (prefixNat_eq_iff n b hk).mpr fun ℓ => by
      have hmem := hcylb ℓ.1 (Finset.mem_range.mpr ℓ.2)
      dsimp only at hmem
      rw [dif_pos ℓ.2, Set.mem_singleton_iff] at hmem
      exact hmem
    have hdecomp : dyadicReal b = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) +
        ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) := by
      unfold dyadicReal
      rw [← (summable_dyadicTerm b).sum_add_tsum_nat_add n, prefixNat_sum_real, heq_pre]
    have htail_nn : 0 ≤ ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) :=
      tsum_nonneg fun _ => by positivity
    have htail_le : ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1) ≤
        ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      have hs1 := (summable_dyadicTerm b).comp_injective (add_left_injective n)
      have hs2 := summable_inv_two_pow_succ.comp_injective (add_right_injective n)
      calc ∑' j : ℕ, ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + n + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have : j + n + 1 = n + j + 1 := by omega
            rw [this]
            calc ((b (j + n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ n := tsum_inv_two_pow_tail n
        _ = ((2 ^ n : ℕ) : ℝ)⁻¹ := by rw [inv_pow]; norm_cast
    have hlo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ dyadicReal b := by rw [hdecomp]; linarith
    have hhi : dyadicReal b ≤ ((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [hdecomp, Nat.cast_add, Nat.cast_one, add_div, one_div]; linarith
    rcases lt_or_eq_of_le hhi with hlt | heq_hi
    · exact Or.inl ⟨hlo, hlt⟩
    · exact Or.inr (Or.inr heq_hi)
  have hle1 : shiftMeasure A ≤ shiftMeasure cyl := by
    calc shiftMeasure A ≤ shiftMeasure (cyl ∪ E) := shiftMeasure.mono hAm (hcyl_m.union hEm) hdiff1
      _ = shiftMeasure (cyl ∪ (E \ cyl)) := by congr 1; ext x; by_cases h : x ∈ cyl <;> simp [h]
      _ = shiftMeasure cyl + shiftMeasure (E \ cyl) :=
          shiftMeasure.union_disjoint hcyl_m (hEm.diff hcyl_m) disjoint_sdiff_self_right
      _ ≤ shiftMeasure cyl + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hcyl_m) hEm Set.diff_subset) _
      _ = shiftMeasure cyl := by rw [hE0, add_zero]
  have hle2 : shiftMeasure cyl ≤ shiftMeasure A := by
    calc shiftMeasure cyl ≤ shiftMeasure (A ∪ E) := shiftMeasure.mono hcyl_m (hAm.union hEm) hdiff2
      _ = shiftMeasure (A ∪ (E \ A)) := by congr 1; ext x; by_cases h : x ∈ A <;> simp [h]
      _ = shiftMeasure A + shiftMeasure (E \ A) :=
          shiftMeasure.union_disjoint hAm (hEm.diff hAm) disjoint_sdiff_self_right
      _ ≤ shiftMeasure A + shiftMeasure E :=
          add_le_add_right (shiftMeasure.mono (hEm.diff hAm) hEm Set.diff_subset) _
      _ = shiftMeasure A := by rw [hE0, add_zero]
  exact (le_antisymm hle1 hle2).trans hcyl_prob

/-- Exact length formula for intervals inside `[0, 1]` under `unif01`. -/
lemma unif01_Ioo_of_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  have hle_diff : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (b - a) ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε ∧
      unif01 (Set.Ioo a b) ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (4 : ℝ) / ((2 ^ n : ℕ) : ℝ) < ε := by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
      refine ⟨n + 1, ?_⟩
      have h1 : ((n : ℝ) + 1) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
        have hnat : n + 1 ≤ 2 ^ (n + 1) := le_of_lt (Nat.lt_two_pow_self (n := n + 1))
        exact_mod_cast hnat
      have h2 : (1 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) h1
      have h4 : (4 : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) = 4 * (1 / ((2 ^ (n + 1) : ℕ) : ℝ)) := by ring
      linarith
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hb0 : 0 ≤ b := le_trans ha hab
    let K_hi : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    let K_lo : Finset ℕ := (Finset.range (2 ^ n)).filter fun k : ℕ =>
      a < ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) ∧ (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) < b
    have hcov_hi : Set.Ioo a b ⊆ ⋃ k ∈ K_hi,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1.le
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb
      let k : ℕ := Nat.floor (x * ((2 ^ n : ℕ) : ℝ))
      have hk_lt : k < 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        have : x * ((2 ^ n : ℕ) : ℝ) < 1 * ((2 ^ n : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hx1 h2n_pos
        simpa using this
      have hk_lo : (k : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ x := by
        rw [div_le_iff₀ h2n_pos]; exact Nat.floor_le (by positivity)
      have hk_hi : x < (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
        rw [lt_div_iff₀ h2n_pos, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (x * ((2 ^ n : ℕ) : ℝ))
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt,
        lt_trans hx.1 hk_hi, lt_of_le_of_lt hk_lo hx.2⟩) ⟨hk_lo, hk_hi⟩
    have hcov_lo : (⋃ k ∈ K_lo,
        Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) ⊆ Set.Ioo a b := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨k, hk, hx1, hx2⟩ := hx
      have hkf := (Finset.mem_filter.mp hk).2
      exact ⟨lt_of_lt_of_le hkf.1 hx1, lt_trans hx2 hkf.2⟩
    have hdisj : ∀ (K : Finset ℕ), (K : Set ℕ).PairwiseDisjoint
        (fun k => Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
      intro K k1 _ k2 _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((k1 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k2 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2n_pos.le
        linarith [h1.2, h2.1]
      · have hle : ((k2 + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (k1 : ℝ) / ((2 ^ n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) h2n_pos.le
        linarith [h2.2, h1.1]
    have hmeas_union : ∀ K : Finset ℕ, K ⊆ Finset.range (2 ^ n) →
        unif01 (⋃ k ∈ K, Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
          ENNReal.ofReal ((K.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
      intro K hK
      rw [unif01.biUnion_finset_disjoint K _ (fun _ _ => measurableSet_Ico_real _ _) (hdisj K)]
      have hterm : ∀ k ∈ K,
          unif01 (Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) =
            ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ :=
        fun k hk => unif01_Ico_dyadic n k (Finset.mem_range.mp (hK hk))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_div_of_pos h2n_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv]
    have hKhi_card : (K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ) ≤ (b - a) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ))
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) + 1
      have hsub : K_hi ⊆ Finset.Ico lo hi := by
        intro k hk
        have hf := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_Ico]
        constructor
        · by_contra hlt; push_neg at hlt
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) := by
            have hle : k + 1 ≤ lo := hlt
            exact (by exact_mod_cast hle : ((k + 1 : ℕ) : ℝ) ≤ (lo : ℝ)).trans (Nat.floor_le (by positivity))
          have := (lt_div_iff₀ h2n_pos).mp hf.1; linarith
        · have h1 : (k : ℝ) < b * ((2 ^ n : ℕ) : ℝ) := (div_lt_iff₀ h2n_pos).mp hf.2
          have h2 : (k : ℝ) < (hi : ℝ) := by
            have := Nat.lt_floor_add_one (b * ((2 ^ n : ℕ) : ℝ))
            have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
            linarith
          exact_mod_cast h2
      have hcard : K_hi.card ≤ hi - lo := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico lo hi)
      have hlo_ge : a * ((2 ^ n : ℕ) : ℝ) - 1 < (lo : ℝ) := by
        have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ)); linarith
      have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) + 1 := by
        have hfl := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
        have hhi : (hi : ℝ) = (Nat.floor (b * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [hi]
        linarith
      have hcard_r : (K_hi.card : ℝ) ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by
        by_cases hle : lo ≤ hi
        · have : (K_hi.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
            have := Nat.cast_sub (R := ℝ) hle
            have h1 : (K_hi.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hcard
            linarith
          linarith
        · have : hi - lo = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hk0 : K_hi.card = 0 := by omega
          rw [hk0]; simp
          have hba0 : 0 ≤ (b - a) * ((2 ^ n : ℕ) : ℝ) := mul_nonneg (sub_nonneg.mpr hab) h2n_pos.le
          push_cast at hba0
          linarith
      rw [div_le_iff₀ h2n_pos]
      have : ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
          (b - a) * ((2 ^ n : ℕ) : ℝ) + 4 := by field_simp
      linarith
    have hKlo_card : (b - a) ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ) := by
      let lo := Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) + 1
      let hi := Nat.floor (b * ((2 ^ n : ℕ) : ℝ))
      by_cases hsmall : hi ≤ lo + 1
      · have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have h3 : (hi : ℝ) ≤ (lo : ℝ) + 1 := by exact_mod_cast hsmall
        have hba : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ 4 := by linarith
        have hba' : b - a ≤ 4 / ((2 ^ n : ℕ) : ℝ) := (le_div_iff₀ h2n_pos).mpr hba
        have hnn : 0 ≤ (K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by positivity
        linarith
      · push_neg at hsmall
        have hsub : Finset.Ico lo (hi - 1) ⊆ K_lo := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          have hlt2n : k < 2 ^ n := by
            have hhi_le : (hi : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
              calc (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
                _ ≤ 1 * ((2 ^ n : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hb h2n_pos.le
                _ = ((2 ^ n : ℕ) : ℝ) := one_mul _
            have hhi_nat : hi ≤ 2 ^ n := by exact_mod_cast hhi_le
            omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2n, ?_, ?_⟩
          · rw [lt_div_iff₀ h2n_pos]
            have hlo_gt : a * ((2 ^ n : ℕ) : ℝ) < (lo : ℝ) := by
              have := Nat.lt_floor_add_one (a * ((2 ^ n : ℕ) : ℝ))
              have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
              linarith
            exact lt_of_lt_of_le hlo_gt (by exact_mod_cast hk.1)
          · rw [div_lt_iff₀ h2n_pos]
            have hhi_le : (hi : ℝ) ≤ b * ((2 ^ n : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hb0 h2n_pos.le)
            have hk_lt : k + 1 < hi := by omega
            exact lt_of_lt_of_le (by exact_mod_cast hk_lt) hhi_le
        have hcard : hi - 1 - lo ≤ K_lo.card := by
          simpa [Nat.card_Ico] using Finset.card_le_card hsub
        have h1 : b * ((2 ^ n : ℕ) : ℝ) < (hi : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (lo : ℝ) ≤ a * ((2 ^ n : ℕ) : ℝ) + 1 := by
          have := Nat.floor_le (show 0 ≤ a * ((2 ^ n : ℕ) : ℝ) by positivity)
          have hlo : (lo : ℝ) = (Nat.floor (a * ((2 ^ n : ℕ) : ℝ)) : ℝ) + 1 := by simp [lo]
          linarith
        have hcard_r : (hi : ℝ) - 1 - (lo : ℝ) ≤ (K_lo.card : ℝ) := by
          have hle1 : 1 ≤ hi := by omega
          have hle2 : lo ≤ hi - 1 := by omega
          have hc : ((hi - 1 - lo : ℕ) : ℝ) ≤ (K_lo.card : ℝ) := by exact_mod_cast hcard
          rw [Nat.cast_sub hle2, Nat.cast_sub hle1] at hc
          simpa using hc
        have hmul : (b - a) * ((2 ^ n : ℕ) : ℝ) ≤ (K_lo.card : ℝ) + 4 := by linarith
        rw [← mul_le_mul_iff_left₀ h2n_pos]
        have : ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) =
            (K_lo.card : ℝ) + 4 := by field_simp
        linarith
    constructor
    · calc ENNReal.ofReal (b - a)
          ≤ ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ) + 4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_le_ofReal hKlo_card
        _ = ENNReal.ofReal ((K_lo.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_add (by positivity) (by positivity)
        _ = unif01 (⋃ k ∈ K_lo, Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) +
            ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) := by
            rw [hmeas_union K_lo (Finset.filter_subset _ _)]
        _ ≤ unif01 (Set.Ioo a b) + ENNReal.ofReal ε := by
            refine add_le_add (unif01.mono (MeasurableSet.biUnion K_lo.countable_toSet fun _ _ => measurableSet_Ico_real _ _)
              (measurableSet_Ioo_real a b) hcov_lo) (ENNReal.ofReal_le_ofReal hn.le)
    · calc unif01 (Set.Ioo a b)
          ≤ unif01 (⋃ k ∈ K_hi, Set.Ico ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))) :=
            unif01.mono (measurableSet_Ioo_real a b)
              (MeasurableSet.biUnion K_hi.countable_toSet fun _ _ => measurableSet_Ico_real _ _) hcov_hi
        _ = ENNReal.ofReal ((K_hi.card : ℝ) / ((2 ^ n : ℕ) : ℝ)) :=
            hmeas_union K_hi (Finset.filter_subset _ _)
        _ ≤ ENNReal.ofReal ((b - a) + 4 / ((2 ^ n : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hKhi_card
        _ = ENNReal.ofReal (b - a) + ENNReal.ofReal (4 / ((2 ^ n : ℕ) : ℝ)) :=
            ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)
        _ ≤ ENNReal.ofReal (b - a) + ENNReal.ofReal ε :=
            add_le_add_right (ENNReal.ofReal_le_ofReal hn.le) _
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).2
    simpa [ENNReal.ofReal_coe_nnreal] using h
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have h := (hle_diff (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
    simpa [ENNReal.ofReal_coe_nnreal] using h

lemma unif01_Ioo (a b : ℝ) :
    unif01 (Set.Ioo a b) = ENNReal.ofReal (min 1 b - max 0 a) := by
  -- `dyadicReal` takes values in `[0, 1]`, and endpoints `{0}, {1}` have measure `0`
  have h01 : unif01 (Set.Ioo (0 : ℝ) 1) = 1 := by
    simpa using unif01_Ioo_of_subset le_rfl zero_le_one le_rfl
  have hcompl0 : unif01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unif01.compl_eq (measurableSet_Ioo_real 0 1), h01, tsub_self]
  have hinter : unif01 (Set.Ioo a b) = unif01 (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) := by
    have hsplit : Set.Ioo a b = (Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1) ∪ (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) := by
      ext x; by_cases h : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp
    conv_lhs => rw [hsplit]
    rw [unif01.union_disjoint ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1))
      ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
      (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
    have hnull : unif01 (Set.Ioo a b ∩ (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 :=
      le_antisymm ((unif01.mono ((measurableSet_Ioo_real a b).inter (measurableSet_Ioo_real 0 1).compl)
        (measurableSet_Ioo_real 0 1).compl Set.inter_subset_right).trans_eq hcompl0) (zero_le _)
    rw [hnull, add_zero]
  rw [hinter]
  have heq : Set.Ioo a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (max 0 a) (min 1 b) := by
    ext x; simp; tauto
  rw [heq]
  by_cases hle : max 0 a ≤ min 1 b
  · exact unif01_Ioo_of_subset (le_max_left 0 a) hle (min_le_left 1 b)
  · have hempty : Set.Ioo (max 0 a) (min 1 b) = ∅ := Set.Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hle))
    rw [hempty, unif01.empty, ENNReal.ofReal_of_nonpos (by linarith)]


/-- Lebesgue integral of a nonnegative function on a probability space via dyadic scaling. -/
noncomputable def nnIntegral {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))

lemma measurable_pi_of_continuous {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : Continuous f) :
    Measurable f := by
  have h := measurable_of_continuous_borel hf
  rwa [borelMS_pi_fin_eq s] at h

private lemma measurable_add_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x + g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hsum : Measurable (fun v : Fin 2 → ℝ => v 0 + v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).add (continuous_apply 1))
  exact hsum.comp hp

private lemma measurable_mul_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) := by
  let pair : α → (Fin 2 → ℝ) := fun x i => Fin.cases (f x) (fun _ => g x) i
  have hp : Measurable pair :=
    measurable_pi_iff.mpr fun i => Fin.cases hf (fun _ => hg) i
  have hmul : Measurable (fun v : Fin 2 → ℝ => v 0 * v 1) :=
    measurable_pi_of_continuous ((continuous_apply 0).mul (continuous_apply 1))
  exact hmul.comp hp

private lemma measurable_neg_real {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => -f x) :=
  (measurable_of_continuous_borel continuous_neg).comp hf

private lemma measurable_const_mul_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => c * f x) :=
  (measurable_of_continuous_borel (continuous_const.mul continuous_id)).comp hf

private lemma measurable_div_const_real {α : Type*} [MeasurableSpace α] (c : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => f x / c) :=
  (measurable_of_continuous_borel (continuous_id.div_const c)).comp hf

private lemma measurable_ite_real {α : Type*} [MeasurableSpace α] {S : Set α}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => if x ∈ S then f x else 0) := by
  intro E hE
  have hpre : (fun x => if x ∈ S then f x else 0) ⁻¹' E =
      (f ⁻¹' E ∩ S) ∪ ((fun _ : α => (0 : ℝ)) ⁻¹' E ∩ Sᶜ) := by
    ext x; by_cases hx : x ∈ S
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        and_true, not_true_eq_false, and_false, or_false]
    · simp only [Set.mem_preimage, hx, ↓reduceIte, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        and_false, not_false_eq_true, and_true, false_or]
  rw [hpre]
  exact ((hf hE).inter hS).union ((measurable_const hE).inter hS.compl)

private lemma measurable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hm : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact measurable_add_real (hm a (Finset.mem_insert_self a s))
      (ih fun i hi => hm i (Finset.mem_insert_of_mem hi))


/-! #### Exact `nnIntegral` and `unitCubeIntegral` Evaluation -/

private lemma ennreal_div_div_nat (a : ℝ≥0∞) {m n : ℕ} (hm : m ≠ 0) (_hn : n ≠ 0) :
    a / (m : ℝ≥0∞) / (n : ℝ≥0∞) = a / ((m * n : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm)) (Or.inl (ENNReal.natCast_ne_top m))]

/-- Halving identity `2 * probExpect μ (g / 2) = probExpect μ g` for `[0, 1]`-valued functions. -/
lemma probExpect_div_two {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    (2 : ℝ≥0∞) * probExpect μ (fun x => g x / 2) = probExpect μ g := by
  have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
    refine ⟨fun x => (ENNReal.div_le_of_le_mul (by
        calc g x ≤ 1 := hg.1 x
          _ ≤ 1 * 2 := by norm_num)),
      fun c => ?_, fun c => ?_⟩
    · have heq : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
        ext x; simp only [Set.mem_setOf_eq]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.1 _
    · have heq : {x | c < g x / 2} = {x | c * 2 < g x} := by
        ext x; simp only [Set.mem_setOf_eq]
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.2 _
  have hstep : ∀ n : ℕ, (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) = dyadicL n μ g := by
    intro n
    unfold dyadicL
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [hpow, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hempty : {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [← hpow]
        have h1 : (1 : ℝ≥0∞) / 2 < ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
          have h12 : (1 : ℝ≥0∞) / 2 = ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
            rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, one_mul, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_left_comm ((2 ^ n : ℕ) : ℝ≥0∞),
              ENNReal.mul_inv_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n), mul_one]
          rw [h12]
          exact ennreal_div_lt_div_of_lt (by omega : 2 ^ n < 2 ^ n + k + 1) (n + 1)
        exact lt_of_le_of_lt (ENNReal.div_le_div_right (hg.1 x) 2) h1
      rw [hempty, μ.empty]
    rw [hzero, add_zero]
    have hlow : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} =
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x} := by
      intro k _
      congr 1; ext x; simp only [Set.mem_setOf_eq]
      rw [← hpow, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      have heq : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * 2 =
          ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, mul_assoc, mul_comm ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞),
          ← mul_assoc (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul, div_eq_mul_inv]
      rw [heq]
    rw [Finset.sum_congr rfl hlow, ← hpow, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  unfold probExpect
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    calc (2 : ℝ≥0∞) * dyadicL n μ (fun x => g x / 2)
        ≤ (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) :=
          mul_le_mul_right (dyadicL_mono_step n μ hg2) 2
      _ = dyadicL n μ g := hstep n
      _ ≤ ⨆ m, dyadicL m μ g := le_iSup (fun m => dyadicL m μ g) n
  · refine iSup_le fun n => ?_
    rw [← hstep n]
    exact le_iSup (fun m => (2 : ℝ≥0∞) * dyadicL m μ (fun x => g x / 2)) (n + 1)

lemma probExpect_div_two_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (d : ℕ) {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    ((2 ^ d : ℕ) : ℝ≥0∞) * probExpect μ (fun x => g x / ((2 ^ d : ℕ) : ℝ≥0∞)) = probExpect μ g := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
      refine ⟨fun x => ENNReal.div_le_of_le_mul (by
          calc g x ≤ 1 := hg.1 x
            _ ≤ 1 * 2 := by norm_num),
        fun c => ?_, fun c => ?_⟩
      · have : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
          ext x; simp only [Set.mem_setOf_eq]
          exact ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.1 _
      · have : {x | c < g x / 2} = {x | c * 2 < g x} := by
          ext x; simp only [Set.mem_setOf_eq]
          exact ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.2 _
    have hdiv : (fun x => g x / ((2 ^ (d + 1) : ℕ) : ℝ≥0∞)) =
        fun x => (g x / 2) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
      ext x
      rw [pow_succ', show ((2 : ℝ≥0∞)) = ((2 : ℕ) : ℝ≥0∞) from rfl,
        ennreal_div_div_nat (g x) (by norm_num) (pow_ne_zero d (by norm_num))]
    rw [hdiv, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ih hg2, probExpect_div_two μ hg]

lemma isUnitMeasurable_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} {K : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => f x / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun x => ENNReal.div_le_of_le_mul (by simpa using hle x), fun c => ?_, fun c => ?_⟩
  · have : {x | c ≤ f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} := by
      ext x; simp only [Set.mem_setOf_eq]
      exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm1 _
  · have : {x | c < f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} := by
      ext x; simp only [Set.mem_setOf_eq]
      exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm2 _

lemma isUnitMeasurable_min_one_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (K : ℕ)
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, fun c => ?_⟩
  · by_cases hc1 : c ≤ 1
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} := by
        ext x; simp only [Set.mem_setOf_eq, le_min_iff, hc1, true_and]
        exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm1 _
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (min_le_left _ _) (not_le.mp hc1)
      rw [this]; exact MeasurableSet.empty
  · by_cases hc1 : c < 1
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} := by
        ext x; simp only [Set.mem_setOf_eq, lt_min_iff, hc1, true_and]
        exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm2 _
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc1)
      rw [this]; exact MeasurableSet.empty

lemma ofReal_measurable_level_sets {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ ENNReal.ofReal (h x)}) ∧
    (∀ c : ℝ≥0∞, MeasurableSet {x | c < ENNReal.ofReal (h x)}) := by
  constructor
  · intro c
    by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hct : c = ⊤
      · subst hct
        have : {x | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (h x)} = ∅ := by
          ext x; simp [top_le_iff, ENNReal.ofReal_ne_top]
        rw [this]; exact MeasurableSet.empty
      · have heq : {x | c ≤ ENNReal.ofReal (h x)} = h ⁻¹' Set.Ici c.toReal := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro hle
            by_contra hlt; push_neg at hlt
            have := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hc0 hct)).mpr hlt
            rw [ENNReal.ofReal_toReal hct] at this
            exact not_lt_of_ge hle this
          · intro hge
            rw [← ENNReal.ofReal_toReal hct]
            exact ENNReal.ofReal_le_ofReal hge
        rw [heq]; exact hh (measurableSet_Ici_real c.toReal)
  · intro c
    by_cases hct : c = ⊤
    · subst hct; simp
    · have heq : {x | c < ENNReal.ofReal (h x)} = h ⁻¹' Set.Ioi c.toReal := by
        ext x; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hlt
          by_contra hle; push_neg at hle
          have := ENNReal.ofReal_le_ofReal hle
          rw [ENNReal.ofReal_toReal hct] at this
          exact not_le_of_gt hlt this
        · intro hgt
          have hpos : 0 < h x := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
          rw [← ENNReal.ofReal_toReal hct]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [heq]; exact hh (measurableSet_Ioi_real c.toReal)

/-- For a function bounded by `2^K₀`, `nnIntegral` collapses to a single `probExpect`. -/
lemma nnIntegral_eq_of_le_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} {K₀ : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    nnIntegral μ f = ((2 ^ K₀ : ℕ) : ℝ≥0∞) * probExpect μ (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) := by
  have hg0 : IsUnitMeasurable (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow hle hm1 hm2
  have hmin0 : (fun x => min 1 (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞))) = fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    ext x; exact min_eq_right (hg0.1 x)
  unfold nnIntegral
  apply le_antisymm
  · refine iSup_le fun K => ?_
    by_cases hK : K ≤ K₀
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      have hmK := isUnitMeasurable_min_one_div_two_pow K hm1 hm2
      have hpoint : ∀ x, min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) ≤
          f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
        intro x
        calc min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)
            ≤ (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) :=
              ENNReal.div_le_div_right (min_le_right _ _) _
          _ = f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
              rw [ennreal_div_div_nat (f x) (pow_ne_zero K (by norm_num)) (pow_ne_zero d (by norm_num)),
                ← pow_add]
      have hdiv_m : IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) :=
        isUnitMeasurable_div_two_pow (fun x => (hmK.1 x).trans (by exact_mod_cast Nat.one_le_two_pow))
          (fun c => hmK.2.1 c) (fun c => hmK.2.2 c)
      calc ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))
          = ((2 ^ K : ℕ) : ℝ≥0∞) * (((2 ^ d : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞))) := by
            rw [probExpect_div_two_pow μ d hmK]
        _ = ((2 ^ (K + d) : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) := by
            rw [← mul_assoc, ← Nat.cast_mul, ← pow_add]
        _ ≤ ((2 ^ (K + d) : ℕ) : ℝ≥0∞) * probExpect μ (fun x => f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞)) := by
            gcongr; exact probExpect_mono μ hdiv_m hg0 hpoint
    · push_neg at hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK.le
      have hminK : (fun x => min 1 (f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞))) =
          fun x => (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
        ext x
        have hle1 : f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞) ≤ 1 := by
          refine ENNReal.div_le_of_le_mul ?_
          rw [one_mul]
          exact (hle x).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right K₀ d))
        rw [min_eq_right hle1, pow_add,
          ennreal_div_div_nat (f x) (pow_ne_zero K₀ (by norm_num)) (pow_ne_zero d (by norm_num))]
      rw [hminK, pow_add, Nat.cast_mul, mul_assoc, probExpect_div_two_pow μ d hg0]
  · rw [← hmin0]
    exact le_iSup (fun K : ℕ => ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))) K₀

/-- Almost-everywhere agreement implies equal `probExpect`. -/
lemma probExpect_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    probExpect μ f = probExpect μ g := by
  have hL : ∀ n, dyadicL n μ f = dyadicL n μ g := by
    intro n
    unfold dyadicL
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    let A := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}
    let B := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x}
    have hAm : MeasurableSet A := hf.2.1 _
    have hBm : MeasurableSet B := hg.2.1 _
    have hAB : A ∩ S = B ∩ S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, A, B]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [← heq x h2], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [heq x h2], h2⟩
    have hsplitA : μ A = μ (A ∩ S) := by
      have hsp : A = (A ∩ S) ∪ (A ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hAm.inter hS) (hAm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (A ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hAm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc) (zero_le _)
      rw [h0, add_zero]
    have hsplitB : μ B = μ (B ∩ S) := by
      have hsp : B = (B ∩ S) ∪ (B ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hBm.inter hS) (hBm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (B ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hBm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc) (zero_le _)
      rw [h0, add_zero]
    rw [hsplitA, hsplitB, hAB]
  unfold probExpect; exact iSup_congr hL

lemma nnIntegral_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    nnIntegral μ f = nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_congr fun K => ?_
  congr 1
  exact probExpect_congr_ae μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) hS hSc fun x hx => by rw [heq x hx]

lemma nnIntegral_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    (hle : ∀ x, f x ≤ g x) :
    nnIntegral μ f ≤ nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_le fun K => le_trans ?_ (le_iSup _ K)
  gcongr
  exact probExpect_mono μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) fun x => min_le_min_left 1 (ENNReal.div_le_div_right (hle x) _)

lemma nnIntegral_zero {α : Type*} [MeasurableSpace α] (μ : ProbMeas α) :
    nnIntegral μ (fun _ => 0) = 0 := by
  rw [nnIntegral_eq_of_le_pow (K₀ := 0) μ (fun _ => zero_le _) (fun c => by by_cases h : c = 0 <;> simp [h])
    (fun c => by simp)]
  simp [probExpect_const μ 0 (zero_le 1)]

lemma nnIntegral_const_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (_hc : 0 ≤ c) :
    nnIntegral μ (fun _ => ENNReal.ofReal c) = ENNReal.ofReal c := by
  obtain ⟨K, hK⟩ := exists_nat_ge c
  have hle : c ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hle_e : ENNReal.ofReal c ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hle
  have hm := ofReal_measurable_level_sets (h := fun _ : α => c) measurable_const
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ (fun _ => hle_e) hm.1 hm.2]
  have hd_le : ENNReal.ofReal c / ((2 ^ K : ℕ) : ℝ≥0∞) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hle_e)
  rw [probExpect_const μ _ hd_le, mul_comm,
    ENNReal.div_mul_cancel (ennreal_two_pow_ne_zero K) (ennreal_two_pow_ne_top K)]

lemma nnIntegral_add_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (_hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_le : ∀ x, f x ≤ M) (hg_le : ∀ x, g x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (f x + g x)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
      nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * M)
  have h2K : 2 * M ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hmf := ofReal_measurable_level_sets hf
  have hmg := ofReal_measurable_level_sets hg
  have hmfg := ofReal_measurable_level_sets (measurable_add_real hf hg)
  have hfK : ∀ x, ENNReal.ofReal (f x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x])
  have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hg_le x])
  have hfgK : ∀ x, ENNReal.ofReal (f x + g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x, hg_le x])
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hfgK hmfg.1 hmfg.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hfK hmf.1 hmf.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2, ← mul_add]
  congr 1
  have hfun : (fun x => ENNReal.ofReal (f x + g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
      fun x => ENNReal.ofReal (f x) / ((2 ^ K : ℕ) : ℝ≥0∞) + ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_add (hf_nn x) (hg_nn x), ENNReal.add_div]
  rw [hfun]
  refine probExpect_add_of_le_one μ (isUnitMeasurable_div_two_pow hfK hmf.1 hmf.2)
    (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2) fun x => ?_
  rw [← ENNReal.add_div, ← ENNReal.ofReal_add (hf_nn x) (hg_nn x)]
  exact ENNReal.div_le_of_le_mul (by simpa using hfgK x)

lemma nnIntegral_finset_sum_ofReal {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hnn : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hbdd : ∀ i ∈ I, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f i x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (∑ i ∈ I, f i x)) =
      ∑ i ∈ I, nnIntegral μ (fun x => ENNReal.ofReal (f i x)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using nnIntegral_zero μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hms : Measurable (fun x => ∑ i ∈ s, f i x) :=
      measurable_finset_sum_real s f fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hnns : ∀ x, 0 ≤ ∑ i ∈ s, f i x := fun x =>
      Finset.sum_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi) x
    obtain ⟨Ma, hMa, hfa⟩ := hbdd a (Finset.mem_insert_self a s)
    have hMs : ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ x, ∑ i ∈ s, f i x ≤ Ms := by
      refine ⟨∑ i ∈ s, if h : i ∈ s then (hbdd i (Finset.mem_insert_of_mem h)).choose else 0,
        Finset.sum_nonneg fun i hi => by rw [dif_pos hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.1,
        fun x => Finset.sum_le_sum fun i hi => by
          rw [dif_pos hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.2 x⟩
    obtain ⟨Ms, hMs0, hfs⟩ := hMs
    rw [nnIntegral_add_ofReal μ (hm a (Finset.mem_insert_self a s)) hms (M := max Ma Ms)
      (le_max_of_le_left hMa) (hnn a (Finset.mem_insert_self a s)) hnns
      (fun x => (hfa x).trans (le_max_left _ _)) (fun x => (hfs x).trans (le_max_right _ _)),
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
         (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
         (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))]

lemma nnIntegral_const_mul_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) =
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
  -- First prove for dyadic rationals `m / 2^k`
  have hnat : ∀ m : ℕ, nnIntegral μ (fun x => ENNReal.ofReal ((m : ℝ) * f x)) =
      (m : ℝ≥0∞) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m
    induction m with
    | zero => simpa using nnIntegral_zero μ
    | succ m ih =>
      have heq : (fun x => ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * f x)) =
          fun x => ENNReal.ofReal ((m : ℝ) * f x + f x) := by
        ext x; congr 1; push_cast; ring
      rw [heq, nnIntegral_add_ofReal μ (measurable_const_mul_real (m : ℝ) hf) hf (M := ((m + 1 : ℕ) : ℝ) * M)
        (by positivity) (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x)) hf_nn
        (fun x => by
          have : (m : ℝ) * f x ≤ ((m + 1 : ℕ) : ℝ) * M := by
            exact mul_le_mul (by exact_mod_cast Nat.le_succ m) (hf_le x) (hf_nn x) (by positivity)
          exact this)
        (fun x => by
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [hf_le x]),
        ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hdiv2 : ∀ (k : ℕ) (g : α → ℝ) (_ : Measurable g) (Mg : ℝ) (_ : 0 ≤ Mg)
      (_ : ∀ x, 0 ≤ g x) (_ : ∀ x, g x ≤ Mg),
      nnIntegral μ (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ))) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
    intro k g hg Mg hMg hgnn hgle
    obtain ⟨K, hK⟩ := exists_nat_ge Mg
    have h2K : Mg ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hmg := ofReal_measurable_level_sets hg
    have hmgk := ofReal_measurable_level_sets (measurable_div_const_real ((2 ^ k : ℕ) : ℝ) hg)
    have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ((hgle x).trans h2K)
    have hgkK : ∀ x, ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact (div_le_self (hgnn x) hge1).trans ((hgle x).trans h2K)
    rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hgkK hmgk.1 hmgk.2,
        nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2]
    have hfun : (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
        fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞) := by
      ext x
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
        ENNReal.ofReal_natCast,
        ennreal_div_div_nat _ (pow_ne_zero k (by norm_num)) (pow_ne_zero K (by norm_num)),
        ennreal_div_div_nat _ (pow_ne_zero K (by norm_num)) (pow_ne_zero k (by norm_num)),
        Nat.mul_comm]
    rw [hfun]
    have hmul := probExpect_div_two_pow μ k (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2)
    have hnz := ennreal_two_pow_ne_zero k
    have hnt := ennreal_two_pow_ne_top k
    have hinv : probExpect μ (fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞)) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * probExpect μ (fun x => ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
      rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hnz hnt, one_mul]
    rw [hinv]; ring
  have hdyad : ∀ m k : ℕ,
      nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
      ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m k
    have hfun : (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
        fun x => ENNReal.ofReal (((m : ℝ) * f x) / ((2 ^ k : ℕ) : ℝ)) := by
      ext x; congr 1; ring
    rw [hfun, hdiv2 k (fun x => (m : ℝ) * f x) (measurable_const_mul_real (m : ℝ) hf) ((m : ℝ) * M) (by positivity)
      (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x))
      (fun x => mul_le_mul_of_nonneg_left (hf_le x) (Nat.cast_nonneg m)),
      hnat m, ← mul_assoc, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm ((m : ℝ≥0∞))]
  -- Sandwich `c` between dyadic rationals `m / 2^k ≤ c ≤ (m + 1) / 2^k`
  have hf_int_le : nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal M := by
    have hm1 := ofReal_measurable_level_sets hf
    have hm2 := ofReal_measurable_level_sets (h := fun _ : α => M) measurable_const
    exact (nnIntegral_mono μ hm1.1 hm1.2 hm2.1 hm2.2 fun x => ENNReal.ofReal_le_ofReal (hf_le x)).trans_eq
      (nnIntegral_const_ofReal μ hM)
  have happrox : ∀ ε : ℝ, 0 < ε →
      nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) ≤
        ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε ∧
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤
        nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ((M + 1) / ε)
    have h2k_gt : (M + 1) / ε < ((2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast Nat.lt_two_pow_self.le)
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hstep_lt : M / ((2 ^ k : ℕ) : ℝ) < ε := by
      have h1 : M + 1 < ((2 ^ k : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h2k_gt
      rw [div_lt_iff₀ h2k_pos]; linarith
    let m : ℕ := Nat.floor (c * ((2 ^ k : ℕ) : ℝ))
    have hlo : (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ c := by
      rw [div_le_iff₀ h2k_pos]; exact Nat.floor_le (mul_nonneg hc h2k_pos.le)
    have hhi : c ≤ ((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2k_pos, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (c * ((2 ^ k : ℕ) : ℝ))).le
    have hcf_m := ofReal_measurable_level_sets (measurable_const_mul_real c hf)
    have hlo_m := ofReal_measurable_level_sets (measurable_const_mul_real ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) hf)
    have hhi_m := ofReal_measurable_level_sets (measurable_const_mul_real (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) hf)
    have hdiff_r : (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) = (m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · calc nnIntegral μ (fun x => ENNReal.ofReal (c * f x))
          ≤ nnIntegral μ (fun x => ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) :=
            nnIntegral_mono μ hcf_m.1 hcf_m.2 hhi_m.1 hhi_m.2 fun x =>
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hhi (hf_nn x))
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) :=
            hdyad (m + 1) k
        _ ≤ ENNReal.ofReal (c + 1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add hc (by positivity), add_mul]
        _ ≤ ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε := by
            refine add_le_add_right ?_ _
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M := mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
    · calc ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x))
          ≤ ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
        _ = nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [hdyad m k]
        _ ≤ nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
            refine add_le_add
              (nnIntegral_mono μ hlo_m.1 hlo_m.2 hcf_m.1 hcf_m.2 fun x =>
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlo (hf_nn x))) ?_
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M := mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).2

lemma nnIntegral_iSup_of_monotone_bounded {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} {K₀ : ℕ}
    (hle : ∀ n x, f n x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    (hm1 : ∀ n c, MeasurableSet {x | c ≤ f n x})
    (hm2 : ∀ n c, MeasurableSet {x | c < f n x})
    (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    nnIntegral μ (fun x => ⨆ n, f n x) = ⨆ n, nnIntegral μ (f n) := by
  have hsup_le : ∀ x, (⨆ n, f n x) ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x => iSup_le fun n => hle n x
  have hsup_m1 : ∀ c, MeasurableSet {x | c ≤ ⨆ n, f n x} := fun c => by
    have hdiv := (IsUnitMeasurable.iSup (fun n => isUnitMeasurable_div_two_pow (hle n) (hm1 n) (hm2 n))).2.1
      (c / ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    have hnz := ennreal_two_pow_ne_zero K₀
    have hnt := ennreal_two_pow_ne_top K₀
    have heq : {x | c / ((2 ^ K₀ : ℕ) : ℝ≥0∞) ≤ ⨆ n, f n x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)} =
        {x | c ≤ ⨆ n, f n x} := by
      ext x; simp only [Set.mem_setOf_eq]
      rw [← ENNReal.iSup_div]
      constructor
      · intro h
        have := mul_le_mul_left h ((2 ^ K₀ : ℕ) : ℝ≥0∞)
        rwa [ENNReal.div_mul_cancel hnz hnt, ENNReal.div_mul_cancel hnz hnt] at this
      · intro h; exact ENNReal.div_le_div_right h _
    rwa [← heq]
  have hsup_m2 : ∀ c, MeasurableSet {x | c < ⨆ n, f n x} := fun c => by
    have heq : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by ext x; simp [lt_iSup_iff]
    rw [heq]; exact MeasurableSet.iUnion fun n => hm2 n c
  rw [nnIntegral_eq_of_le_pow (K₀ := K₀) μ hsup_le hsup_m1 hsup_m2]
  have hdiv_sup : (fun x => (⨆ n, f n x) / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) =
      fun x => ⨆ n, f n x / ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    ext x; exact ENNReal.iSup_div _ _
  rw [hdiv_sup,
    probExpect_iSup_of_monotone μ (fun n => isUnitMeasurable_div_two_pow (hle n) (hm1 n) (hm2 n))
      (fun n x => ENNReal.div_le_div_right (hmono n x) _),
    ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  exact (nnIntegral_eq_of_le_pow (K₀ := K₀) μ (hle n) (hm1 n) (hm2 n)).symm

lemma nnIntegral_prod_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β)
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf_le : ∀ x, f x ≤ Mf) (hg_le : ∀ y, g y ≤ Mg) :
    nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (f p.1 * g p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) *
      nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
  obtain ⟨Kf, hKf⟩ := exists_nat_ge Mf
  obtain ⟨Kg, hKg⟩ := exists_nat_ge Mg
  have h2Kf : Mf ≤ ((2 ^ Kf : ℕ) : ℝ) := hKf.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have h2Kg : Mg ≤ ((2 ^ Kg : ℕ) : ℝ) := hKg.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hmf := ofReal_measurable_level_sets hf
  have hmg := ofReal_measurable_level_sets hg
  have hmfg := ofReal_measurable_level_sets (measurable_mul_real (hf.comp measurable_fst) (hg.comp measurable_snd))
  have hfgK : ∀ p : α × β, ENNReal.ofReal (f p.1 * g p.2) ≤ ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞) := by
    intro p
    rw [← ENNReal.ofReal_natCast, pow_add, Nat.cast_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul ((hf_le p.1).trans h2Kf) ((hg_le p.2).trans h2Kg)
      (hg_nn p.2) (by positivity))
  rw [nnIntegral_eq_of_le_pow (K₀ := Kf + Kg) (prodProb μ ν) hfgK hmfg.1 hmfg.2]
  have hprod_m : IsUnitMeasurable (fun p : α × β => ENNReal.ofReal (f p.1 * g p.2) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow hfgK hmfg.1 hmfg.2
  rw [probExpect_prodProb μ ν hprod_m]
  have hinner : ∀ x : α,
      ((2 ^ Kg : ℕ) : ℝ≥0∞) *
        probExpect ν (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
      (ENNReal.ofReal (f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞)) * nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
    intro x
    have hfun : (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
        fun y => ENNReal.ofReal ((f x / ((2 ^ Kf : ℕ) : ℝ)) * g y) / ((2 ^ Kg : ℕ) : ℝ≥0∞) := by
      ext y
      rw [pow_add, ← ennreal_div_div_nat _ (pow_ne_zero Kf (by norm_num)) (pow_ne_zero Kg (by norm_num)),
        show (f x / ((2 ^ Kf : ℕ) : ℝ)) * g y = (f x * g y) / ((2 ^ Kf : ℕ) : ℝ) by ring,
        ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kf : ℕ) : ℝ)),
        ENNReal.ofReal_natCast]
    have hle_y : ∀ y, ENNReal.ofReal ((f x / ((2 ^ Kf : ℕ) : ℝ)) * g y) ≤ ((2 ^ Kg : ℕ) : ℝ≥0∞) := by
      intro y
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfx1 : f x / ((2 ^ Kf : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact (hf_le x).trans h2Kf
      calc (f x / ((2 ^ Kf : ℕ) : ℝ)) * g y ≤ 1 * Mg :=
            mul_le_mul hfx1 (hg_le y) (hg_nn y) zero_le_one
        _ ≤ ((2 ^ Kg : ℕ) : ℝ) := by linarith
    have hmy := ofReal_measurable_level_sets (measurable_const_mul_real (f x / ((2 ^ Kf : ℕ) : ℝ)) hg)
    rw [hfun, ← nnIntegral_eq_of_le_pow (K₀ := Kg) ν hle_y hmy.1 hmy.2,
      nnIntegral_const_mul_ofReal ν (div_nonneg (hf_nn x) (by positivity)) hg hMg hg_nn hg_le,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kf : ℕ) : ℝ)),
      ENNReal.ofReal_natCast]
  have houter_f : ∀ x : α,
      probExpect ν (fun y => ENNReal.ofReal (f x * g y) / ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞)) =
      ENNReal.ofReal (((nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal / ((2 ^ Kg : ℕ) : ℝ)) * f x) /
        ((2 ^ Kf : ℕ) : ℝ≥0∞) := by
    intro x
    have hg_le_M : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≤ ENNReal.ofReal Mg := by
      have hmC := ofReal_measurable_level_sets (h := fun _ : β => Mg) measurable_const
      exact (nnIntegral_mono ν hmg.1 hmg.2 hmC.1 hmC.2 fun y => ENNReal.ofReal_le_ofReal (hg_le y)).trans_eq
        (nnIntegral_const_ofReal ν hMg)
    have hg_ne_top : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_le_M
    have hnz := ennreal_two_pow_ne_zero Kg
    have hnt := ennreal_two_pow_ne_top Kg
    have h1 := congrArg (fun z => ((2 ^ Kg : ℕ) : ℝ≥0∞)⁻¹ * z) (hinner x)
    dsimp only at h1
    rw [← mul_assoc, ENNReal.inv_mul_cancel hnz hnt, one_mul] at h1
    rw [h1]
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kg : ℕ) : ℝ)),
      ENNReal.ofReal_toReal hg_ne_top, ENNReal.ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  simp_rw [houter_f]
  have hg_le_M : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≤ ENNReal.ofReal Mg := by
    have hmC := ofReal_measurable_level_sets (h := fun _ : β => Mg) measurable_const
    exact (nnIntegral_mono ν hmg.1 hmg.2 hmC.1 hmC.2 fun y => ENNReal.ofReal_le_ofReal (hg_le y)).trans_eq
      (nnIntegral_const_ofReal ν hMg)
  have hg_ne_top : nnIntegral ν (fun y => ENNReal.ofReal (g y)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_le_M
  let c : ℝ := (nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal / ((2 ^ Kg : ℕ) : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hc_le1 : c ≤ 1 := by
    have hto : (nnIntegral ν (fun y => ENNReal.ofReal (g y))).toReal ≤ Mg := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_le_M
      rwa [ENNReal.toReal_ofReal hMg] at this
    rw [div_le_one (by positivity)]; exact hto.trans h2Kg
  have hcf_le : ∀ x, ENNReal.ofReal (c * f x) ≤ ((2 ^ Kf : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by
      calc c * f x ≤ 1 * Mf := mul_le_mul hc_le1 (hf_le x) (hf_nn x) zero_le_one
        _ ≤ ((2 ^ Kf : ℕ) : ℝ) := by linarith)
  have hmc := ofReal_measurable_level_sets (measurable_const_mul_real c hf)
  calc ((2 ^ (Kf + Kg) : ℕ) : ℝ≥0∞) *
        probExpect μ (fun x => ENNReal.ofReal (c * f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞))
      = ((2 ^ Kg : ℕ) : ℝ≥0∞) * (((2 ^ Kf : ℕ) : ℝ≥0∞) *
          probExpect μ (fun x => ENNReal.ofReal (c * f x) / ((2 ^ Kf : ℕ) : ℝ≥0∞))) := by
        rw [pow_add, Nat.cast_mul]; ring
    _ = ((2 ^ Kg : ℕ) : ℝ≥0∞) * nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) := by
        rw [← nnIntegral_eq_of_le_pow (K₀ := Kf) μ hcf_le hmc.1 hmc.2]
    _ = ((2 ^ Kg : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x))) := by
        rw [nnIntegral_const_mul_ofReal μ hc_nn hf hMf hf_nn hf_le]
    _ = nnIntegral μ (fun x => ENNReal.ofReal (f x)) * nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
        rw [show ENNReal.ofReal c = nnIntegral ν (fun y => ENNReal.ofReal (g y)) / ((2 ^ Kg : ℕ) : ℝ≥0∞) by
          rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ Kg : ℕ) : ℝ)),
            ENNReal.ofReal_toReal hg_ne_top, ENNReal.ofReal_natCast]]
        rw [← mul_assoc, mul_comm ((2 ^ Kg : ℕ) : ℝ≥0∞),
          ENNReal.div_mul_cancel (ennreal_two_pow_ne_zero Kg) (ennreal_two_pow_ne_top Kg), mul_comm]

lemma nnIntegral_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (e : α → β) (he : Measurable e) (f : β → ℝ≥0∞) :
    nnIntegral (μ.map e he) f = nnIntegral μ (fun x => f (e x)) := rfl

lemma unif01_Ico01_compl : unif01 (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Ioo (0 : ℝ) 1)ᶜ :=
    Set.compl_subset_compl.mpr Set.Ioo_subset_Ico_self
  have h01 : unif01 (Set.Ioo (0 : ℝ) 1) = 1 := by simpa using unif01_Ioo 0 1
  have hcompl : unif01 (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unif01.compl_eq (measurableSet_Ioo_real 0 1), h01, tsub_self]
  exact le_antisymm ((unif01.mono (measurableSet_Ico_real 0 1).compl
    (measurableSet_Ioo_real 0 1).compl hsub).trans_eq hcompl) (zero_le _)

lemma unif01_Icc01_compl : unif01 (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Icc (0 : ℝ) 1)ᶜ ⊆ (Set.Ico (0 : ℝ) 1)ᶜ :=
    Set.compl_subset_compl.mpr Set.Ico_subset_Icc_self
  exact le_antisymm ((unif01.mono (measurableSet_Icc_real 0 1).compl
    (measurableSet_Ico_real 0 1).compl hsub).trans_eq unif01_Ico01_compl) (zero_le _)

attribute [irreducible] unif01 shiftMeasure cantorProb expReal logReal



/-! ## Section 1: Elementary Euclidean Vector and Matrix Norms -/

/-- Squared Euclidean ℓ₂ norm on `Fin k → ℝ`. -/
def l2NormSq {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, (v i) ^ 2

/-- Euclidean ℓ₂ norm on `Fin k → ℝ`. -/
noncomputable def l2Norm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  Real.sqrt (l2NormSq v)

lemma l2NormSq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2NormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma l2Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {k : ℕ} (v : Fin k → ℝ) : (l2Norm v) ^ 2 = l2NormSq v :=
  Real.sq_sqrt (l2NormSq_nonneg v)

lemma l2NormSq_zero {k : ℕ} : l2NormSq (0 : Fin k → ℝ) = 0 := by
  simp [l2NormSq]

lemma l2Norm_zero {k : ℕ} : l2Norm (0 : Fin k → ℝ) = 0 := by
  simp [l2Norm, l2NormSq_zero]

lemma l2NormSq_eq_zero {k : ℕ} {v : Fin k → ℝ} : l2NormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hle : (v i) ^ 2 ≤ l2NormSq v :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hsq : (v i) ^ 2 = 0 := le_antisymm (h ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact l2NormSq_zero

lemma l2Norm_eq_zero {k : ℕ} {v : Fin k → ℝ} : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg v), l2NormSq_eq_zero]

lemma l2NormSq_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  simp [l2NormSq, mul_pow, Finset.mul_sum]

lemma l2Norm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm]

lemma l2NormSq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    l2NormSq v = dotProduct v v := by
  simp [l2NormSq, dotProduct, sq]

lemma l2NormSq_add {k : ℕ} (u v : Fin k → ℝ) :
    l2NormSq (u + v) = l2NormSq u + 2 * dotProduct u v + l2NormSq v := by
  simp only [l2NormSq, dotProduct, Pi.add_apply]
  have h : ∀ i : Fin k, (u i + v i) ^ 2 = (u i) ^ 2 + 2 * (u i * v i) + (v i) ^ 2 := fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma dotProduct_le_l2Norm_mul {k : ℕ} (u v : Fin k → ℝ) :
    dotProduct u v ≤ l2Norm u * l2Norm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ l2NormSq u * l2NormSq v := by
    simpa [dotProduct, l2NormSq] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) u v)
  have hnonneg : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  have hsq : (dotProduct u v) ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq hnonneg

lemma abs_dotProduct_le_l2Norm_mul {k : ℕ} (u v : Fin k → ℝ) :
    |dotProduct u v| ≤ l2Norm u * l2Norm v := by
  rw [abs_le]
  constructor
  · have h := dotProduct_le_l2Norm_mul (-u) v
    have hn : l2Norm (-u) = l2Norm u := by
      simpa [neg_one_smul] using l2Norm_smul (-1) u
    rw [hn, neg_dotProduct] at h
    linarith
  · exact dotProduct_le_l2Norm_mul u v

lemma l2Norm_add_le {k : ℕ} (u v : Fin k → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  have hnonneg : 0 ≤ l2Norm u + l2Norm v := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  rw [l2NormSq_add, add_sq, l2Norm_sq, l2Norm_sq]
  linarith [dotProduct_le_l2Norm_mul u v]

lemma l2Norm_mulVec_orthonormal {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (a : Fin r → ℝ) :
    l2NormSq (U.mulVec a) = l2NormSq a := by
  rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

lemma l2Norm_mulVec_orthonormal' {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (a : Fin r → ℝ) :
    l2Norm (U.mulVec a) = l2Norm a := by
  rw [l2Norm, l2Norm, l2Norm_mulVec_orthonormal hU a]

lemma l2NormSq_transpose_mulVec_le {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (w : Fin d → ℝ) :
    l2NormSq (U.transpose.mulVec w) ≤ l2NormSq w := by
  set p := U.mulVec (U.transpose.mulVec w)
  set q := w - p
  have hw : w = p + q := by simp [q]
  have hpq : dotProduct p q = 0 := by
    have hUq : U.transpose.mulVec q = 0 := by
      simp only [q, p, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
    simp only [p]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUq, zero_dotProduct]
  have hp : l2NormSq p = l2NormSq (U.transpose.mulVec w) :=
    l2Norm_mulVec_orthonormal hU _
  have hsum : l2NormSq w = l2NormSq p + l2NormSq q := by
    conv_lhs => rw [hw]
    rw [l2NormSq_add, hpq]
    ring
  linarith [l2NormSq_nonneg q]

/-- Euclidean ℓ₂ → ℓ₂ operator norm of a square real matrix. -/
noncomputable def opNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  sSup { y : ℝ | ∃ v : Fin r → ℝ, l2Norm v ≤ 1 ∧ y = l2Norm (A.mulVec v) }

lemma opNorm_bddAbove {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    BddAbove { y : ℝ | ∃ v : Fin r → ℝ, l2Norm v ≤ 1 ∧ y = l2Norm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : Fin r, l2NormSq (fun j => A i j)), ?_⟩
  rintro y ⟨v, hv, rfl⟩
  apply Real.sqrt_le_sqrt
  calc l2NormSq (A.mulVec v)
      = ∑ i : Fin r, (dotProduct (fun j => A i j) v) ^ 2 := by
        simp [l2NormSq, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin r, (l2Norm (fun j => A i j) * l2Norm v) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := abs_dotProduct_le_l2Norm_mul (fun j => A i j) v
        have hsq : |dotProduct (fun j => A i j) v| ^ 2 ≤ (l2Norm (fun j => A i j) * l2Norm v) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
    _ ≤ ∑ i : Fin r, l2NormSq (fun j => A i j) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow, l2Norm_sq]
        have hv2 : (l2Norm v) ^ 2 ≤ 1 := by
          nlinarith [l2Norm_nonneg v]
        nlinarith [l2NormSq_nonneg (fun j => A i j)]

lemma opNorm_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ opNorm A := by
  refine le_csSup (opNorm_bddAbove A) ⟨0, ?_, ?_⟩
  · simp [l2Norm_zero]
  · simp [l2Norm_zero]

lemma l2Norm_mulVec_le_opNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    l2Norm (A.mulVec v) ≤ opNorm A * l2Norm v := by
  by_cases hv : l2Norm v = 0
  · have hv0 : v = 0 := l2Norm_eq_zero.mp hv
    simp [hv0, l2Norm_zero]
  · have hvpos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv)
    set w := (l2Norm v)⁻¹ • v
    have hw : l2Norm w ≤ 1 := by
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hv]
    have hmem : l2Norm (A.mulVec w) ≤ opNorm A :=
      le_csSup (opNorm_bddAbove A) ⟨w, hw, rfl⟩
    have hscale : l2Norm (A.mulVec w) = (l2Norm v)⁻¹ * l2Norm (A.mulVec v) := by
      rw [Matrix.mulVec_smul, l2Norm_smul, abs_of_pos (inv_pos.mpr hvpos)]
    rw [hscale] at hmem
    calc l2Norm (A.mulVec v)
        = l2Norm v * ((l2Norm v)⁻¹ * l2Norm (A.mulVec v)) := by field_simp [hv]
      _ ≤ l2Norm v * opNorm A := mul_le_mul_of_nonneg_left hmem (le_of_lt hvpos)
      _ = opNorm A * l2Norm v := mul_comm _ _

lemma opNorm_le_of_forall {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ v, l2Norm v ≤ 1 → l2Norm (A.mulVec v) ≤ C) : opNorm A ≤ C := by
  apply csSup_le
  · exact ⟨0, 0, by simp [l2Norm_zero], by simp [l2Norm_zero]⟩
  · rintro y ⟨v, hv, rfl⟩
    exact h v hv

lemma opNorm_transpose_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    opNorm A.transpose ≤ opNorm A := by
  apply opNorm_le_of_forall (opNorm_nonneg A)
  intro v hv
  set w := A.transpose.mulVec v
  by_cases hw : l2Norm w = 0
  · rw [hw]; exact opNorm_nonneg A
  · have hwpos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw)
    have h1 : (l2Norm w) ^ 2 = dotProduct w (A.transpose.mulVec v) := by
      rw [l2Norm_sq, l2NormSq_eq_dotProduct]
    have h2 : dotProduct w (A.transpose.mulVec v) = dotProduct (A.mulVec w) v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h3 : dotProduct (A.mulVec w) v ≤ l2Norm (A.mulVec w) * l2Norm v :=
      dotProduct_le_l2Norm_mul _ _
    have h4 : l2Norm (A.mulVec w) ≤ opNorm A * l2Norm w :=
      l2Norm_mulVec_le_opNorm A w
    have h5 : (l2Norm w) ^ 2 ≤ opNorm A * l2Norm w := by
      calc (l2Norm w) ^ 2
          = dotProduct (A.mulVec w) v := by rw [h1, h2]
        _ ≤ l2Norm (A.mulVec w) * l2Norm v := h3
        _ ≤ (opNorm A * l2Norm w) * 1 :=
            mul_le_mul h4 hv (l2Norm_nonneg v) (mul_nonneg (opNorm_nonneg A) (l2Norm_nonneg w))
        _ = opNorm A * l2Norm w := mul_one _
    nlinarith

lemma opNorm_transpose {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) :
    opNorm A.transpose = opNorm A :=
  le_antisymm (opNorm_transpose_le A) (by simpa using opNorm_transpose_le A.transpose)

/-! ## Section 2: Window Embeddings, Shift Matrices, Incoherence, and Model Structure -/

/-- Window insertion operator `P_t : ℝ^d → ℝ^n` inserting a length-`d` vector at start `t`. -/
def windowInsert {n d : ℕ} (_hdn : d ≤ n) (t : Fin (n - d + 1)) (v : Fin d → ℝ) : Fin n → ℝ :=
  fun i => if h : t.1 ≤ i.1 ∧ i.1 < t.1 + d then v ⟨i.1 - t.1, by omega⟩ else 0

/-- Window extraction operator `P_tᵀ : ℝ^n → ℝ^d` extracting coordinates `t, ..., t + d - 1`. -/
def windowExtract {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1)) (y : Fin n → ℝ) : Fin d → ℝ :=
  fun l => y ⟨t.1 + l.1, by have := t.2; have := l.2; omega⟩

/-- Lag-`s` upper shift matrix `(T_s)_{i, l} = 1_{l = i + s}` on `ℝ^d`. -/
def shiftMatrix (d s : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i l => if l.1 = i.1 + s then 1 else 0

lemma shiftMatrix_mulVec {d s : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (shiftMatrix d s).mulVec v i = if h : i.1 + s < d then v ⟨i.1 + s, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftMatrix]
  by_cases h : i.1 + s < d
  · rw [dif_pos h, Finset.sum_eq_single ⟨i.1 + s, h⟩]
    · simp
    · intro l _ hne
      have hne' : l.1 ≠ i.1 + s := fun heq => hne (Fin.ext heq)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : l.1 ≠ i.1 + s := by omega
    simp [hne]

lemma shiftMatrix_transpose_mulVec {d s : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (shiftMatrix d s).transpose.mulVec v i = if h : s ≤ i.1 then v ⟨i.1 - s, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shiftMatrix]
  by_cases h : s ≤ i.1
  · rw [dif_pos h, Finset.sum_eq_single ⟨i.1 - s, by omega⟩]
    · have heq : i.1 = i.1 - s + s := by omega
      rw [if_pos heq, one_mul]
    · intro l _ hne
      have hne' : i.1 ≠ l.1 + s := by
        intro heq
        apply hne
        have := l.2; have := i.2
        exact Fin.ext (by dsimp only; omega)
      rw [if_neg hne', zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : i.1 ≠ l.1 + s := by omega
    rw [if_neg hne, zero_mul]

lemma l2NormSq_shiftMatrix_mulVec_le {d s : ℕ} (v : Fin d → ℝ) :
    l2NormSq ((shiftMatrix d s).mulVec v) ≤ l2NormSq v := by
  simp only [l2NormSq, shiftMatrix_mulVec]
  let f : Fin d → Fin d := fun i => if h : i.1 + s < d then ⟨i.1 + s, h⟩ else i
  calc ∑ i : Fin d, (if h : i.1 + s < d then v ⟨i.1 + s, h⟩ else 0) ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 + s < d), (v (f i)) ^ 2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i.1 + s < d
        · dsimp only [f]; rw [dif_pos h, if_pos h, dif_pos h]
        · rw [dif_neg h, if_neg h]; norm_num
    _ = ∑ j ∈ (Finset.univ.filter (fun i : Fin d => i.1 + s < d)).image f, (v j) ^ 2 := by
        symm
        apply Finset.sum_image
        intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        simp only [f, dif_pos hi₁, dif_pos hi₂, Fin.mk.injEq] at heq
        exact Fin.ext (by omega)
    _ ≤ ∑ j : Fin d, (v j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

lemma opNorm_shift_le_one {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.transpose * U = 1) (s : ℕ) :
    opNorm (U.transpose * shiftMatrix d s * U) ≤ 1 := by
  apply opNorm_le_of_forall zero_le_one
  intro v hv
  calc l2Norm ((U.transpose * shiftMatrix d s * U).mulVec v)
      = l2Norm (U.transpose.mulVec ((shiftMatrix d s).mulVec (U.mulVec v))) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ ≤ l2Norm ((shiftMatrix d s).mulVec (U.mulVec v)) :=
        Real.sqrt_le_sqrt (l2NormSq_transpose_mulVec_le hU _)
    _ ≤ l2Norm (U.mulVec v) :=
        Real.sqrt_le_sqrt (l2NormSq_shiftMatrix_mulVec_le _)
    _ = l2Norm v := l2Norm_mulVec_orthonormal' hU v
    _ ≤ 1 := hv

/-- Single-object shift-incoherence parameter `γ₁(U) = max_{1 ≤ s ≤ d-1} ‖Uᵀ T_s U‖_op`. -/
noncomputable def singleShiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  if h : (Finset.Ico 1 d).Nonempty then
    (Finset.Ico 1 d).sup' h (fun s => opNorm (U.transpose * shiftMatrix d s * U))
  else 0

/-- Pairs of positive lags `(s₁, s₂) ∈ {1, ..., d-1}²` with `s₁ + s₂ ≥ s_min`. -/
def twoShiftSet (d s_min : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 d) ×ˢ (Finset.Ico 1 d)).filter (fun p => s_min ≤ p.1 + p.2)

/-- Two-object shift-incoherence parameter `γ(U, s_min)`. -/
noncomputable def shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s_min : ℕ) : ℝ :=
  max (singleShiftIncoherence U)
    (if h : (twoShiftSet d s_min).Nonempty then
      (twoShiftSet d s_min).sup' h (fun p =>
        opNorm (U.transpose * shiftMatrix d p.1 * U) +
        opNorm (U.transpose * shiftMatrix d p.2 * U))
    else 0)

lemma singleShiftIncoherence_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    0 ≤ singleShiftIncoherence U := by
  unfold singleShiftIncoherence
  split_ifs with h
  · obtain ⟨s, hs⟩ := h
    exact (opNorm_nonneg _).trans (Finset.le_sup' (fun s => opNorm (U.transpose * shiftMatrix d s * U)) hs)
  · exact le_rfl

lemma shiftIncoherence_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s_min : ℕ) :
    0 ≤ shiftIncoherence U s_min :=
  le_trans (singleShiftIncoherence_nonneg U) (le_max_left _ _)

lemma opNorm_le_singleShiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsd : s < d) :
    opNorm (U.transpose * shiftMatrix d s * U) ≤ singleShiftIncoherence U := by
  have hmem : s ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨hs1, hsd⟩
  have hne : (Finset.Ico 1 d).Nonempty := ⟨s, hmem⟩
  unfold singleShiftIncoherence
  rw [dif_pos hne]
  exact Finset.le_sup' (fun s => opNorm (U.transpose * shiftMatrix d s * U)) hmem

lemma singleShiftIncoherence_le_shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s_min : ℕ) :
    singleShiftIncoherence U ≤ shiftIncoherence U s_min :=
  le_max_left _ _

lemma add_opNorm_le_shiftIncoherence {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) {s_min s₁ s₂ : ℕ}
    (hs1 : 1 ≤ s₁) (hs1d : s₁ < d) (hs2 : 1 ≤ s₂) (hs2d : s₂ < d) (hsum : s_min ≤ s₁ + s₂) :
    opNorm (U.transpose * shiftMatrix d s₁ * U) + opNorm (U.transpose * shiftMatrix d s₂ * U) ≤
      shiftIncoherence U s_min := by
  have hmem : (s₁, s₂) ∈ twoShiftSet d s_min := by
    simp only [twoShiftSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨hs1, hs1d⟩, ⟨hs2, hs2d⟩⟩, hsum⟩
  have hne : (twoShiftSet d s_min).Nonempty := ⟨(s₁, s₂), hmem⟩
  unfold shiftIncoherence
  refine le_trans ?_ (le_max_right _ _)
  rw [dif_pos hne]
  exact Finset.le_sup' (fun p : ℕ × ℕ =>
    opNorm (U.transpose * shiftMatrix d p.1 * U) + opNorm (U.transpose * shiftMatrix d p.2 * U)) hmem

/-- Calibration mode: exact score block-max (Mode A, Eq. 11) or coordinate-max surrogate (Mode B, Eq. 5). -/
inductive CalibrationMode
  | scoreMax
  | coordMax
  deriving DecidableEq

/-- Complete discrete 1D linear-subspace object detection model parameters. -/
structure LinearSubspaceModel (n d r K : ℕ) where
  hr : 1 ≤ r
  hrd : r ≤ d
  hdn : d ≤ n
  σ : ℝ
  hσ : 0 < σ
  α : ℝ
  hα0 : 0 < α
  hα1 : α < 1
  U : Matrix (Fin d) (Fin r) ℝ
  hU : U.transpose * U = 1
  s_min : ℕ
  hs_min : d ≤ s_min
  τ : Fin K → Fin (n - d + 1)
  hsep : ∀ j l, j ≠ l → s_min ≤ Int.natAbs ((τ j : ℤ) - (τ l : ℤ))
  a : Fin K → (Fin r → ℝ)
  μ_min : ℝ
  hμ_min : 0 < μ_min
  ha : ∀ j, μ_min ≤ l2Norm (a j)
  hγ : shiftIncoherence U s_min < 1

lemma LinearSubspaceModel.hd {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : 1 ≤ d :=
  le_trans M.hr M.hrd

lemma LinearSubspaceModel.τ_injective {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    Function.Injective M.τ := by
  intro j l hjl
  by_contra hne
  have hsep := M.hsep j l hne
  rw [hjl] at hsep
  simp only [sub_self, Int.natAbs_zero] at hsep
  have hd := M.hd
  have hs := M.hs_min
  omega

/-- Clean noiseless signal `x = ∑_j P_{τ_j} (U a_j)`. -/
def cleanSignal {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Fin n → ℝ :=
  fun i => ∑ j : Fin K, windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)) i

/-- Observed noisy signal `Y = x + ε`. -/
def observedSignal {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : Fin n → ℝ) : Fin n → ℝ :=
  cleanSignal M + ε

/-- Projected subspace vector `z_y(t) = Uᵀ P_tᵀ y ∈ ℝ^r`. -/
def projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) (y : Fin n → ℝ) : Fin r → ℝ :=
  U.transpose.mulVec (windowExtract hdn t y)

/-- Subspace score map `S^y(t) = ‖Uᵀ P_tᵀ y‖₂²`. -/
def scoreMap {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (y : Fin n → ℝ) (t : Fin (n - d + 1)) : ℝ :=
  l2NormSq (projectedVec U hdn t y)

/-- True support set `T* = {τ_1, ..., τ_K}`. -/
def trueSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  Finset.univ.image M.τ

lemma trueSet_card {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (trueSet M).card = K := by
  unfold trueSet
  rw [Finset.card_image_of_injective _ M.τ_injective, Finset.card_fin]

/-! ## Section 3: Lemma 0 (Block Arithmetic & Partition) -/

/-- Exact block count `M_n = ⌈(n - d + 1)/d⌉ = ⌊n/d⌋`. -/
def blockCount (n d : ℕ) : ℕ := n / d

lemma blockCount_pos {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : 1 ≤ blockCount n d :=
  Nat.div_pos hdn hd

lemma blockCount_eq_div_ceil {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    blockCount n d = ((n - d + 1) + d - 1) / d := by
  unfold blockCount
  have : (n - d + 1) + d - 1 = n := by omega
  rw [this]

lemma blockCount_mul_le {n d : ℕ} : d * blockCount n d ≤ n := by
  unfold blockCount
  exact Nat.mul_div_le n d

lemma le_blockCount_mul {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    n - d + 1 ≤ d * blockCount n d := by
  unfold blockCount
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  omega

lemma le_blockCount_pad {n d : ℕ} (hd : 1 ≤ d) :
    n ≤ blockCount n d * d + d - 1 := by
  unfold blockCount
  have hmod := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  have hmul : d * (n / d) = (n / d) * d := Nat.mul_comm d (n / d)
  omega

/-- Contiguous block `B_j = {t ∈ {0, ..., m-1} | ⌊t/d⌋ = j}` of length at most `d`. -/
def blockSet (n d : ℕ) (j : Fin (blockCount n d)) : Finset (Fin (n - d + 1)) :=
  Finset.univ.filter (fun t => t.1 / d = j.1)

lemma mem_blockSet_iff {n d : ℕ} {j : Fin (blockCount n d)} {t : Fin (n - d + 1)} :
    t ∈ blockSet n d j ↔ t.1 / d = j.1 := by
  simp [blockSet]

lemma blockSet_div_lt {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (t : Fin (n - d + 1)) :
    t.1 / d < blockCount n d := by
  unfold blockCount
  have ht : t.1 ≤ n - d := by have := t.2; omega
  have hlt : t.1 < d * (n / d) := lt_of_le_of_lt ht (by
    have hmod := Nat.div_add_mod n d
    have hmlt := Nat.mod_lt n hd
    omega)
  exact Nat.div_lt_of_lt_mul hlt

lemma blockSet_nonempty {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (j : Fin (blockCount n d)) :
    (blockSet n d j).Nonempty := by
  have hj : j.1 < n / d := j.2
  have hle : j.1 * d ≤ n - d := by
    have hmul : (j.1 + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hj
    have hdiv : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have : (j.1 + 1) * d = j.1 * d + d := by ring
    omega
  refine ⟨⟨j.1 * d, by omega⟩, ?_⟩
  rw [mem_blockSet_iff]
  exact Nat.mul_div_cancel j.1 hd

lemma blockSet_disjoint {n d : ℕ} {j₁ j₂ : Fin (blockCount n d)} (hne : j₁ ≠ j₂) :
    Disjoint (blockSet n d j₁) (blockSet n d j₂) := by
  rw [Finset.disjoint_left]
  intro t h1 h2
  rw [mem_blockSet_iff] at h1 h2
  exact hne (Fin.ext (h1.symm.trans h2))

lemma blockSet_dist_lt {n d : ℕ} (hd : 1 ≤ d) {j : Fin (blockCount n d)}
    {t₁ t₂ : Fin (n - d + 1)} (h1 : t₁ ∈ blockSet n d j) (h2 : t₂ ∈ blockSet n d j) :
    Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) < d := by
  rw [mem_blockSet_iff] at h1 h2
  have hm1 := Nat.div_add_mod t₁.1 d
  have hm2 := Nat.div_add_mod t₂.1 d
  have hr1 := Nat.mod_lt t₁.1 hd
  have hr2 := Nat.mod_lt t₂.1 hd
  rw [h1] at hm1
  rw [h2] at hm2
  omega

/-- Lemma 0(4): Any `d`-separated subset hits each block at most once, hence has cardinality `≤ M_n`. -/
lemma separated_inter_blockSet_card_le_one {n d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin (n - d + 1))}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)))
    (j : Fin (blockCount n d)) :
    (S ∩ blockSet n d j).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t₁ h1 t₂ h2
  by_contra hne
  simp only [Finset.mem_inter] at h1 h2
  have hge := hsep t₁ h1.1 t₂ h2.1 hne
  have hlt := blockSet_dist_lt hd h1.2 h2.2
  omega

lemma separated_card_le_blockCount {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {S : Finset (Fin (n - d + 1))}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ))) :
    S.card ≤ blockCount n d := by
  have hpart : S = Finset.univ.biUnion (fun j : Fin (blockCount n d) => S ∩ blockSet n d j) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    constructor
    · intro ht
      exact ⟨⟨t.1 / d, blockSet_div_lt hd hdn t⟩, ht, by simp [mem_blockSet_iff]⟩
    · rintro ⟨_, ht, _⟩
      exact ht
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (blockCount n d)))
      (fun j => S ∩ blockSet n d j) := by
    intro j₁ _ j₂ _ hne
    exact (blockSet_disjoint hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card
      = (Finset.univ.biUnion (fun j : Fin (blockCount n d) => S ∩ blockSet n d j)).card := by
        conv_lhs => rw [hpart]
    _ = ∑ j : Fin (blockCount n d), (S ∩ blockSet n d j).card :=
        Finset.card_biUnion hdisj
    _ ≤ ∑ _j : Fin (blockCount n d), 1 :=
        Finset.sum_le_sum fun j _ => separated_inter_blockSet_card_le_one hd hsep j
    _ = blockCount n d := by simp

lemma LinearSubspaceModel.K_le_blockCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    K ≤ blockCount n d := by
  rw [← trueSet_card M]
  apply separated_card_le_blockCount M.hd M.hdn
  intro t₁ h1 t₂ h2 hne
  simp only [trueSet, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  obtain ⟨j₁, rfl⟩ := h1
  obtain ⟨j₂, rfl⟩ := h2
  have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
  exact le_trans M.hs_min (M.hsep j₁ j₂ hjne)

/-! ## Section 4: Concrete Greedy Peak Extraction -/

/-- Smallest-index maximizer of `s : Fin m → ℝ` over a nonempty subset `A`. -/
noncomputable def argmaxFin {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) : Fin m :=
  (A.filter (fun t => s t = A.sup' hA s)).min' (by
    obtain ⟨t, htA, htmax⟩ := Finset.exists_mem_eq_sup' hA s
    exact ⟨t, Finset.mem_filter.mpr ⟨htA, htmax.symm⟩⟩)

lemma argmaxFin_mem {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    argmaxFin s A hA ∈ A :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

lemma argmaxFin_eq_sup' {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) :
    s (argmaxFin s A hA) = A.sup' hA s := by
  unfold argmaxFin
  exact (Finset.mem_filter.mp (Finset.min'_mem (A.filter (fun t => s t = A.sup' hA s)) _)).2

lemma argmaxFin_ge {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty)
    {t : Fin m} (ht : t ∈ A) : s t ≤ s (argmaxFin s A hA) := by
  rw [argmaxFin_eq_sup' s A hA]
  exact Finset.le_sup' s ht

/-- Erase the `(2d - 1)`-neighborhood `{u | |u - t| ≤ d - 1}` from `A`. -/
def eraseNbhd {m : ℕ} (d : ℕ) (A : Finset (Fin m)) (t : Fin m) : Finset (Fin m) :=
  A.filter (fun u => d ≤ Int.natAbs ((u : ℤ) - (t : ℤ)))

lemma eraseNbhd_card_lt {m : ℕ} {d : ℕ} (hd : 1 ≤ d) {A : Finset (Fin m)} {t : Fin m}
    (ht : t ∈ A) : (eraseNbhd d A t).card < A.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : t ∈ eraseNbhd d A t := by rwa [heq]
  simp only [eraseNbhd, Finset.mem_filter, sub_self, Int.natAbs_zero] at hmem
  omega

/-- Iterative greedy peak extraction with erasure radius `d - 1`. -/
noncomputable def greedyPeaksAux {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    (A : Finset (Fin m)) : List (Fin m) :=
  if hA : A.Nonempty then
    let t := argmaxFin s A hA
    t :: greedyPeaksAux d hd s (eraseNbhd d A t)
  else []
termination_by A.card
decreasing_by
  exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)

/-- Full ordered sequence of greedy candidate peaks on `{0, ..., m - 1}`. -/
noncomputable def greedyPeaksList {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) : List (Fin m) :=
  greedyPeaksAux d hd s Finset.univ

lemma greedyPeaksAux_subset {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)) (t : Fin m), t ∈ greedyPeaksAux d hd s A → t ∈ A := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    intro t ht
    rw [greedyPeaksAux] at ht
    split_ifs at ht with hA
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | htail
      · exact argmaxFin_mem s A hA
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact Finset.filter_subset _ _ (ih _ hlt _ rfl t htail)
    · simp at ht

lemma greedyPeaksAux_pairwise_sep {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)),
      (greedyPeaksAux d hd s A).Pairwise (fun u v : Fin m => d ≤ Int.natAbs ((u : ℤ) - (v : ℤ))) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    rw [greedyPeaksAux]
    split_ifs with hA
    · rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, ?_⟩
      · have hv' := greedyPeaksAux_subset d hd s (eraseNbhd d A (argmaxFin s A hA)) v hv
        simp only [eraseNbhd, Finset.mem_filter] at hv'
        have hsym : Int.natAbs (((argmaxFin s A hA : Fin m) : ℤ) - (v : ℤ)) =
            Int.natAbs ((v : ℤ) - (argmaxFin s A hA : ℤ)) := by
          rw [← Int.natAbs_neg]; congr 1; ring
        rw [hsym]
        exact hv'.2
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact ih _ hlt _ rfl
    · exact List.Pairwise.nil

lemma greedyPeaksAux_pairwise_ge {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    ∀ (A : Finset (Fin m)),
      (greedyPeaksAux d hd s A).Pairwise (fun u v => s v ≤ s u) := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    rw [greedyPeaksAux]
    split_ifs with hA
    · rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, ?_⟩
      · have hv' := Finset.filter_subset _ _
          (greedyPeaksAux_subset d hd s (eraseNbhd d A (argmaxFin s A hA)) v hv)
        exact argmaxFin_ge s A hA hv'
      · have hlt : (eraseNbhd d A (argmaxFin s A hA)).card < k := by
          rw [← hcard]; exact eraseNbhd_card_lt hd (argmaxFin_mem s A hA)
        exact ih _ hlt _ rfl
    · exact List.Pairwise.nil

lemma greedyPeaksList_nodup {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ) :
    (greedyPeaksList d hd s).Nodup := by
  apply (greedyPeaksAux_pairwise_sep d hd s Finset.univ).imp
  intro u v hsep heq
  subst heq
  simp only [sub_self, Int.natAbs_zero] at hsep
  omega

lemma greedyPeaksList_separated {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    {t₁ t₂ : Fin m} (h1 : t₁ ∈ greedyPeaksList d hd s) (h2 : t₂ ∈ greedyPeaksList d hd s)
    (hne : t₁ ≠ t₂) : d ≤ Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) := by
  have hp := greedyPeaksAux_pairwise_sep d hd s Finset.univ
  have hrel := List.Pairwise.forall (fun a b h => by
    have : Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rwa [this]) hp
  exact hrel h1 h2 hne

lemma greedyPeaksList_length_pos {n d : ℕ} (hd : 1 ≤ d) (_hdn : d ≤ n) (s : Fin (n - d + 1) → ℝ) :
    1 ≤ (greedyPeaksList d hd s).length := by
  unfold greedyPeaksList
  rw [greedyPeaksAux]
  have hne : (Finset.univ : Finset (Fin (n - d + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [dif_pos hne]
  simp

lemma greedyPeaksList_length_le_blockCount {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (s : Fin (n - d + 1) → ℝ) :
    (greedyPeaksList d hd s).length ≤ blockCount n d := by
  rw [← List.toFinset_card_of_nodup (greedyPeaksList_nodup d hd s)]
  apply separated_card_le_blockCount hd hdn
  intro t₁ h1 t₂ h2 hne
  exact greedyPeaksList_separated d hd s (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2) hne

lemma greedyPeaksList_antitone {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    {i j : ℕ} (hi : i < (greedyPeaksList d hd s).length)
    (hj : j < (greedyPeaksList d hd s).length) (hij : i ≤ j) :
    s ((greedyPeaksList d hd s)[j]) ≤ s ((greedyPeaksList d hd s)[i]) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (greedyPeaksAux_pairwise_ge d hd s Finset.univ) i j hi hj hlt

/-! ## Section 5: Lemma 1 (Shift-Overlap Decomposition & 3-Event Localization Induction) -/

/-- Lemma 1(1): Exact shift-overlap identity for `P_tᵀ P_τ v`. -/
lemma windowExtract_windowInsert {n d : ℕ} (hdn : d ≤ n)
    (t τ : Fin (n - d + 1)) (v : Fin d → ℝ) :
    windowExtract hdn t (windowInsert hdn τ v) =
      if t = τ then v
      else if τ.1 < t.1 ∧ t.1 - τ.1 < d then (shiftMatrix d (t.1 - τ.1)).mulVec v
      else if t.1 < τ.1 ∧ τ.1 - t.1 < d then (shiftMatrix d (τ.1 - t.1)).transpose.mulVec v
      else 0 := by
  funext l
  by_cases h1 : t = τ
  · rw [if_pos h1]
    subst h1
    simp only [windowExtract, windowInsert]
    have hcond : t.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < t.1 + d := ⟨by omega, by have := l.2; omega⟩
    rw [dif_pos hcond]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · rw [if_neg h1]
    by_cases h2 : τ.1 < t.1 ∧ t.1 - τ.1 < d
    · rw [if_pos h2]
      simp only [windowExtract, windowInsert]
      rw [shiftMatrix_mulVec]
      by_cases hlt : l.1 + (t.1 - τ.1) < d
      · have hcond : τ.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < τ.1 + d := ⟨by omega, by omega⟩
        rw [dif_pos hcond, dif_pos hlt]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · have hcond : ¬(τ.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < τ.1 + d) := by omega
        rw [dif_neg hcond, dif_neg hlt]
    · rw [if_neg h2]
      by_cases h3 : t.1 < τ.1 ∧ τ.1 - t.1 < d
      · rw [if_pos h3]
        simp only [windowExtract, windowInsert]
        rw [shiftMatrix_transpose_mulVec]
        by_cases hle : τ.1 - t.1 ≤ l.1
        · have hcond : τ.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < τ.1 + d := ⟨by omega, by have := l.2; omega⟩
          rw [dif_pos hcond, dif_pos hle]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · have hcond : ¬(τ.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < τ.1 + d) := by omega
          rw [dif_neg hcond, dif_neg hle]
      · rw [if_neg h3]
        simp only [windowExtract, windowInsert]
        have hcond : ¬(τ.1 ≤ t.1 + l.1 ∧ t.1 + l.1 < τ.1 + d) := by
          have hne : t.1 ≠ τ.1 := fun h => h1 (Fin.ext h)
          have := l.2
          omega
        rw [dif_neg hcond]
        rfl

lemma projectedVec_add {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) (x y : Fin n → ℝ) :
    projectedVec U hdn t (x + y) = projectedVec U hdn t x + projectedVec U hdn t y := by
  unfold projectedVec windowExtract
  rw [← Matrix.mulVec_add]
  rfl

lemma projectedVec_cleanSignal_eq_sum {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (t : Fin (n - d + 1)) :
    projectedVec M.U M.hdn t (cleanSignal M) =
      ∑ j : Fin K, M.U.transpose.mulVec
        (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)))) := by
  funext i
  simp only [projectedVec, Matrix.mulVec, dotProduct, windowExtract, cleanSignal, Finset.sum_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Lemma 1(2a): At every true center `τ_j`, `z_x(τ_j) = a_j`. -/
lemma projectedVec_cleanSignal_center {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) :
    projectedVec M.U M.hdn (M.τ j) (cleanSignal M) = M.a j := by
  rw [projectedVec_cleanSignal_eq_sum, Finset.sum_eq_single j]
  · rw [windowExtract_windowInsert, if_pos rfl, Matrix.mulVec_mulVec, M.hU, Matrix.one_mulVec]
  · intro l _ hlj
    have hsep := le_trans M.hs_min (M.hsep j l (Ne.symm hlj))
    rw [windowExtract_windowInsert]
    have hne : M.τ j ≠ M.τ l := fun h => hlj (M.τ_injective h.symm)
    have h1 : ¬((M.τ l).1 < (M.τ j).1 ∧ (M.τ j).1 - (M.τ l).1 < d) := by omega
    have h2 : ¬((M.τ j).1 < (M.τ l).1 ∧ (M.τ l).1 - (M.τ j).1 < d) := by omega
    rw [if_neg hne, if_neg h1, if_neg h2, Matrix.mulVec_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- Lemma 1(3): When `K = 0` or `γ₁(U) = 0`, `z_x(t) = 0` for all `t ∉ T*`. -/
lemma projectedVec_cleanSignal_zero_of_no_leakage {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (h : K = 0 ∨ singleShiftIncoherence M.U = 0) {t : Fin (n - d + 1)} (ht : t ∉ trueSet M) :
    projectedVec M.U M.hdn t (cleanSignal M) = 0 := by
  rw [projectedVec_cleanSignal_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  rcases h with rfl | hγ1
  · exact Fin.elim0 j
  · have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, if_neg hne]
    split_ifs with hL hR
    · have hs1 : 1 ≤ t.1 - (M.τ j).1 := by omega
      have hsd : t.1 - (M.τ j).1 < d := hL.2
      have hop : opNorm (M.U.transpose * shiftMatrix d (t.1 - (M.τ j).1) * M.U) = 0 :=
        le_antisymm ((opNorm_le_singleShiftIncoherence M.U hs1 hsd).trans_eq hγ1) (opNorm_nonneg _)
      have hnorm : l2Norm (M.U.transpose.mulVec ((shiftMatrix d (t.1 - (M.τ j).1)).mulVec (M.U.mulVec (M.a j)))) = 0 := by
        have hle := l2Norm_mulVec_le_opNorm (M.U.transpose * shiftMatrix d (t.1 - (M.τ j).1) * M.U) (M.a j)
        rw [hop, zero_mul] at hle
        have heq : (M.U.transpose * shiftMatrix d (t.1 - (M.τ j).1) * M.U).mulVec (M.a j) =
            M.U.transpose.mulVec ((shiftMatrix d (t.1 - (M.τ j).1)).mulVec (M.U.mulVec (M.a j))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [heq] at hle
        exact le_antisymm hle (l2Norm_nonneg _)
      exact l2Norm_eq_zero.mp hnorm
    · have hs1 : 1 ≤ (M.τ j).1 - t.1 := by omega
      have hsd : (M.τ j).1 - t.1 < d := hR.2
      have hop : opNorm ((M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose) = 0 := by
        rw [opNorm_transpose]
        exact le_antisymm ((opNorm_le_singleShiftIncoherence M.U hs1 hsd).trans_eq hγ1) (opNorm_nonneg _)
      have htr : (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose =
          M.U.transpose * (shiftMatrix d ((M.τ j).1 - t.1)).transpose * M.U := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      have hnorm : l2Norm (M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).1 - t.1)).transpose.mulVec (M.U.mulVec (M.a j)))) = 0 := by
        have hle := l2Norm_mulVec_le_opNorm (M.U.transpose * (shiftMatrix d ((M.τ j).1 - t.1)).transpose * M.U) (M.a j)
        rw [← htr, hop, zero_mul] at hle
        have heq : (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose.mulVec (M.a j) =
            M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).1 - t.1)).transpose.mulVec (M.U.mulVec (M.a j))) := by
          rw [htr]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [heq] at hle
        exact le_antisymm hle (l2Norm_nonneg _)
      exact l2Norm_eq_zero.mp hnorm
    · exact Matrix.mulVec_zero _

/-- Sidelobe set `S_side = {t ∉ T* | ∃ j, 1 ≤ |t - τ_j| ≤ d - 1}`. -/
def sidelobeSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  (Finset.univ \ trueSet M).filter (fun t =>
    ∃ j : Fin K, 1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) ∧ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) < d)

/-- Pure-null set `S_null = (I \ T*) \ S_side`. -/
def pureNullSet {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Finset (Fin (n - d + 1)) :=
  (Finset.univ \ trueSet M) \ sidelobeSet M

lemma sidelobeSet_card_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (sidelobeSet M).card ≤ min (n - d + 1 - K) (2 * (d - 1) * K) := by
  rw [le_min_iff]
  constructor
  · calc (sidelobeSet M).card
        ≤ (Finset.univ \ trueSet M).card := Finset.card_filter_le _ _
      _ = (Finset.univ : Finset (Fin (n - d + 1))).card - (trueSet M).card := by
          rw [Finset.card_sdiff, Finset.inter_univ]
      _ = n - d + 1 - K := by rw [Finset.card_fin, trueSet_card]
  · let nbhd : Fin K → Finset (Fin (n - d + 1)) := fun j =>
      Finset.univ.filter (fun t =>
        1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) ∧ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) < d)
    have hsub : sidelobeSet M ⊆ Finset.univ.biUnion nbhd := by
      intro t ht
      simp only [sidelobeSet, Finset.mem_filter, Finset.mem_sdiff] at ht
      obtain ⟨j, hj⟩ := ht.2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hnbhd : ∀ j : Fin K, (nbhd j).card ≤ 2 * (d - 1) := by
      intro j
      let leftSet : Finset (Fin (n - d + 1)) :=
        Finset.univ.filter (fun t => (t.1 : ℕ) < (M.τ j).1 ∧ (M.τ j).1 - t.1 < d)
      let rightSet : Finset (Fin (n - d + 1)) :=
        Finset.univ.filter (fun t => (M.τ j).1 < t.1 ∧ t.1 - (M.τ j).1 < d)
      have hunion : nbhd j ⊆ leftSet ∪ rightSet := by
        intro t ht
        simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_union, leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hleft : leftSet.card ≤ d - 1 := by
        have hinj : Set.InjOn (fun t : Fin (n - d + 1) => (M.τ j).1 - t.1) leftSet := by
          intro t₁ h1 t₂ h2 heq
          dsimp only at heq
          simp only [leftSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Fin.ext (by omega)
        have himg : leftSet.image (fun t => (M.τ j).1 - t.1) ⊆ Finset.Ico 1 d := by
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ico.mpr ⟨by omega, ht.2⟩
        calc leftSet.card
            = (leftSet.image (fun t => (M.τ j).1 - t.1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico 1 d).card := Finset.card_le_card himg
          _ = d - 1 := Nat.card_Ico 1 d
      have hright : rightSet.card ≤ d - 1 := by
        have hinj : Set.InjOn (fun t : Fin (n - d + 1) => t.1 - (M.τ j).1) rightSet := by
          intro t₁ h1 t₂ h2 heq
          dsimp only at heq
          simp only [rightSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Fin.ext (by omega)
        have himg : rightSet.image (fun t => t.1 - (M.τ j).1) ⊆ Finset.Ico 1 d := by
          intro s hs
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
          simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact Finset.mem_Ico.mpr ⟨by omega, ht.2⟩
        calc rightSet.card
            = (rightSet.image (fun t => t.1 - (M.τ j).1)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Ico 1 d).card := Finset.card_le_card himg
          _ = d - 1 := Nat.card_Ico 1 d
      calc (nbhd j).card ≤ (leftSet ∪ rightSet).card := Finset.card_le_card hunion
        _ ≤ leftSet.card + rightSet.card := Finset.card_union_le _ _
        _ ≤ (d - 1) + (d - 1) := Nat.add_le_add hleft hright
        _ = 2 * (d - 1) := by ring
    calc (sidelobeSet M).card
        ≤ (Finset.univ.biUnion nbhd).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin K, (nbhd j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin K, 2 * (d - 1) := Finset.sum_le_sum fun j _ => hnbhd j
      _ = 2 * (d - 1) * K := by simp [mul_comm]

lemma sidelobe_pureNull_card_sum {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    (sidelobeSet M).card + (pureNullSet M).card = n - d + 1 - K := by
  have hsub : sidelobeSet M ⊆ Finset.univ \ trueSet M := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [add_comm] at hsum
  calc (sidelobeSet M).card + (pureNullSet M).card
      = (Finset.univ \ trueSet M).card := hsum
    _ = (Finset.univ : Finset (Fin (n - d + 1))).card - (trueSet M).card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
    _ = n - d + 1 - K := by rw [Finset.card_fin, trueSet_card]

lemma projectedVec_cleanSignal_pureNull {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {t : Fin (n - d + 1)} (ht : t ∈ pureNullSet M) :
    projectedVec M.U M.hdn t (cleanSignal M) = 0 := by
  simp only [pureNullSet, sidelobeSet, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, not_and, not_exists] at ht
  rw [projectedVec_cleanSignal_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hne : t ≠ M.τ j := fun heq => ht.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
  have hdist : d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
    have hnot := ht.2 ht.1 j
    have h1 : 1 ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
      have : t.1 ≠ (M.τ j).1 := fun h => hne (Fin.ext h)
      omega
    omega
  rw [windowExtract_windowInsert]
  have hL : ¬((M.τ j).1 < t.1 ∧ t.1 - (M.τ j).1 < d) := by omega
  have hR : ¬(t.1 < (M.τ j).1 ∧ (M.τ j).1 - t.1 < d) := by omega
  rw [if_neg hne, if_neg hL, if_neg hR, Matrix.mulVec_zero]

/-- Unit direction `a_hat_j = a_j / ‖a_j‖₂`. -/
noncomputable def unitDir {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) : Fin r → ℝ :=
  (l2Norm (M.a j))⁻¹ • M.a j

lemma l2Norm_unitDir {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K) :
    l2Norm (unitDir M j) = 1 := by
  have hpos : 0 < l2Norm (M.a j) := lt_of_lt_of_le M.hμ_min (M.ha j)
  rw [unitDir, l2Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Localization event `E_1(c₁, c₂, c₃)` from Lemma 1(4). -/
def locEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (c₁ c₂ c₃ : ℝ) : Set (Fin n → ℝ) :=
  {ε | (∀ j : Fin K, -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) < c₁) ∧
       (∀ t ∈ sidelobeSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₂) ∧
       (∀ t ∈ pureNullSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₃)}

/-- Key geometric bound: for any `t ∉ T*` separated from a picked set `P` by `≥ d`,
`‖z_x(t)‖₂ ≤ γ(U, s_min) * max_{j ∈ R} ‖a_j‖₂`. -/
lemma l2Norm_projectedVec_cleanSignal_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {R : Finset (Fin K)} {M_k : ℝ} (hMk : 0 ≤ M_k)
    (hRmax : ∀ j ∈ R, l2Norm (M.a j) ≤ M_k)
    {t : Fin (n - d + 1)} (ht : t ∉ trueSet M)
    (hpicked : ∀ j : Fin K, j ∉ R → d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ))) :
    l2Norm (projectedVec M.U M.hdn t (cleanSignal M)) ≤ shiftIncoherence M.U M.s_min * M_k := by
  -- Left-overlapping indices in R: `1 ≤ t - τ_j < d`; right-overlapping: `1 ≤ τ_j - t < d`
  let Lset : Finset (Fin K) := R.filter (fun j => (M.τ j).1 < t.1 ∧ t.1 - (M.τ j).1 < d)
  let Rset : Finset (Fin K) := R.filter (fun j => t.1 < (M.τ j).1 ∧ (M.τ j).1 - t.1 < d)
  have hLcard : Lset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ h1 j₂ h2
    by_contra hne
    simp only [Lset, Finset.mem_filter] at h1 h2
    have hsep := le_trans M.hs_min (M.hsep j₁ j₂ hne)
    omega
  have hRcard : Rset.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ h1 j₂ h2
    by_contra hne
    simp only [Rset, Finset.mem_filter] at h1 h2
    have hsep := le_trans M.hs_min (M.hsep j₁ j₂ hne)
    omega
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Lset, Rset, Finset.mem_filter] at h1 h2
    omega
  have hterm_zero : ∀ j : Fin K, j ∉ Lset ∪ Rset →
      M.U.transpose.mulVec (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j)))) = 0 := by
    intro j hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, if_neg hne]
    by_cases hjR : j ∈ R
    · simp only [Finset.mem_union, Lset, Rset, Finset.mem_filter, hjR, true_and, not_or] at hj
      rw [if_neg hj.1, if_neg hj.2, Matrix.mulVec_zero]
    · have hsep := hpicked j hjR
      have h1 : ¬((M.τ j).1 < t.1 ∧ t.1 - (M.τ j).1 < d) := by omega
      have h2 : ¬(t.1 < (M.τ j).1 ∧ (M.τ j).1 - t.1 < d) := by omega
      rw [if_neg h1, if_neg h2, Matrix.mulVec_zero]
  have hsum : projectedVec M.U M.hdn t (cleanSignal M) =
      (∑ j ∈ Lset, M.U.transpose.mulVec (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) +
      (∑ j ∈ Rset, M.U.transpose.mulVec (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) := by
    rw [projectedVec_cleanSignal_eq_sum, ← Finset.sum_subset (Finset.subset_univ (Lset ∪ Rset)),
      Finset.sum_union hdisj]
    intro j _ hj
    exact hterm_zero j hj
  have hLbound : ∀ j ∈ Lset,
      l2Norm (M.U.transpose.mulVec (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) ≤
        opNorm (M.U.transpose * shiftMatrix d (t.1 - (M.τ j).1) * M.U) * M_k := by
    intro j hj
    simp only [Lset, Finset.mem_filter] at hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [windowExtract_windowInsert, if_neg hne, if_pos hj.2]
    have heq : M.U.transpose.mulVec ((shiftMatrix d (t.1 - (M.τ j).1)).mulVec (M.U.mulVec (M.a j))) =
        (M.U.transpose * shiftMatrix d (t.1 - (M.τ j).1) * M.U).mulVec (M.a j) := by
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [heq]
    exact (l2Norm_mulVec_le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hRmax j hj.1) (opNorm_nonneg _))
  have hRbound : ∀ j ∈ Rset,
      l2Norm (M.U.transpose.mulVec (windowExtract M.hdn t (windowInsert M.hdn (M.τ j) (M.U.mulVec (M.a j))))) ≤
        opNorm (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U) * M_k := by
    intro j hj
    simp only [Rset, Finset.mem_filter] at hj
    have hne : t ≠ M.τ j := fun heq => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    have hnotL : ¬((M.τ j).1 < t.1 ∧ t.1 - (M.τ j).1 < d) := by omega
    rw [windowExtract_windowInsert, if_neg hne, if_neg hnotL, if_pos hj.2]
    have heq : M.U.transpose.mulVec ((shiftMatrix d ((M.τ j).1 - t.1)).transpose.mulVec (M.U.mulVec (M.a j))) =
        (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose.mulVec (M.a j) := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [heq]
    calc l2Norm ((M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose.mulVec (M.a j))
        ≤ opNorm ((M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U).transpose) * l2Norm (M.a j) :=
          l2Norm_mulVec_le_opNorm _ _
      _ = opNorm (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U) * l2Norm (M.a j) := by
          rw [opNorm_transpose]
      _ ≤ opNorm (M.U.transpose * shiftMatrix d ((M.τ j).1 - t.1) * M.U) * M_k :=
          mul_le_mul_of_nonneg_left (hRmax j hj.1) (opNorm_nonneg _)
  rw [hsum]
  by_cases hLne : Lset.Nonempty <;> by_cases hRne : Rset.Nonempty
  · obtain ⟨jL, hjL⟩ := hLne
    obtain ⟨jR, hjR⟩ := hRne
    have hLeq : Lset = {jL} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hLcard x hx jL hjL, fun hx => hx ▸ hjL⟩
    have hReq : Rset = {jR} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hRcard x hx jR hjR, fun hx => hx ▸ hjR⟩
    have hLb := hLbound jL hjL
    have hRb := hRbound jR hjR
    simp only [Lset, Rset, Finset.mem_filter] at hjL hjR
    have hjne : jL ≠ jR := fun heq => by subst heq; omega
    have hsep := M.hsep jL jR hjne
    have hsum_lags : M.s_min ≤ (t.1 - (M.τ jL).1) + ((M.τ jR).1 - t.1) := by omega
    have hγ := add_opNorm_le_shiftIncoherence M.U (by omega) hjL.2.2 (by omega) hjR.2.2 hsum_lags
    rw [hLeq, hReq, Finset.sum_singleton, Finset.sum_singleton]
    calc l2Norm (_ + _)
        ≤ l2Norm _ + l2Norm _ := l2Norm_add_le _ _
      _ ≤ opNorm _ * M_k + opNorm _ * M_k := add_le_add hLb hRb
      _ = (opNorm _ + opNorm _) * M_k := by ring
      _ ≤ shiftIncoherence M.U M.s_min * M_k := mul_le_mul_of_nonneg_right hγ hMk
  · obtain ⟨jL, hjL⟩ := hLne
    have hLeq : Lset = {jL} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hLcard x hx jL hjL, fun hx => hx ▸ hjL⟩
    have hReq : Rset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    have hLb := hLbound jL hjL
    simp only [Lset, Finset.mem_filter] at hjL
    have hγ := (opNorm_le_singleShiftIncoherence M.U (by omega) hjL.2.2).trans
      (singleShiftIncoherence_le_shiftIncoherence M.U M.s_min)
    rw [hLeq, hReq, Finset.sum_singleton, Finset.sum_empty, add_zero]
    exact hLb.trans (mul_le_mul_of_nonneg_right hγ hMk)
  · obtain ⟨jR, hjR⟩ := hRne
    have hLeq : Lset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hReq : Rset = {jR} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => Finset.card_le_one.mp hRcard x hx jR hjR, fun hx => hx ▸ hjR⟩
    have hRb := hRbound jR hjR
    simp only [Rset, Finset.mem_filter] at hjR
    have hγ := (opNorm_le_singleShiftIncoherence M.U (by omega) hjR.2.2).trans
      (singleShiftIncoherence_le_shiftIncoherence M.U M.s_min)
    rw [hLeq, hReq, Finset.sum_empty, Finset.sum_singleton, zero_add]
    exact hRb.trans (mul_le_mul_of_nonneg_right hγ hMk)
  · have hLeq : Lset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    have hReq : Rset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
    rw [hLeq, hReq, Finset.sum_empty, add_zero, l2Norm_zero]
    exact mul_nonneg (shiftIncoherence_nonneg M.U M.s_min) hMk

/-- Lemma 1(4): Deterministic 3-event greedy localization induction.
On `locEvent M c₁ c₂ c₃` with `c₁ + c₂ ≤ (1 - γ) μ_min` and `c₁ + c₃ ≤ μ_min`,
the first `K` greedy peaks are precisely `T*`, and every subsequent peak lies in `S_null`
with `S^Y(t_k) = S^ε(t_k)`. -/
lemma greedyPeaks_localization {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {c₁ c₂ c₃ : ℝ}
    (hc12 : c₁ + c₂ ≤ (1 - shiftIncoherence M.U M.s_min) * M.μ_min)
    (hc13 : c₁ + c₃ ≤ M.μ_min)
    {ε : Fin n → ℝ} (hε : ε ∈ locEvent M c₁ c₂ c₃) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    K ≤ L.length ∧
    (L.take K).toFinset = trueSet M ∧
    ∀ t ∈ L, t ∉ trueSet M →
      t ∈ pureNullSet M ∧
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
  set s := scoreMap M.U M.hdn (observedSignal M ε)
  -- Stronger invariant by recursion on remaining unpicked objects `R : Finset (Fin K)`
  have hinv : ∀ (k : ℕ) (A : Finset (Fin (n - d + 1))) (R : Finset (Fin K)),
      R.card = k →
      (∀ j ∈ R, M.τ j ∈ A) →
      (∀ j : Fin K, j ∉ R → ∀ t ∈ A, d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ))) →
      let L := greedyPeaksAux d M.hd s A
      k ≤ L.length ∧
      (L.take k).toFinset = R.image M.τ ∧
      ∀ t ∈ L.drop k, t ∈ pureNullSet M := by
    intro k
    induction k with
    | zero =>
      intro A R hcard _ hpicked
      have hR0 : R = ∅ := Finset.card_eq_zero.mp hcard
      subst hR0
      refine ⟨Nat.zero_le _, by simp, fun t ht => ?_⟩
      have htA : t ∈ A := greedyPeaksAux_subset d M.hd s A t (by simpa using ht)
      have hdist : ∀ j : Fin K, d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) :=
        fun j => hpicked j (Finset.notMem_empty j) t htA
      simp only [pureNullSet, sidelobeSet, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, not_and, not_exists]
      have hnotT : t ∉ trueSet M := by
        intro hmem
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        have := hdist j
        simp only [sub_self, Int.natAbs_zero] at this
        have := M.hd; omega
      refine ⟨hnotT, fun _ j h1 hlt => ?_⟩
      have := hdist j; omega
    | succ k ih =>
      intro A R hcard hRsub hpicked
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `j* ∈ argmax_{j ∈ R} ‖a_j‖₂`
      obtain ⟨jstar, hjstarR, hjstar_max⟩ := Finset.exists_max_image R (fun j => l2Norm (M.a j)) hRne
      set M_k := l2Norm (M.a jstar)
      have hMk_ge : M.μ_min ≤ M_k := M.ha jstar
      have hMk_pos : 0 < M_k := lt_of_lt_of_le M.hμ_min hMk_ge
      have hAne : A.Nonempty := ⟨M.τ jstar, hRsub jstar hjstarR⟩
      -- Lower bound on `√S^Y(τ_{j*})`: `> M_k - c₁`
      have hcen_lb : M_k - c₁ < l2Norm (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) := by
        have hz : projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε) =
            M.a jstar + projectedVec M.U M.hdn (M.τ jstar) ε := by
          rw [observedSignal, projectedVec_add, projectedVec_cleanSignal_center]
        have hcs := dotProduct_le_l2Norm_mul (unitDir M jstar)
          (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε))
        rw [l2Norm_unitDir, one_mul] at hcs
        have hdot : dotProduct (unitDir M jstar) (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) =
            M_k + dotProduct (unitDir M jstar) (projectedVec M.U M.hdn (M.τ jstar) ε) := by
          rw [hz, dotProduct_add]
          congr 1
          rw [unitDir, smul_dotProduct, ← l2NormSq_eq_dotProduct, ← l2Norm_sq, smul_eq_mul]
          have hnz : M_k ≠ 0 := ne_of_gt hMk_pos
          change M_k⁻¹ * M_k ^ 2 = M_k
          field_simp [hnz]
        have hc1 := hε.1 jstar
        linarith
      -- Strict dominance over every surviving `t ∈ A \ T*`
      have hdom : ∀ t ∈ A, t ∉ trueSet M → s t < s (M.τ jstar) := by
        intro t htA htnotT
        have hlt_norm : l2Norm (projectedVec M.U M.hdn t (observedSignal M ε)) <
            l2Norm (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε)) := by
          by_cases hside : t ∈ sidelobeSet M
          · have hclean := l2Norm_projectedVec_cleanSignal_le M (le_of_lt hMk_pos) hjstar_max htnotT
              (fun j hjR => hpicked j hjR t htA)
            have htri : l2Norm (projectedVec M.U M.hdn t (observedSignal M ε)) ≤
                l2Norm (projectedVec M.U M.hdn t (cleanSignal M)) +
                l2Norm (projectedVec M.U M.hdn t ε) := by
              rw [observedSignal, projectedVec_add]; exact l2Norm_add_le _ _
            have hnoise := hε.2.1 t hside
            have h1γ : 0 < 1 - shiftIncoherence M.U M.s_min := sub_pos.mpr M.hγ
            have hmul : (1 - shiftIncoherence M.U M.s_min) * M.μ_min ≤
                (1 - shiftIncoherence M.U M.s_min) * M_k :=
              mul_le_mul_of_nonneg_left hMk_ge (le_of_lt h1γ)
            linarith
          · have hnull : t ∈ pureNullSet M := by
              simp only [pureNullSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact ⟨htnotT, hside⟩
            have hclean : projectedVec M.U M.hdn t (cleanSignal M) = 0 :=
              projectedVec_cleanSignal_pureNull M hnull
            have hobs : projectedVec M.U M.hdn t (observedSignal M ε) =
                projectedVec M.U M.hdn t ε := by
              rw [observedSignal, projectedVec_add, hclean, zero_add]
            rw [hobs]
            have hnoise := hε.2.2 t hnull
            linarith
        change l2NormSq (projectedVec M.U M.hdn t (observedSignal M ε)) <
          l2NormSq (projectedVec M.U M.hdn (M.τ jstar) (observedSignal M ε))
        rw [← l2Norm_sq, ← l2Norm_sq]
        exact sq_lt_sq' (by linarith [l2Norm_nonneg (projectedVec M.U M.hdn t (observedSignal M ε))]) hlt_norm
      -- Therefore `t_pick = argmaxFin s A hAne` MUST lie in `trueSet M`, hence `= M.τ j_pick` for some `j_pick ∈ R`
      set t_pick := argmaxFin s A hAne
      have ht_pick_A : t_pick ∈ A := argmaxFin_mem s A hAne
      have ht_pick_T : t_pick ∈ trueSet M := by
        by_contra hnot
        have hlt := hdom t_pick ht_pick_A hnot
        have hge := argmaxFin_ge s A hAne (hRsub jstar hjstarR)
        linarith
      obtain ⟨j_pick, _, hj_pick_eq⟩ := Finset.mem_image.mp ht_pick_T
      have hj_pick_R : j_pick ∈ R := by
        by_contra hnotR
        have hsep := hpicked j_pick hnotR t_pick ht_pick_A
        rw [← hj_pick_eq] at hsep
        simp only [sub_self, Int.natAbs_zero] at hsep
        have := M.hd; omega
      -- Apply IH to `A' = eraseNbhd d A t_pick` and `R' = R.erase j_pick`
      set A' := eraseNbhd d A t_pick
      set R' := R.erase j_pick
      have hR'card : R'.card = k := by
        rw [Finset.card_erase_of_mem hj_pick_R, hcard]; omega
      have hR'sub : ∀ j ∈ R', M.τ j ∈ A' := by
        intro j hj
        have hjR : j ∈ R := Finset.mem_of_mem_erase hj
        have hjne : j ≠ j_pick := Finset.ne_of_mem_erase hj
        simp only [A', eraseNbhd, Finset.mem_filter]
        refine ⟨hRsub j hjR, ?_⟩
        rw [← hj_pick_eq]
        exact le_trans M.hs_min (M.hsep j j_pick hjne)
      have hR'picked : ∀ j : Fin K, j ∉ R' → ∀ t ∈ A', d ≤ Int.natAbs ((t : ℤ) - (M.τ j : ℤ)) := by
        intro j hj t htA'
        simp only [A', eraseNbhd, Finset.mem_filter] at htA'
        by_cases hjeq : j = j_pick
        · subst hjeq; rw [hj_pick_eq]; exact htA'.2
        · have hjnotR : j ∉ R := fun hR => hj (Finset.mem_erase.mpr ⟨hjeq, hR⟩)
          exact hpicked j hjnotR t htA'.1
      have hrec := ih A' R' hR'card hR'sub hR'picked
      have hstep : greedyPeaksAux d M.hd s A = t_pick :: greedyPeaksAux d M.hd s A' := by
        rw [greedyPeaksAux, dif_pos hAne]
      rw [hstep]
      refine ⟨by simpa using Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.toFinset_cons, hrec.2.1]
        ext u
        simp only [Finset.mem_insert, Finset.mem_image, R', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨j, ⟨_, hjR⟩, rfl⟩)
          · exact ⟨j_pick, hj_pick_R, hj_pick_eq⟩
          · exact ⟨j, hjR, rfl⟩
        · rintro ⟨j, hjR, rfl⟩
          by_cases hjeq : j = j_pick
          · subst hjeq; exact Or.inl hj_pick_eq
          · exact Or.inr ⟨j, ⟨hjeq, hjR⟩, rfl⟩
      · simpa using hrec.2.2
  have hmain := hinv K Finset.univ Finset.univ (Finset.card_fin K)
    (fun _ _ => Finset.mem_univ _) (fun j hj => absurd (Finset.mem_univ j) hj)
  change K ≤ (greedyPeaksList d M.hd s).length ∧
    ((greedyPeaksList d M.hd s).take K).toFinset = trueSet M ∧
    ∀ t ∈ greedyPeaksList d M.hd s, t ∉ trueSet M →
      t ∈ pureNullSet M ∧ s t = scoreMap M.U M.hdn ε t
  refine ⟨hmain.1, hmain.2.1, fun t ht htnot => ?_⟩
  have hdrop : t ∈ (greedyPeaksList d M.hd s).drop K := by
    have hsplit := List.take_append_drop K (greedyPeaksList d M.hd s)
    rw [← hsplit, List.mem_append] at ht
    rcases ht with htake | hdrop
    · exfalso
      apply htnot
      unfold trueSet
      rw [← hmain.2.1]
      exact List.mem_toFinset.mpr htake
    · exact hdrop
  have hnull := hmain.2.2 t hdrop
  refine ⟨hnull, ?_⟩
  simp only [s, scoreMap, observedSignal, projectedVec_add,
    projectedVec_cleanSignal_pureNull M hnull, zero_add]

/-- Lemma 1(5): Degenerate exact cases `K = 0`, `K = n - d + 1`, or `d = 1` have zero
localization error deterministically everywhere. -/
lemma greedyPeaks_degenerate_exact {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (hdeg : K = 0 ∨ K = n - d + 1 ∨ d = 1) (ε : Fin n → ℝ) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    trueSet M ⊆ L.toFinset ∧
    ∀ t ∈ L, t ∉ trueSet M →
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
  set s := scoreMap M.U M.hdn (observedSignal M ε)
  have hd1_full : ∀ (hd1 : d = 1) (A : Finset (Fin (n - d + 1))),
      ∀ t ∈ A, t ∈ greedyPeaksAux d M.hd s A := by
    intro hd1 A
    induction hcard : A.card using Nat.strong_induction_on generalizing A with
    | h k ih =>
      intro t htA
      rw [greedyPeaksAux, dif_pos ⟨t, htA⟩]
      by_cases heq : t = argmaxFin s A ⟨t, htA⟩
      · exact List.mem_cons.mpr (Or.inl heq)
      · apply List.mem_cons_of_mem
        have htA' : t ∈ eraseNbhd d A (argmaxFin s A ⟨t, htA⟩) := by
          simp only [eraseNbhd, Finset.mem_filter]
          refine ⟨htA, ?_⟩
          have hne : t.1 ≠ (argmaxFin s A ⟨t, htA⟩).1 := fun h => heq (Fin.ext h)
          omega
        exact ih _ (hcard ▸ eraseNbhd_card_lt M.hd (argmaxFin_mem s A ⟨t, htA⟩)) _ rfl t htA'
  rcases hdeg with rfl | hKm | hd1
  · refine ⟨by simp [trueSet], fun t _ htnot => ?_⟩
    simp only [s, scoreMap, observedSignal, projectedVec_add,
      projectedVec_cleanSignal_zero_of_no_leakage M (Or.inl rfl) htnot, zero_add]
  · -- `K = n - d + 1`: `trueSet M = univ`, so `T \ T* = ∅`, and either `n - d + 1 = 1` or `d = 1`
    have hTuniv : trueSet M = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [trueSet_card, Fintype.card_fin, hKm])
    refine ⟨?_, fun t _ htnot => absurd (hTuniv ▸ Finset.mem_univ t) htnot⟩
    by_cases hm1 : n - d + 1 = 1
    · intro t _
      have hne := greedyPeaksList_length_pos M.hd M.hdn s
      obtain ⟨u, L', hL⟩ := List.exists_cons_of_length_pos (by omega : 0 < (greedyPeaksList d M.hd s).length)
      have htu : t = u := Fin.ext (by have := t.2; have := u.2; omega)
      subst htu
      rw [List.mem_toFinset, hL]
      exact List.mem_cons_self
    · have hd1 : d = 1 := by
        have hm2 : 2 ≤ n - d + 1 := by have := M.hdn; omega
        have hle := M.K_le_blockCount
        have hmul := blockCount_mul_le (n := n) (d := d)
        have hhd := M.hd
        have hdn := M.hdn
        have h1 : d * (n - d + 1) ≤ n := by
          calc d * (n - d + 1) = d * K := by rw [hKm]
            _ ≤ d * blockCount n d := Nat.mul_le_mul_left d hle
            _ ≤ n := hmul
        have hsplit : n = (n - d) + d := by omega
        have hnd : 1 ≤ n - d := by omega
        by_contra hne1
        have hd2 : 2 ≤ d := by omega
        have h2 : d * (n - d) + d ≤ (n - d) + d := by
          have : d * (n - d + 1) = d * (n - d) + d := by ring
          omega
        nlinarith
      intro t _
      exact List.mem_toFinset.mpr (hd1_full hd1 Finset.univ t (Finset.mem_univ t))
  · refine ⟨fun t _ => List.mem_toFinset.mpr (hd1_full hd1 Finset.univ t (Finset.mem_univ t)),
      fun t _ htnot => ?_⟩
    have hγ1 : singleShiftIncoherence M.U = 0 := by
      unfold singleShiftIncoherence
      have hempty : ¬(Finset.Ico 1 d).Nonempty := by simp [hd1]
      rw [dif_neg hempty]
    simp only [s, scoreMap, observedSignal, projectedVec_add,
      projectedVec_cleanSignal_zero_of_no_leakage M (Or.inr hγ1) htnot, zero_add]

/-! ## Section 6: Lemma 2 (Block-Partition Pigeonhole Domination & BH Score-Threshold Characterization) -/

/-- Null block maximum `Z_j(ε) = max_{t ∈ B_j} S^ε(t)`. -/
noncomputable def nullBlockMax {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (j : Fin (blockCount n d)) (ε : Fin n → ℝ) : ℝ :=
  (blockSet n d j).sup' (blockSet_nonempty hd hdn j) (scoreMap U hdn ε)

/-- False-discovery count at score threshold `u`: `V(u) = |{t ∈ T \ T* | S^Y(t) ≥ u}|`. -/
noncomputable def falseDiscAtThresh {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (ε : Fin n → ℝ) (u : ℝ) : ℕ :=
  (((greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset \ trueSet M).filter
    (fun t => u ≤ scoreMap M.U M.hdn (observedSignal M ε) t)).card

/-- Block-max exceedance count `U_≥(u) = ∑_j 1_{Z_j ≥ u}`. -/
noncomputable def blockExceedCount {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (ε : Fin n → ℝ) (u : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax U hd hdn j ε)).card

/-- Lemma 2(1): Pigeonhole domination `V(u) ≤ U_≥(u)` uniformly for all `u` whenever
`S^Y(t) = S^ε(t)` for all `t ∈ T \ T*`. -/
lemma falseDiscAtThresh_le_blockExceedCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {ε : Fin n → ℝ}
    (hnull : ∀ t ∈ greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)),
      t ∉ trueSet M → scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t)
    (u : ℝ) :
    falseDiscAtThresh M ε u ≤ blockExceedCount M.U M.hd M.hdn ε u := by
  set F := ((greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset \ trueSet M).filter
    (fun t => u ≤ scoreMap M.U M.hdn (observedSignal M ε) t)
  set G := Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax M.U M.hd M.hdn j ε)
  change F.card ≤ G.card
  let blockOf : Fin (n - d + 1) → Fin (blockCount n d) :=
    fun t => ⟨t.1 / d, blockSet_div_lt M.hd M.hdn t⟩
  have hmaps : Set.MapsTo blockOf F G := by
    intro t ht
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at ht
    simp only [G, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hscore := hnull t ht.1.1 ht.1.2
    have hmemB : t ∈ blockSet n d (blockOf t) := by simp [blockOf, mem_blockSet_iff]
    exact ht.2.trans (hscore.le.trans (Finset.le_sup' (scoreMap M.U M.hdn ε) hmemB))
  have hinj : Set.InjOn blockOf F := by
    intro t₁ h1 t₂ h2 heq
    by_contra hne
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at h1 h2
    have hsep := greedyPeaksList_separated d M.hd _ h1.1.1 h2.1.1 hne
    have h1B : t₁ ∈ blockSet n d (blockOf t₁) := by simp [blockOf, mem_blockSet_iff]
    have h2B : t₂ ∈ blockSet n d (blockOf t₁) := by rw [heq]; simp [blockOf, mem_blockSet_iff]
    have hlt := blockSet_dist_lt M.hd h1B h2B
    omega
  exact Finset.card_le_card_of_injOn blockOf hmaps hinj

/-- Lemma 2(2): Abstract BH score-threshold characterization (even under score ties). -/
lemma bh_take_eq_filter_ge {m : ℕ} (d : ℕ) (hd : 1 ≤ d) (s : Fin m → ℝ)
    (p : ℝ → ℝ) (hp_strictAnti : ∀ {x y : ℝ}, 0 ≤ x → x < y → p y < p x)
    (hs_nn : ∀ t, 0 ≤ s t)
    {M_n : ℕ} (hMn : 0 < M_n) {α : ℝ} (hα : 0 < α)
    {khat : ℕ} {u_BH : ℝ} (hu_nn : 0 ≤ u_BH)
    (hkhat_pos : 1 ≤ khat)
    (hkhat_le : khat ≤ (greedyPeaksList d hd s).length)
    (hp_uBH : p u_BH = (khat : ℝ) * α / (M_n : ℝ))
    (hkhat_ok : p (s ((greedyPeaksList d hd s)[khat - 1])) ≤ (khat : ℝ) * α / (M_n : ℝ))
    (hkhat_max : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkl : k ≤ (greedyPeaksList d hd s).length) →
      p (s ((greedyPeaksList d hd s)[k - 1])) ≤ (k : ℝ) * α / (M_n : ℝ) → k ≤ khat) :
    ((greedyPeaksList d hd s).take khat).toFinset =
      (greedyPeaksList d hd s).toFinset.filter (fun t => u_BH ≤ s t) := by
  set L := greedyPeaksList d hd s
  have hp_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → p y ≤ p x := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hp_strictAnti hx hlt)
  have hp_ge_iff : ∀ {x : ℝ}, 0 ≤ x → (u_BH ≤ x ↔ p x ≤ p u_BH) := by
    intro x hx
    constructor
    · exact hp_anti hu_nn
    · intro hle
      by_contra hlt
      push_neg at hlt
      have := hp_strictAnti hx hlt
      linarith
  ext t
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hilt : i < khat := by
      have : (L.take khat).length = khat := List.length_take_of_le hkhat_le
      omega
    have hiL : i < L.length := lt_of_lt_of_le hilt hkhat_le
    have hget : (L.take khat)[i] = L[i] := List.getElem_take
    rw [hget]
    refine ⟨List.getElem_mem hiL, ?_⟩
    have hmono : s (L[khat - 1]) ≤ s (L[i]) :=
      greedyPeaksList_antitone d hd s hiL (by omega) (by omega)
    rw [hp_ge_iff (hs_nn _), hp_uBH]
    exact (hp_anti (hs_nn _) hmono).trans hkhat_ok
  · rintro ⟨hmemL, hge⟩
    obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp hmemL
    have hk_le : i + 1 ≤ khat := by
      by_contra hgt
      push_neg at hgt
      have hi1_le : i + 1 ≤ (greedyPeaksList d hd s).length := by change i + 1 ≤ L.length; omega
      have hMn_pos : (0 : ℝ) < (M_n : ℝ) := by exact_mod_cast hMn
      have hpu : p (s (L[i])) ≤ (khat : ℝ) * α / (M_n : ℝ) := by
        rw [← hp_uBH]; exact hp_anti hu_nn hge
      have hfrac : (khat : ℝ) * α / (M_n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * α / (M_n : ℝ) := by
        have hle_r : (khat : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hgt.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_r hα.le) hMn_pos.le
      have hle_max := hkhat_max (i + 1) (by omega) hi1_le (by
        simpa only [Nat.add_sub_cancel] using hpu.trans hfrac)
      omega
    have hilt : i < (L.take khat).length := by
      rw [List.length_take_of_le hkhat_le]; omega
    rw [← List.getElem_take (h := hilt)]
    exact List.getElem_mem hilt


/-! ## Section 6B: Givens Rotations and Orthogonal Reduction -/


/-- Givens rotation matrix acting on coordinates `(i, j)` (`i ≠ j`) by `(c, -s; s, c)`. -/
def givensMat (n : ℕ) (i j : Fin n) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b =>
    if a = i ∧ b = i then c
    else if a = i ∧ b = j then -s
    else if a = j ∧ b = i then s
    else if a = j ∧ b = j then c
    else if a = b then 1 else 0

/-- Coordinate sign-flip matrix negating coordinate `i`. -/
def coordFlipMat (n : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if a = b then (if a = i then -1 else 1) else 0

lemma coordFlipMat_mulVec {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (a : Fin n) :
    (coordFlipMat n i).mulVec v a = if a = i then -v a else v a := by
  simp only [Matrix.mulVec, dotProduct, coordFlipMat]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl]; split_ifs <;> ring
  · intro b _ hba; rw [if_neg (Ne.symm hba), zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma coordFlipMat_orth {n : ℕ} (i : Fin n) :
    (coordFlipMat n i).transpose * (coordFlipMat n i) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordFlipMat, Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; split_ifs <;> norm_num
    · rw [if_neg hab]; split_ifs <;> ring
  · intro k _ hka
    rw [if_neg hka, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma givensMat_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (v : Fin n → ℝ) (a : Fin n) :
    (givensMat n i j c s).mulVec v a =
      if a = i then c * v i - s * v j
      else if a = j then s * v i + c * v j
      else v a := by
  simp only [Matrix.mulVec, dotProduct, givensMat]
  by_cases hai : a = i
  · subst hai
    rw [if_pos rfl]
    have hsum : ∑ b : Fin n,
        (if a = a ∧ b = a then c
          else if a = a ∧ b = j then -s
          else if a = j ∧ b = a then s
          else if a = j ∧ b = j then c
          else if a = b then 1 else 0) * v b =
        ∑ b ∈ ({a, j} : Finset (Fin n)),
        (if a = a ∧ b = a then c
          else if a = a ∧ b = j then -s
          else if a = j ∧ b = a then s
          else if a = j ∧ b = j then c
          else if a = b then 1 else 0) * v b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      have h1 : b ≠ a := hb.1
      have h2 : b ≠ j := hb.2
      simp [h1, h2, h1.symm]
    rw [hsum, Finset.sum_pair hij]
    simp [hij.symm]; ring
  · rw [if_neg hai]
    by_cases haj : a = j
    · subst haj
      rw [if_pos rfl]
      have hsum : ∑ b : Fin n,
          (if a = i ∧ b = i then c
            else if a = i ∧ b = a then -s
            else if a = a ∧ b = i then s
            else if a = a ∧ b = a then c
            else if a = b then 1 else 0) * v b =
          ∑ b ∈ ({i, a} : Finset (Fin n)),
          (if a = i ∧ b = i then c
            else if a = i ∧ b = a then -s
            else if a = a ∧ b = i then s
            else if a = a ∧ b = a then c
            else if a = b then 1 else 0) * v b := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hb
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        have h1 : b ≠ i := hb.1
        have h2 : b ≠ a := hb.2
        simp [h1, h2, h2.symm, hai]
      rw [hsum, Finset.sum_pair hij]
      simp [hij, hij.symm]
    · rw [if_neg haj, Finset.sum_eq_single a]
      · simp [hai, haj]
      · intro b _ hba
        have h1 : a ≠ b := hba.symm
        simp [hai, haj, h1]
      · intro h; exact absurd (Finset.mem_univ a) h

lemma givensMat_transpose {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c s : ℝ) :
    (givensMat n i j c s).transpose = givensMat n i j c (-s) := by
  ext a b
  simp only [Matrix.transpose_apply, givensMat]
  by_cases ha_i : a = i <;> by_cases ha_j : a = j <;>
    by_cases hb_i : b = i <;> by_cases hb_j : b = j
  all_goals first | (exfalso; exact hij (ha_i.symm.trans ha_j))
                  | (exfalso; exact hij (hb_i.symm.trans hb_j))
                  | (simp [ha_i, ha_j, hb_i, hb_j, hij, hij.symm, Ne.symm, eq_comm])

lemma givensMat_orth {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMat n i j c s).transpose * (givensMat n i j c s) = 1 := by
  rw [givensMat_transpose hij]
  apply Matrix.ext_of_mulVec_single
  intro b
  set e : Fin n → ℝ := Pi.single b 1
  funext a
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  rw [givensMat_mulVec hij c (-s), givensMat_mulVec hij c s,
    givensMat_mulVec hij c s, givensMat_mulVec hij c s]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte, hij.symm]
    have : c * (c * e a - s * e j) - -s * (s * e a + c * e j) = (c ^ 2 + s ^ 2) * e a := by ring
    rw [this, hcs, one_mul]
  · rw [if_neg hai]
    by_cases haj : a = j
    · subst haj
      simp only [↓reduceIte, hij.symm]
      have : -s * (c * e i - s * e a) + c * (s * e i + c * e a) = (c ^ 2 + s ^ 2) * e a := by ring
      rw [this, hcs, one_mul]
    · simp [hai, haj]

/-- Subgroup of `O(n)` generated by Givens rotations and coordinate sign flips. -/
inductive IsGivensGen {n : ℕ} : Matrix (Fin n) (Fin n) ℝ → Prop
  | one : IsGivensGen 1
  | flip (i : Fin n) : IsGivensGen (coordFlipMat n i)
  | givens (i j : Fin n) (hij : i ≠ j) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
      IsGivensGen (givensMat n i j c s)
  | mul {A B : Matrix (Fin n) (Fin n) ℝ} : IsGivensGen A → IsGivensGen B → IsGivensGen (A * B)

lemma IsGivensGen.orth {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsGivensGen G) :
    G.transpose * G = 1 := by
  induction hG with
  | one => simp
  | flip i => exact coordFlipMat_orth i
  | givens i j hij c s hcs => exact givensMat_orth hij hcs
  | @mul A B _ _ ihA ihB =>
    rw [Matrix.transpose_mul]
    calc B.transpose * A.transpose * (A * B)
        = B.transpose * ((A.transpose * A) * B) := by simp [Matrix.mul_assoc]
      _ = B.transpose * B := by rw [ihA, Matrix.one_mul]
      _ = 1 := ihB

/-- Every unit vector `v : Fin (n + 1) → ℝ` can be rotated to `e_0` by a Givens-generated matrix. -/
lemma exists_givensGen_to_e0 {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∑ i : Fin (n + 1), (v i) ^ 2 = 1) :
    ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      IsGivensGen G ∧ G.mulVec v 0 = 1 ∧ ∀ i : Fin n, G.mulVec v i.succ = 0 := by
  -- Step 1: By induction on `m ≤ n`, zero out coordinates `1, ..., m`
  have hzero : ∀ m : ℕ, m ≤ n →
      ∃ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
        IsGivensGen G ∧ ∀ i : Fin n, i.1 < m → G.mulVec v i.succ = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨1, IsGivensGen.one, fun i hi => by omega⟩
    | succ m ih =>
      intro hmn
      obtain ⟨G, hG, hGz⟩ := ih (by omega)
      set w := G.mulVec v
      set j : Fin (n + 1) := (⟨m, by omega⟩ : Fin n).succ
      have hj0 : (0 : Fin (n + 1)) ≠ j := Fin.succ_ne_zero _ |>.symm
      set a := w 0
      set b := w j
      set r := Real.sqrt (a ^ 2 + b ^ 2)
      by_cases hr : r = 0
      · -- Already `b = 0`!
        have hab : a ^ 2 + b ^ 2 = 0 := by
          have := Real.sqrt_eq_zero (add_nonneg (sq_nonneg a) (sq_nonneg b)) |>.mp hr
          exact this
        have hb0 : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))
        refine ⟨G, hG, fun i hi => ?_⟩
        by_cases him : i.1 < m
        · exact hGz i him
        · have hieq : i.succ = j := Fin.ext (by dsimp [j]; omega)
          rw [hieq]; exact hb0
      · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
        have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
        set c := a / r
        set s := -b / r
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          simp only [c, s]
          have hnz : r ≠ 0 := ne_of_gt hrpos
          field_simp [hnz]
          linarith
        refine ⟨givensMat (n + 1) 0 j c s * G, IsGivensGen.mul (IsGivensGen.givens 0 j hj0 c s hcs) hG, ?_⟩
        intro i hi
        rw [← Matrix.mulVec_mulVec, givensMat_mulVec hj0 c s w]
        have his0 : i.succ ≠ 0 := Fin.succ_ne_zero i
        rw [if_neg his0]
        by_cases hij : i.succ = j
        · rw [if_pos hij]
          simp only [c, s, a, b]
          ring
        · rw [if_neg hij]
          have him : i.1 < m := by
            have hne : i.1 ≠ m := fun heq => hij (Fin.ext (by simp [j, heq]))
            omega
          exact hGz i him
  obtain ⟨G, hG, hGz⟩ := hzero n le_rfl
  set w := G.mulVec v
  have hwnorm : ∑ i : Fin (n + 1), (w i) ^ 2 = 1 := by
    have h1 : ∑ i : Fin (n + 1), (w i) ^ 2 = dotProduct w w := by simp [dotProduct, sq]
    rw [h1]
    simp only [w]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hG.orth,
      Matrix.one_mulVec]
    simpa [dotProduct, sq] using hv
  have hwsucc : ∀ i : Fin n, w i.succ = 0 := fun i => hGz i i.2
  have hw0sq : (w 0) ^ 2 = 1 := by
    rw [Fin.sum_univ_succ] at hwnorm
    have hrest : ∑ i : Fin n, (w i.succ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hwsucc i]; norm_num
    linarith
  rcases sq_eq_one_iff.mp hw0sq with h1 | hm1
  · exact ⟨G, hG, h1, hwsucc⟩
  · refine ⟨coordFlipMat (n + 1) 0 * G, IsGivensGen.mul (IsGivensGen.flip 0) hG, ?_, ?_⟩
    · rw [← Matrix.mulVec_mulVec, coordFlipMat_mulVec, if_pos rfl]
      change -w 0 = 1; linarith
    · intro i
      rw [← Matrix.mulVec_mulVec, coordFlipMat_mulVec, if_neg (Fin.succ_ne_zero i)]
      exact hwsucc i

/-! ## Section 7A: 1D/2D Lebesgue Measure, Exact Gaussian Law, and Orthogonal Projection (Lemma 3(1)) -/

/-- Nonnegative `ℝ≥0∞`-valued measurability predicate via upper level sets. -/
def IsNNMeas {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) : Prop :=
  (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x}) ∧
  (∀ c : ℝ≥0∞, MeasurableSet {x | c < f x})

lemma IsNNMeas.of_unit {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsNNMeas f := ⟨hf.2.1, hf.2.2⟩

lemma IsNNMeas.of_ofReal {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    IsNNMeas (fun x => ENNReal.ofReal (h x)) := ofReal_measurable_level_sets hh

lemma IsNNMeas.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℝ≥0∞} {e : α → β} (hf : IsNNMeas f) (he : Measurable e) :
    IsNNMeas (fun x => f (e x)) :=
  ⟨fun c => he (hf.1 c), fun c => he (hf.2 c)⟩

lemma IsNNMeas.const_mul {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0∞}
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hf : IsNNMeas f) :
    IsNNMeas (fun x => c * f x) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have : {x | a ≤ c * f x} = {x | a / c ≤ f x} := by
      ext x; simp only [Set.mem_setOf_eq, ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct), mul_comm]
    rw [this]; exact hf.1 _
  · have : {x | a < c * f x} = {x | a / c < f x} := by
      ext x; simp only [Set.mem_setOf_eq]
      constructor <;> intro h
      · rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm]; exact h
      · rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct), mul_comm] at h; exact h
    rw [this]; exact hf.2 _

lemma IsNNMeas.indicator {α : Type*} [MeasurableSpace α] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    {f : α → ℝ≥0∞} (hf : IsNNMeas f) :
    IsNNMeas (fun x => if x ∈ s then f x else 0) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · by_cases hc0 : c = 0
    · subst hc0; simp
    · have : {x | c ≤ if x ∈ s then f x else 0} = s ∩ {x | c ≤ f x} := by
        ext x; by_cases hx : x ∈ s <;> simp [hx, hc0]
      rw [this]; exact hs.inter (hf.1 c)
  · have : {x | c < if x ∈ s then f x else 0} = s ∩ {x | c < f x} := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [this]; exact hs.inter (hf.2 c)

lemma IsUnitMeasurable.mul_indicator {α : Type*} [MeasurableSpace α] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    IsUnitMeasurable (fun x => if x ∈ s then f x else 0) :=
  ⟨fun x => by dsimp only; split_ifs; exact hf.1 x; exact zero_le 1,
   (IsNNMeas.indicator hs (IsNNMeas.of_unit hf)).1,
   (IsNNMeas.indicator hs (IsNNMeas.of_unit hf)).2⟩

lemma ennreal_min_iSup_right (a : ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    min a (⨆ n, g n) = ⨆ n, min a (g n) := by
  apply le_antisymm
  · refine le_of_forall_lt fun b hb => ?_
    rw [lt_min_iff] at hb
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hb.2
    exact lt_of_lt_of_le (lt_min hb.1 hn) (le_iSup (fun k => min a (g k)) n)
  · exact iSup_le fun n => min_le_min_left a (le_iSup g n)

lemma ennreal_tsum_iSup_of_monotone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hmono : ∀ i, Monotone (fun n => f n i)) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hfin : ∑ i ∈ s, (⨆ n, f n i) ≤ ⨆ n, ∑ i ∈ s, f n i := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        calc (⨆ n, f n a) + ∑ i ∈ s, (⨆ n, f n i)
            ≤ (⨆ n, f n a) + (⨆ m, ∑ i ∈ s, f m i) := add_le_add_right ih _
          _ = ⨆ n, (f n a + ⨆ m, ∑ i ∈ s, f m i) := by rw [ENNReal.iSup_add]
          _ = ⨆ n, ⨆ m, (f n a + ∑ i ∈ s, f m i) := by simp_rw [ENNReal.add_iSup]
          _ ≤ ⨆ k, ∑ i ∈ insert a s, f k i := by
              refine iSup_le fun n => iSup_le fun m => ?_
              simp_rw [Finset.sum_insert ha]
              exact le_trans (add_le_add (hmono a (le_max_left n m))
                (Finset.sum_le_sum fun i _ => hmono i (le_max_right n m)))
                (le_iSup (fun k => f k a + ∑ i ∈ s, f k i) (max n m))
    exact hfin.trans (iSup_mono fun n => ENNReal.sum_le_tsum s)
  · exact iSup_le fun n => ENNReal.tsum_le_tsum fun i => le_iSup (fun m => f m i) n

/-- Unbounded Monotone Convergence Theorem for `nnIntegral`. -/
lemma nnIntegral_iSup_of_monotone {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsNNMeas (f n)) (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    nnIntegral μ (fun x => ⨆ n, f n x) = ⨆ n, nnIntegral μ (f n) := by
  unfold nnIntegral
  have hswap : ∀ K : ℕ,
      probExpect μ (fun x => min 1 ((⨆ n, f n x) / ((2 ^ K : ℕ) : ℝ≥0∞))) =
      ⨆ n, probExpect μ (fun x => min 1 (f n x / ((2 ^ K : ℕ) : ℝ≥0∞))) := by
    intro K
    have heq : (fun x => min 1 ((⨆ n, f n x) / ((2 ^ K : ℕ) : ℝ≥0∞))) =
        fun x => ⨆ n, min 1 (f n x / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
      ext x; rw [ENNReal.iSup_div, ennreal_min_iSup_right]
    rw [heq]
    exact probExpect_iSup_of_monotone μ
      (fun n => isUnitMeasurable_min_one_div_two_pow K (hf n).1 (hf n).2)
      (fun n x => min_le_min_left 1 (ENNReal.div_le_div_right (hmono n x) _))
  simp_rw [hswap, ENNReal.mul_iSup]
  exact iSup_comm

lemma nnIntegral_eq_probExpect {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsUnitMeasurable f) :
    nnIntegral μ f = probExpect μ f := by
  have h := nnIntegral_eq_of_le_pow (K₀ := 0) μ (fun x => by simpa using hf.1 x) hf.2.1 hf.2.2
  simpa using h

lemma nnIntegral_indicator_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) :
    nnIntegral μ (fun x => if x ∈ s then (1 : ℝ≥0∞) else 0) = μ s := by
  rw [nnIntegral_eq_probExpect μ (IsUnitMeasurable.of_indicator hs 1 le_rfl),
    probExpect_indicator μ hs 1 le_rfl, one_mul]

lemma nnIntegral_eq_iSup_dyadic {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : α → ℝ≥0∞) :
    nnIntegral μ f =
      ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) *
        ⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            μ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl

lemma nnIntegral_mono_step_K {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} (hf : IsNNMeas f) (K : ℕ) :
    ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) ≤
    ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞))) := by
  have hmK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hmK1 := isUnitMeasurable_min_one_div_two_pow (K + 1) hf.1 hf.2
  have hdiv2 : IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2) := by
    have h := isUnitMeasurable_div_two_pow (K := 1) (fun x => (hmK.1 x).trans (by norm_num)) hmK.2.1 hmK.2.2
    simpa using h
  have hle : ∀ x, min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2 ≤ min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞)) := by
    intro x
    rw [le_min_iff]
    constructor
    · exact ENNReal.div_le_of_le_mul ((min_le_left _ _).trans (by norm_num))
    · calc min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2
          ≤ (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2 := ENNReal.div_le_div_right (min_le_right _ _) 2
        _ = f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) := by
            rw [pow_succ, show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) from rfl,
              ennreal_div_div_nat (f x) (pow_ne_zero K (by norm_num)) (by norm_num)]
  calc ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))
      = ((2 ^ K : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2)) := by
        rw [probExpect_div_two μ hmK]
    _ = ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / 2) := by
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    _ ≤ ((2 ^ (K + 1) : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ (K + 1) : ℕ) : ℝ≥0∞))) := by
        gcongr; exact probExpect_mono μ hdiv2 hmK1 hle

lemma IsNNMeas.add_bounded {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ≥0∞} {K₀ : ℕ}
    (hf : IsNNMeas f) (hg : IsNNMeas g)
    (hfle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) (hgle : ∀ x, g x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :
    IsNNMeas (fun x => f x + g x) := by
  have hf' : IsUnitMeasurable (fun x => f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow (fun x => (hfle x).trans (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))) hf.1 hf.2
  have hg' : IsUnitMeasurable (fun x => g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow (fun x => (hgle x).trans (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))) hg.1 hg.2
  have hsum_le1 : ∀ x, f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) + g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) ≤ 1 := by
    intro x
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, pow_succ, mul_two, Nat.cast_add]
    exact add_le_add (hfle x) (hgle x)
  have hadd := hf'.add_of_le_one hg' hsum_le1
  have hnz := ennreal_two_pow_ne_zero (K₀ + 1)
  have hnt := ennreal_two_pow_ne_top (K₀ + 1)
  have hmul := IsNNMeas.const_mul ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) hnz hnt (IsNNMeas.of_unit hadd)
  have heq : (fun x => ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) *
      (f x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) + g x / ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞))) =
      fun x => f x + g x := by
    ext x; rw [← ENNReal.add_div, mul_comm, ENNReal.div_mul_cancel hnz hnt]
  rwa [heq] at hmul

lemma nnIntegral_add_bounded {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} {K₀ : ℕ}
    (hf : IsNNMeas f) (hg : IsNNMeas g)
    (hfle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) (hgle : ∀ x, g x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :
    nnIntegral μ (fun x => f x + g x) = nnIntegral μ f + nnIntegral μ g := by
  have hfg := IsNNMeas.add_bounded hf hg hfle hgle
  have hf1 : ∀ x, f x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x =>
    (hfle x).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))
  have hg1 : ∀ x, g x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x =>
    (hgle x).trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K₀))
  have hfg1 : ∀ x, f x + g x ≤ ((2 ^ (K₀ + 1) : ℕ) : ℝ≥0∞) := fun x => by
    rw [pow_succ, mul_two, Nat.cast_add]; exact add_le_add (hfle x) (hgle x)
  rw [nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hfg1 hfg.1 hfg.2,
      nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hf1 hf.1 hf.2,
      nnIntegral_eq_of_le_pow (K₀ := K₀ + 1) μ hg1 hg.1 hg.2, ← mul_add]
  congr 1
  simp_rw [ENNReal.add_div]
  refine probExpect_add_of_le_one μ
    (isUnitMeasurable_div_two_pow hf1 hf.1 hf.2)
    (isUnitMeasurable_div_two_pow hg1 hg.1 hg.2) fun x => ?_
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_of_le_mul (by simpa using hfg1 x)

lemma IsNNMeas.iSup {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, IsNNMeas (f n)) : IsNNMeas (fun x => ⨆ n, f n x) := by
  have hlt : ∀ c : ℝ≥0∞, MeasurableSet {x | c < ⨆ n, f n x} := fun c => by
    have : {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} := by ext x; simp [lt_iSup_iff]
    rw [this]; exact MeasurableSet.iUnion fun n => (hf n).2 c
  refine ⟨fun c => ?_, hlt⟩
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hct : c = ⊤
    · subst hct
      have heq : {x | (⊤ : ℝ≥0∞) ≤ ⨆ n, f n x} = ⋂ k : ℕ, {x | (k : ℝ≥0∞) < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter, top_le_iff]
        constructor
        · intro h k; rw [h]; exact ENNReal.natCast_lt_top k
        · intro h
          by_contra hne
          obtain ⟨k, hk⟩ := exists_nat_gt (⨆ n, f n x).toReal
          have hlt' : (⨆ n, f n x) < (k : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hk)).mpr hk
          exact not_lt_of_gt (h k) hlt'
      rw [heq]; exact MeasurableSet.iInter fun k => hlt (k : ℝ≥0∞)
    · have heq : {x | c ≤ ⨆ n, f n x} =
          ⋂ k : ℕ, {x | ENNReal.ofReal (c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < ⨆ n, f n x} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro hle k
          refine lt_of_lt_of_le ?_ hle
          have hpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
          have hlt_r : c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < c.toReal := by
            have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
            linarith
          calc ENNReal.ofReal (c.toReal - (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
              < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt_r
            _ = c := ENNReal.ofReal_toReal hct
        · intro hall
          by_contra hlt'
          push_neg at hlt'
          have hnt' : (⨆ n, f n x) ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt' le_top)
          have hgap : 0 < c.toReal - (⨆ n, f n x).toReal :=
            sub_pos.mpr ((ENNReal.toReal_lt_toReal hnt' hct).mpr hlt')
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
          have hspec := hall k
          have hle1 : (⨆ n, f n x) ≤ ENNReal.ofReal (c.toReal - 1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [← ENNReal.ofReal_toReal hnt']
            exact ENNReal.ofReal_le_ofReal (by
              have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
              rw [hcast]; linarith)
          exact not_lt_of_ge hle1 hspec
      rw [heq]; exact MeasurableSet.iInter fun k => hlt _

lemma nnIntegral_finset_sum_unit {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ I, IsUnitMeasurable (f i)) :
    IsNNMeas (fun x => ∑ i ∈ I, f i x) ∧
    nnIntegral μ (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, probExpect μ (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun c => by by_cases h : c = 0 <;> simp [h], fun c => by simp⟩, ?_⟩
    simpa using nnIntegral_zero μ
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, s.card + 1 ≤ 2 ^ K₀ :=
      ⟨s.card + 1, Nat.lt_two_pow_self.le⟩
    have hfa_le : ∀ x, f a x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x =>
      (hfa.1 x).trans (by exact_mod_cast Nat.one_le_two_pow)
    have hs_le : ∀ x, ∑ i ∈ s, f i x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := fun x => by
      calc ∑ i ∈ s, f i x ≤ ∑ _i ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1 x
        _ = (s.card : ℝ≥0∞) := by simp
        _ ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by exact_mod_cast (Nat.le_succ s.card).trans hK₀
    simp_rw [Finset.sum_insert ha]
    refine ⟨IsNNMeas.add_bounded (IsNNMeas.of_unit hfa) hih.1 hfa_le hs_le, ?_⟩
    rw [nnIntegral_add_bounded μ (IsNNMeas.of_unit hfa) hih.1 hfa_le hs_le,
      nnIntegral_eq_probExpect μ hfa, hih.2]

lemma nnIntegral_tsum_unit_nat {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, IsUnitMeasurable (f n)) :
    IsNNMeas (fun x => ∑' n : ℕ, f n x) ∧
    nnIntegral μ (fun x => ∑' n : ℕ, f n x) = ∑' n : ℕ, probExpect μ (f n) := by
  have hpart : ∀ N : ℕ, IsNNMeas (fun x => ∑ n ∈ Finset.range N, f n x) ∧
      nnIntegral μ (fun x => ∑ n ∈ Finset.range N, f n x) = ∑ n ∈ Finset.range N, probExpect μ (f n) :=
    fun N => nnIntegral_finset_sum_unit μ (Finset.range N) f (fun n _ => hf n)
  have heq : (fun x => ∑' n : ℕ, f n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x := by
    ext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  refine ⟨IsNNMeas.iSup (fun N => (hpart N).1), ?_⟩
  rw [nnIntegral_iSup_of_monotone μ (fun N => (hpart N).1) (fun N x => by
    rw [Finset.sum_range_succ]; exact le_self_add)]
  simp_rw [(hpart _).2]
  exact ENNReal.tsum_eq_iSup_nat.symm

lemma nnIntegral_tsum_unit_int {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : ℤ → α → ℝ≥0∞} (hf : ∀ k, IsUnitMeasurable (f k)) :
    IsNNMeas (fun x => ∑' k : ℤ, f k x) ∧
    nnIntegral μ (fun x => ∑' k : ℤ, f k x) = ∑' k : ℤ, probExpect μ (f k) := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  have hrew : (fun x => ∑' k : ℤ, f k x) = fun x => ∑' n : ℕ, f (e n) x := by
    ext x; exact (e.tsum_eq (fun k => f k x)).symm
  rw [hrew]
  have hnat := nnIntegral_tsum_unit_nat μ (fun n => hf (e n))
  refine ⟨hnat.1, hnat.2.trans (e.tsum_eq (fun k => probExpect μ (f k)))⟩

/-- 1D Lebesgue measure on `ℝ` defined as `∑' k : ℤ, unif01 ((· + k) ⁻¹' E)`. -/
noncomputable def leb1 (E : Set ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' E)

lemma leb1_empty : leb1 ∅ = 0 := by simp [leb1, unif01.empty]

lemma leb1_iUnion (f : ℕ → Set ℝ) (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Disjoint on f)) :
    leb1 (⋃ n, f n) = ∑' n, leb1 (f n) := by
  unfold leb1
  have hterm : ∀ k : ℤ,
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' ⋃ n, f n) =
      ∑' n : ℕ, unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' f n) := by
    intro k
    rw [Set.preimage_iUnion]
    refine unif01.m_iUnion _ (fun n =>
      (measurable_of_continuous_borel (continuous_id.add continuous_const)) (hf n)) ?_
    intro i j hij
    exact (hd hij).preimage _
  simp_rw [hterm]
  exact ENNReal.tsum_comm

lemma leb1_union_disjoint {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) : leb1 (s ∪ t) = leb1 s + leb1 t := by
  unfold leb1
  have hterm : ∀ k : ℤ,
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' (s ∪ t)) =
      unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' s) + unif01 ((fun u : ℝ => u + (k : ℝ)) ⁻¹' t) := by
    intro k
    rw [Set.preimage_union]
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact unif01.union_disjoint (hm hs) (hm ht) (hd.preimage _)
  simp_rw [hterm]
  exact ENNReal.tsum_add

lemma leb1_mono {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    leb1 s ≤ leb1 t := by
  unfold leb1
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact unif01.mono (hm hs) (hm ht) (Set.preimage_mono h)

lemma leb1_singleton (a : ℝ) : leb1 {a} = 0 := by
  unfold leb1
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  have hpre : (fun u : ℝ => u + (k : ℝ)) ⁻¹' {a} = {a - (k : ℝ)} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
  rw [hpre, unif01_singleton]

/-- Exact length formula for open intervals under 1D Lebesgue measure `leb1`. -/
lemma leb1_Ioo (a b : ℝ) : leb1 (Set.Ioo a b) = ENNReal.ofReal (b - a) := by
  by_cases hab : a < b
  · let k₀ : ℤ := Int.floor a
    let k₁ : ℤ := Int.floor b
    have hk01 : k₀ ≤ k₁ := Int.floor_mono hab.le
    have hpre : ∀ k : ℤ, (fun u : ℝ => u + (k : ℝ)) ⁻¹' Set.Ioo a b = Set.Ioo (a - k) (b - k) := by
      intro k; ext u; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    unfold leb1
    simp_rw [hpre, unif01_Ioo]
    rw [tsum_eq_sum (s := Finset.Icc k₀ k₁)]
    · -- Evaluate finite sum `∑_{k=k₀}^{k₁} ofReal (min 1 (b - k) - max 0 (a - k))`
      have hnn : ∀ k ∈ Finset.Icc k₀ k₁, 0 ≤ min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hka : (k : ℝ) ≤ b := le_trans (by exact_mod_cast hk.2) (Int.floor_le b)
        have hk0k : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hkb : a < (k : ℝ) + 1 := lt_of_lt_of_le (Int.lt_floor_add_one a) (by linarith)
        rcases le_total (1 : ℝ) (b - k) with h1 | h1 <;> rcases le_total (0 : ℝ) (a - k) with h2 | h2
        · rw [min_eq_left h1, max_eq_right h2]; linarith
        · rw [min_eq_left h1, max_eq_left h2]; linarith
        · rw [min_eq_right h1, max_eq_right h2]; linarith
        · rw [min_eq_right h1, max_eq_left h2]; linarith
      rw [← ENNReal.ofReal_sum_of_nonneg hnn]
      congr 1
      have htele : ∀ (m : ℕ) (k₀ : ℤ) (a b : ℝ),
          (k₀ : ℝ) ≤ a → a < (k₀ : ℝ) + 1 →
          (k₀ + m : ℝ) ≤ b → b < (k₀ + m : ℝ) + 1 → a ≤ b →
          ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)), (min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ))) = b - a := by
        intro m
        induction m with
        | zero =>
          intro k₀ a b ha1 ha2 hb1 hb2 _
          simp only [Nat.cast_zero, add_zero] at hb1 hb2 ⊢
          simp only [Finset.Icc_self, Finset.sum_singleton]
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        | succ m ih =>
          intro k₀ a b ha1 ha2 hb1 hb2 hab'
          have hle : k₀ ≤ k₀ + (m : ℤ) + 1 := by omega
          have hsplit : Finset.Icc k₀ (k₀ + ((m + 1 : ℕ) : ℤ)) =
              insert (k₀ + (m : ℤ) + 1) (Finset.Icc k₀ (k₀ + (m : ℤ))) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k₀ + (m : ℤ) + 1 ∉ Finset.Icc k₀ (k₀ + (m : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hlast : min 1 (b - ((k₀ + (m : ℤ) + 1 : ℤ) : ℝ)) - max 0 (a - ((k₀ + (m : ℤ) + 1 : ℤ) : ℝ)) =
              b - ((k₀ : ℝ) + (m : ℝ) + 1) := by
            push_cast at hb1 hb2 ⊢
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          have hprev : ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)), (min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ))) =
              ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
                (min 1 (((k₀ : ℝ) + (m : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ))) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Icc] at hk
            have hk_le : (k : ℝ) ≤ (k₀ : ℝ) + (m : ℝ) := by exact_mod_cast hk.2
            push_cast at hb1
            rw [min_eq_left (by linarith), min_eq_left (by linarith)]
          -- Better: directly split off the last element `k₀ + m` vs `k₀ + m + 1`!
          have hprev2 : ∑ k ∈ Finset.Icc k₀ (k₀ + (m : ℤ)),
              (min 1 (((k₀ : ℝ) + (m : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ))) =
              ((k₀ : ℝ) + (m : ℝ) + 1) - a := by
            cases m with
            | zero =>
              simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
              rw [min_eq_left (by linarith), max_eq_right (by linarith)]
              ring
            | succ m' =>
              -- Use IH on `(k₀, a, k₀ + m' + 1)`? Careful: `k₀ + m' + 1` is at upper endpoint!
              -- Even simpler: direct sum! For `k = k₀`: `1 - (a - k₀) = k₀ + 1 - a`; for `k₀ < k ≤ k₀ + m`: `1 - 0 = 1`!
              have hk0_mem : k₀ ∈ Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ)) := by
                rw [Finset.mem_Icc]; omega
              rw [← Finset.add_sum_erase _ _ hk0_mem]
              have ht0 : min 1 (((k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) + 1) - (k₀ : ℝ)) - max 0 (a - (k₀ : ℝ)) =
                  (k₀ : ℝ) + 1 - a := by
                push_cast; rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
              have hrest : ∀ k ∈ (Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ))).erase k₀,
                  min 1 (((k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) + 1) - (k : ℝ)) - max 0 (a - (k : ℝ)) = 1 := by
                intro k hk
                rw [Finset.mem_erase, Finset.mem_Icc] at hk
                have hk_ge : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : k₀ + 1 ≤ k)
                have hk_le : (k : ℝ) ≤ (k₀ : ℝ) + ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast hk.2.2
                rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
              rw [ht0, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hcard : ((Finset.Icc k₀ (k₀ + ((m' + 1 : ℕ) : ℤ))).erase k₀).card = m' + 1 := by
                rw [Finset.card_erase_of_mem hk0_mem, Int.card_Icc]
                omega
              rw [hcard]; push_cast; ring
          rw [hlast, hprev, hprev2]; ring
      have hm_eq : k₁ = k₀ + (((k₁ - k₀).toNat : ℕ) : ℤ) := by omega
      have hcast : ((k₀ : ℝ) + (((k₁ - k₀).toNat : ℕ) : ℝ)) = (k₁ : ℝ) := by exact_mod_cast hm_eq.symm
      rw [hm_eq]
      exact htele (k₁ - k₀).toNat k₀ a b (Int.floor_le a) (Int.lt_floor_add_one a)
        (by rw [hcast]; exact Int.floor_le b)
        (by rw [hcast]; exact Int.lt_floor_add_one b) hab.le
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hnonpos : min 1 (b - (k : ℝ)) - max 0 (a - (k : ℝ)) ≤ 0 := by
        rcases lt_or_ge k k₀ with hlt | hge
        · have hle : (k : ℝ) + 1 ≤ a := le_trans (by exact_mod_cast (by omega : k + 1 ≤ k₀)) (Int.floor_le a)
          have h1 : 1 ≤ max 0 (a - (k : ℝ)) := le_trans (by linarith) (le_max_right _ _)
          linarith [min_le_left (1 : ℝ) (b - (k : ℝ))]
        · have hgt : k₁ < k := by omega
          have hge' : b < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one b)
            (by exact_mod_cast (by omega : k₁ + 1 ≤ k))
          have h1 : min 1 (b - (k : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
          linarith [le_max_left (0 : ℝ) (a - (k : ℝ))]
      exact ENNReal.ofReal_of_nonpos hnonpos
  · push_neg at hab
    rw [Set.Ioo_eq_empty (not_lt.mpr hab), leb1_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hab)]

/-- Uniqueness of σ-finite Borel measures on `ℝ` proportional to `leb1` on all open intervals `Ioo`. -/
lemma leb1_ext_of_Ioo (ν : Set ℝ → ℝ≥0∞)
    (hν_empty : ν ∅ = 0)
    (hν_iUnion : ∀ f : ℕ → Set ℝ, (∀ n, MeasurableSet (f n)) →
      Pairwise (Disjoint on f) → ν (⋃ n, f n) = ∑' n, ν (f n))
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hIoo : ∀ a b : ℝ, ν (Set.Ioo a b) = c * ENNReal.ofReal (b - a)) :
    ∀ E : Set ℝ, MeasurableSet E → ν E = c * leb1 E := by
  intro E hE
  -- Restrict to `s_M = Ioo (-M) M` for `M ≥ 1` and normalize to `ProbMeas ℝ`
  have hbox : ∀ M : ℕ, 1 ≤ M → ν (E ∩ Set.Ioo (-(M : ℝ)) (M : ℝ)) =
      c * leb1 (E ∩ Set.Ioo (-(M : ℝ)) (M : ℝ)) := by
    intro M hM
    set sM : Set ℝ := Set.Ioo (-(M : ℝ)) (M : ℝ)
    have hsM : MeasurableSet sM := measurableSet_Ioo_real _ _
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have hlen : (M : ℝ) - (-(M : ℝ)) = 2 * (M : ℝ) := by ring
    have h2M_nz : ENNReal.ofReal (2 * (M : ℝ)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr h2M_pos)
    have h2M_nt : ENNReal.ofReal (2 * (M : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc2M_nz : c * ENNReal.ofReal (2 * (M : ℝ)) ≠ 0 := mul_ne_zero hc0 h2M_nz
    have hc2M_nt : c * ENNReal.ofReal (2 * (M : ℝ)) ≠ ⊤ := ENNReal.mul_ne_top hct h2M_nt
    let P₁ : ProbMeas ℝ :=
      { toFun := fun A => (c * ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * ν (A ∩ sM)
        empty := by simp [hν_empty]
        univ := by
          rw [Set.univ_inter, hIoo, hlen, ENNReal.inv_mul_cancel hc2M_nz hc2M_nt]
        m_iUnion := fun f hf hd => by
          rw [Set.iUnion_inter, hν_iUnion (fun n => f n ∩ sM) (fun n => (hf n).inter hsM)
            (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
            ENNReal.tsum_mul_left] }
    let P₂ : ProbMeas ℝ :=
      { toFun := fun A => (ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * leb1 (A ∩ sM)
        empty := by simp [leb1_empty]
        univ := by
          rw [Set.univ_inter, leb1_Ioo, hlen, ENNReal.inv_mul_cancel h2M_nz h2M_nt]
        m_iUnion := fun f hf hd => by
          rw [Set.iUnion_inter, leb1_iUnion (fun n => f n ∩ sM) (fun n => (hf n).inter hsM)
            (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left),
            ENNReal.tsum_mul_left] }
    have hPeq : P₁ E = P₂ E := by
      refine ProbMeas.ext_of_piSystem generateFrom_Ioo_real isPiSystem_Ioo_real ?_ E hE
      rintro _ ⟨⟨a, b⟩, rfl⟩
      have hinter : Set.Ioo a b ∩ sM = Set.Ioo (max a (-(M : ℝ))) (min b (M : ℝ)) := by
        ext x; simp [sM]; tauto
      change (c * ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * ν (Set.Ioo a b ∩ sM) =
        (ENNReal.ofReal (2 * (M : ℝ)))⁻¹ * leb1 (Set.Ioo a b ∩ sM)
      rw [hinter, hIoo, leb1_Ioo, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct),
        mul_comm c⁻¹, mul_assoc, ← mul_assoc c⁻¹, ENNReal.inv_mul_cancel hc0 hct, one_mul]
    have hmul := congrArg (fun z => (c * ENNReal.ofReal (2 * (M : ℝ))) * z) hPeq
    dsimp only [P₁, P₂] at hmul
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc2M_nz hc2M_nt, one_mul] at hmul
    rw [hmul, mul_assoc, ← mul_assoc (ENNReal.ofReal (2 * (M : ℝ))),
      ENNReal.mul_inv_cancel h2M_nz h2M_nt, one_mul]
  -- Monotone exhaustion `⋃ M : ℕ, E ∩ Ioo (-(M+1)) (M+1) = E`
  let g : ℕ → Set ℝ := fun M => E ∩ Set.Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)
  have hg_m : ∀ M, MeasurableSet (g M) := fun M => hE.inter (measurableSet_Ioo_real _ _)
  have hg_mono : Monotone g := by
    intro M₁ M₂ hle x ⟨hxE, h1, h2⟩
    have hcast : ((M₁ + 1 : ℕ) : ℝ) ≤ ((M₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hle 1
    exact ⟨hxE, by linarith, by linarith⟩
  have hg_union : (⋃ M : ℕ, g M) = E := by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo, g]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      obtain ⟨M, hM⟩ := exists_nat_gt |x|
      refine ⟨M, hx, ?_, ?_⟩
      · have := (abs_lt.mp hM).1; push_cast; linarith
      · have := (abs_lt.mp hM).2; push_cast; linarith
  have hν_sup : ∀ (μ' : Set ℝ → ℝ≥0∞),
      μ' ∅ = 0 →
      (∀ f : ℕ → Set ℝ, (∀ n, MeasurableSet (f n)) → Pairwise (Disjoint on f) → μ' (⋃ n, f n) = ∑' n, μ' (f n)) →
      μ' E = ⨆ M : ℕ, μ' (g M) := by
    intro μ' hμ'_empty hμ'_u
    let d : ℕ → Set ℝ := fun n => match n with | 0 => g 0 | k + 1 => g (k + 1) \ g k
    have hdm : ∀ n, MeasurableSet (d n) := by
      rintro (_ | k); exact hg_m 0; exact (hg_m (k + 1)).diff (hg_m k)
    have hdd : Pairwise (Disjoint on d) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      rcases j with _ | j
      · omega
      change Disjoint (d i) (d (j + 1))
      rw [Set.disjoint_left]; intro x hxi hxj
      have hsub : d i ⊆ g j := by
        rcases i with _ | i
        · exact hg_mono (Nat.zero_le j)
        · exact Set.diff_subset.trans (hg_mono (Nat.lt_succ_iff.mp hlt))
      exact hxj.2 (hsub hxi)
    have hdu : (⋃ n, d n) = E := by
      rw [← hg_union]; ext x; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨_ | n, hx⟩; exact ⟨0, hx⟩; exact ⟨n + 1, hx.1⟩
      · intro hx
        have hsp := Nat.find_spec hx
        rcases hn : Nat.find hx with _ | k
        · rw [hn] at hsp; exact ⟨0, hsp⟩
        · rw [hn] at hsp; exact ⟨k + 1, hsp, Nat.find_min hx (by omega)⟩
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), μ' (d n) = μ' (g N) := by
      intro N
      have hduN : (⋃ n ∈ Finset.range (N + 1), d n) = g N := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨n, hn, hxn⟩
          rcases n with _ | k
          · exact hg_mono (Nat.zero_le N) hxn
          · exact hg_mono (by omega) hxn.1
        · intro hx
          have hex : ∃ n, x ∈ g n := ⟨N, hx⟩
          have hsp := Nat.find_spec hex
          have hnle : Nat.find hex ≤ N := Nat.find_min' hex hx
          rcases hn0 : Nat.find hex with _ | k
          · rw [hn0] at hsp; exact ⟨0, by omega, hsp⟩
          · rw [hn0] at hsp; exact ⟨k + 1, by omega, hsp, Nat.find_min hex (by omega)⟩
      let eN : ℕ → Set ℝ := fun n => if n < N + 1 then d n else ∅
      have heNm : ∀ n, MeasurableSet (eN n) := fun n => by
        dsimp only [eN]; split_ifs; exact hdm n; exact MeasurableSet.empty
      have heNd : Pairwise (Disjoint on eN) := by
        intro i j hij
        change Disjoint (if i < N + 1 then d i else ∅) (if j < N + 1 then d j else ∅)
        split_ifs with h1 h2
        · exact hdd hij
        · exact disjoint_empty _
        · exact empty_disjoint _
        · exact disjoint_empty _
      have heNu : (⋃ n, eN n) = g N := by
        rw [← hduN]; ext x; simp only [Set.mem_iUnion, Finset.mem_range, eN]
        constructor
        · rintro ⟨n, hxn⟩
          by_cases h : n < N + 1
          · rw [if_pos h] at hxn; exact ⟨n, h, hxn⟩
          · rw [if_neg h] at hxn; exact hxn.elim
        · rintro ⟨n, hn, hxn⟩; exact ⟨n, by rwa [if_pos hn]⟩
      rw [← heNu, hμ'_u eN heNm heNd]
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [eN]; rw [if_pos (Finset.mem_range.mp hn)]
      · intro n hn
        dsimp only [eN]; rw [if_neg (by simpa using hn)]; exact hμ'_empty
    rw [← hdu, hμ'_u d hdm hdd, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun N => ?_
      rcases N with _ | N
      · simp
      · rw [hpart N]; exact le_iSup (fun M => μ' (g M)) N
    · refine iSup_le fun N => ?_
      rw [← hpart N]; exact le_iSup (fun K => ∑ n ∈ Finset.range K, μ' (d n)) (N + 1)
  rw [hν_sup ν hν_empty hν_iUnion, hν_sup leb1 leb1_empty leb1_iUnion, ENNReal.mul_iSup]
  refine iSup_congr fun M => ?_
  exact hbox (M + 1) (Nat.succ_pos M)

lemma leb1_add_right (t : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => x + t) ⁻¹' E) = leb1 E := by
  have hm : Measurable (fun x : ℝ => x + t) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  have h := leb1_ext_of_Ioo (fun A => leb1 ((fun x : ℝ => x + t) ⁻¹' A))
    (by simp [leb1_empty])
    (fun f hf hd => by
      dsimp only
      rw [Set.preimage_iUnion]
      exact leb1_iUnion _ (fun n => hm (hf n)) (fun i j hij => (hd hij).preimage _))
    1 one_ne_zero ENNReal.one_ne_top
    (fun a b => by
      dsimp only
      have hpre : (fun x : ℝ => x + t) ⁻¹' Set.Ioo a b = Set.Ioo (a - t) (b - t) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hpre, leb1_Ioo, one_mul]; congr 1; ring)
    E hE
  simpa using h

lemma leb1_mul_left {c : ℝ} (hc : c ≠ 0) {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => c * x) ⁻¹' E) = ENNReal.ofReal |c|⁻¹ * leb1 E := by
  have hm : Measurable (fun x : ℝ => c * x) :=
    measurable_of_continuous_borel (continuous_const.mul continuous_id)
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hcinv_pos : 0 < |c|⁻¹ := inv_pos.mpr habs_pos
  have hcnz : ENNReal.ofReal |c|⁻¹ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hcinv_pos)
  refine leb1_ext_of_Ioo (fun A => leb1 ((fun x : ℝ => c * x) ⁻¹' A))
    (by simp [leb1_empty])
    (fun f hf hd => by
      dsimp only
      rw [Set.preimage_iUnion]
      exact leb1_iUnion _ (fun n => hm (hf n)) (fun i j hij => (hd hij).preimage _))
    (ENNReal.ofReal |c|⁻¹) hcnz ENNReal.ofReal_ne_top
    (fun a b => ?_) E hE
  dsimp only
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpre : (fun x : ℝ => c * x) ⁻¹' Set.Ioo a b = Set.Ioo (b / c) (a / c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨(div_lt_iff_of_neg hneg).mpr (by linarith), (lt_div_iff_of_neg hneg).mpr (by linarith)⟩
      · intro ⟨h1, h2⟩
        exact ⟨by have := (lt_div_iff_of_neg hneg).mp h2; linarith,
               by have := (div_lt_iff_of_neg hneg).mp h1; linarith⟩
    rw [hpre, leb1_Ioo, ← ENNReal.ofReal_mul hcinv_pos.le]
    congr 1
    rw [abs_of_neg hneg]
    field_simp [hc]; ring
  · have hpre : (fun x : ℝ => c * x) ⁻¹' Set.Ioo a b = Set.Ioo (a / c) (b / c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hpos).mpr (by linarith), (lt_div_iff₀ hpos).mpr (by linarith)⟩
      · intro ⟨h1, h2⟩
        exact ⟨by have := (div_lt_iff₀ hpos).mp h1; linarith,
               by have := (lt_div_iff₀ hpos).mp h2; linarith⟩
    rw [hpre, leb1_Ioo, ← ENNReal.ofReal_mul hcinv_pos.le]
    congr 1
    rw [abs_of_pos hpos]
    field_simp [hc]

lemma leb1_neg {E : Set ℝ} (hE : MeasurableSet E) :
    leb1 ((fun x : ℝ => -x) ⁻¹' E) = leb1 E := by
  have heq : (fun x : ℝ => -x) = fun x : ℝ => (-1 : ℝ) * x := by ext x; ring
  rw [heq, leb1_mul_left (by norm_num) hE]
  simp

/-- 1D nonnegative Lebesgue integral `∫_ℝ f(x) dx` via `∑' k : ℤ, nnIntegral unif01 (f(· + k))`. -/
noncomputable def leb1Int (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℤ, nnIntegral unif01 (fun u => f (u + (k : ℝ)))

lemma leb1Int_mono {f g : ℝ → ℝ≥0∞} (hf : IsNNMeas f) (hg : IsNNMeas g) (hle : ∀ x, f x ≤ g x) :
    leb1Int f ≤ leb1Int g := by
  unfold leb1Int
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact nnIntegral_mono unif01 (hf.comp hm).1 (hf.comp hm).2 (hg.comp hm).1 (hg.comp hm).2 fun u => hle _

lemma leb1Int_indicator_one {E : Set ℝ} (hE : MeasurableSet E) :
    leb1Int (fun x => if x ∈ E then (1 : ℝ≥0∞) else 0) = leb1 E := by
  unfold leb1Int leb1
  refine tsum_congr fun k => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  simpa [Set.mem_preimage] using nnIntegral_indicator_one unif01 (hm hE)

lemma leb1Int_congr {f g : ℝ → ℝ≥0∞} (h : ∀ x, f x = g x) : leb1Int f = leb1Int g := by
  have hfun : f = g := funext h
  rw [hfun]

lemma leb1Int_eq_iSup_dyadic {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int f =
      ⨆ K : ℕ, ((2 ^ K : ℕ) : ℝ≥0∞) *
        ⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            leb1 {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := by
  unfold leb1Int
  have hKmono : ∀ k : ℤ, Monotone (fun K : ℕ =>
      ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect unif01 (fun u => min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact monotone_nat_of_le_succ fun K => nnIntegral_mono_step_K unif01 (hf.comp hm) K
  simp_rw [nnIntegral]
  rw [ennreal_tsum_iSup_of_monotone hKmono]
  refine iSup_congr fun K => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hnmono : ∀ k : ℤ, Monotone (fun n : ℕ =>
      dyadicL n unif01 (fun u => min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    have hunit := isUnitMeasurable_min_one_div_two_pow K (hf.comp hm).1 (hf.comp hm).2
    exact monotone_nat_of_le_succ fun n => dyadicL_mono_step n unif01 hunit
  simp_rw [probExpect]
  rw [ennreal_tsum_iSup_of_monotone hnmono]
  refine iSup_congr fun n => ?_
  unfold dyadicL
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum (s := Finset.range (2 ^ n)) fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

lemma leb1Int_add_right (t : ℝ) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (x + t)) = leb1Int f := by
  have hm : Measurable (fun x : ℝ => x + t) :=
    measurable_of_continuous_borel (continuous_id.add (continuous_const (y := t)))
  rw [leb1Int_eq_iSup_dyadic (hf.comp hm), leb1Int_eq_iSup_dyadic hf]
  refine iSup_congr fun K => congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) ?_
  refine iSup_congr fun n => congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hunit := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hset : {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (x + t) / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      (fun x : ℝ => x + t) ⁻¹' {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl
  rw [hset]
  exact leb1_add_right t (hunit.2.1 _)

lemma leb1Int_mul_left {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (c * x)) = ENNReal.ofReal |c|⁻¹ * leb1Int f := by
  have hm : Measurable (fun x : ℝ => c * x) :=
    measurable_of_continuous_borel ((continuous_const (y := c)).mul continuous_id)
  rw [leb1Int_eq_iSup_dyadic (hf.comp hm), leb1Int_eq_iSup_dyadic hf, ENNReal.mul_iSup]
  refine iSup_congr fun K => ?_
  conv_rhs => rw [mul_left_comm, ENNReal.mul_iSup]
  refine congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) (iSup_congr fun n => ?_)
  conv_rhs => rw [mul_left_comm, Finset.mul_sum]
  refine congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hunit := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
  have hset : {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (c * x) / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      (fun x : ℝ => c * x) ⁻¹' {x : ℝ | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} := rfl
  rw [hset]
  exact leb1_mul_left hc (hunit.2.1 _)

lemma leb1Int_neg {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => f (-x)) = leb1Int f := by
  have heq : (fun x : ℝ => f (-x)) = fun x : ℝ => f ((-1 : ℝ) * x) := by ext x; ring_nf
  rw [heq, leb1Int_mul_left (by norm_num) hf, abs_neg, abs_one, inv_one, ENNReal.ofReal_one, one_mul]

lemma leb1Int_iSup_of_monotone {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ n, IsNNMeas (f n))
    (hmono : ∀ n x, f n x ≤ f (n + 1) x) :
    leb1Int (fun x => ⨆ n, f n x) = ⨆ n, leb1Int (f n) := by
  unfold leb1Int
  have hinner : ∀ k : ℤ, nnIntegral unif01 (fun u => ⨆ n, f n (u + (k : ℝ))) =
      ⨆ n, nnIntegral unif01 (fun u => f n (u + (k : ℝ))) := by
    intro k
    have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
      measurable_of_continuous_borel (continuous_id.add continuous_const)
    exact nnIntegral_iSup_of_monotone unif01 (fun n => (hf n).comp hm) fun n u => hmono n _
  simp_rw [hinner]
  refine ennreal_tsum_iSup_of_monotone fun k => monotone_nat_of_le_succ fun n => ?_
  have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
    measurable_of_continuous_borel (continuous_id.add continuous_const)
  exact nnIntegral_mono unif01 ((hf n).comp hm).1 ((hf n).comp hm).2
    ((hf (n + 1)).comp hm).1 ((hf (n + 1)).comp hm).2 fun u => hmono n _

lemma leb1Int_const_mul (c : ℝ≥0∞) (hct : c ≠ ⊤) {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    leb1Int (fun x => c * f x) = c * leb1Int f := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : leb1Int (fun _ : ℝ => (0 : ℝ≥0∞)) = 0 := by
      unfold leb1Int; simp [nnIntegral_zero]
    simpa using h0
  · -- Prove via `nnIntegral_const_mul_ofReal` on truncations `min (2^M) f` and MCT
    have htrunc : ∀ M : ℕ, leb1Int (fun x => c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) =
        c * leb1Int (fun x => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) := by
      intro M
      unfold leb1Int
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add continuous_const)
      have hfk : IsNNMeas (fun u : ℝ => f (u + (k : ℝ))) := hf.comp hm
      let g : ℝ → ℝ := fun u => (min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))).toReal
      have hg_eq : ∀ u, ENNReal.ofReal (g u) = min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) := fun u =>
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _))
      have hg_meas : Measurable g := by
        show @Measurable ℝ ℝ instMeasurableSpaceReal (borelMS ℝ) g
        rw [generateFrom_Ioo_real]
        refine measurable_generateFrom ?_
        rintro _ ⟨⟨a, b⟩, rfl⟩
        have hgt : MeasurableSet (g ⁻¹' Set.Ioi a) := by
          by_cases ha : a < 0
          · have : g ⁻¹' Set.Ioi a = Set.univ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
              exact lt_of_lt_of_le ha ENNReal.toReal_nonneg
            rw [this]; exact MeasurableSet.univ
          · push_neg at ha
            have heq : g ⁻¹' Set.Ioi a = {u | ENNReal.ofReal a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} := by
              ext u; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_setOf_eq, g]
              have hnt : min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) ≠ ⊤ :=
                ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _)
              rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hnt, ENNReal.toReal_ofReal ha]
            rw [heq]
            have hlt : {u | ENNReal.ofReal a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} =
                {u | ENNReal.ofReal a < ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {u | ENNReal.ofReal a < f (u + (k : ℝ))} := by
              ext u; simp
            rw [hlt]
            exact (MeasurableSet.const _).inter (hfk.2 _)
        have hlt_b : MeasurableSet (g ⁻¹' Set.Iio b) := by
          by_cases hb : b ≤ 0
          · have : g ⁻¹' Set.Iio b = ∅ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
              exact le_trans hb ENNReal.toReal_nonneg
            rw [this]; exact MeasurableSet.empty
          · push_neg at hb
            have heq : g ⁻¹' Set.Iio b = {u | ENNReal.ofReal b ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))}ᶜ := by
              ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_compl_iff, Set.mem_setOf_eq, not_le, g]
              have hnt : min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) ≠ ⊤ :=
                ne_top_of_le_ne_top (ennreal_two_pow_ne_top M) (min_le_left _ _)
              rw [← ENNReal.toReal_lt_toReal hnt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb.le]
            rw [heq]
            have hle : {u | ENNReal.ofReal b ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ)))} =
                {u | ENNReal.ofReal b ≤ ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {u | ENNReal.ofReal b ≤ f (u + (k : ℝ))} := by
              ext u; simp
            rw [hle]
            exact ((MeasurableSet.const _).inter (hfk.1 _)).compl
        have heq : g ⁻¹' Set.Ioo a b = (g ⁻¹' Set.Ioi a) ∩ (g ⁻¹' Set.Iio b) := by ext u; simp [Set.mem_Ioo]
        rw [heq]; exact hgt.inter hlt_b
      have hg_nn : ∀ u, 0 ≤ g u := fun _ => ENNReal.toReal_nonneg
      have hg_le : ∀ u, g u ≤ ((2 ^ M : ℕ) : ℝ) := fun u => by
        have h := ENNReal.toReal_mono (ennreal_two_pow_ne_top M) (min_le_left ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))))
        simpa [g] using h
      have hcg : ∀ u, c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f (u + (k : ℝ))) = ENNReal.ofReal (c.toReal * g u) := fun u => by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct, hg_eq]
      simp_rw [hcg, ← hg_eq]
      rw [nnIntegral_const_mul_ofReal unif01 ENNReal.toReal_nonneg hg_meas (by positivity) hg_nn hg_le,
        ENNReal.ofReal_toReal hct]
    have hmin_meas : ∀ M : ℕ, IsNNMeas (fun x => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) := fun M => by
      refine ⟨fun a => ?_, fun a => ?_⟩
      · have : {x | a ≤ min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)} =
            {x | a ≤ ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {x | a ≤ f x} := by ext x; simp
        rw [this]
        exact (MeasurableSet.const _).inter (hf.1 a)
      · have : {x | a < min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)} =
            {x | a < ((2 ^ M : ℕ) : ℝ≥0∞)} ∩ {x | a < f x} := by ext x; simp
        rw [this]
        exact (MeasurableSet.const _).inter (hf.2 a)
    have hsup_eq : ∀ x, (⨆ M : ℕ, min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) = f x := by
      intro x
      apply le_antisymm (iSup_le fun _ => min_le_right _ _)
      refine le_of_forall_lt fun b hb => ?_
      have hbt : b ≠ ⊤ := ne_top_of_lt hb
      obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
      have hbM : b < ((2 ^ M : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (hM.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))
      exact lt_of_lt_of_le (lt_min hbM hb) (le_iSup (fun M : ℕ => min ((2 ^ M : ℕ) : ℝ≥0∞) (f x)) M)
    have hcm_eq : (fun x => c * f x) = fun x => ⨆ M : ℕ, c * min ((2 ^ M : ℕ) : ℝ≥0∞) (f x) := by
      ext x; rw [← ENNReal.mul_iSup, hsup_eq]
    have hf_eq : f = fun x => ⨆ M : ℕ, min ((2 ^ M : ℕ) : ℝ≥0∞) (f x) := by
      ext x; exact (hsup_eq x).symm
    conv_lhs => rw [hcm_eq]
    rw [leb1Int_iSup_of_monotone (fun M => (hmin_meas M).const_mul c hc0 hct)
      (fun M x => mul_le_mul_right (min_le_min_right (f x) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))) c)]
    simp_rw [htrunc]
    rw [← ENNReal.mul_iSup, ← leb1Int_iSup_of_monotone hmin_meas
      (fun M x => min_le_min_right (f x) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))),
      ← hf_eq]

lemma leb1Int_def (f : ℝ → ℝ≥0∞) :
    leb1Int f = ∑' k : ℤ, nnIntegral unif01 (fun u => f (u + (k : ℝ))) := rfl

lemma leb1Int_zero : leb1Int (fun _ : ℝ => (0 : ℝ≥0∞)) = 0 := by
  rw [leb1Int_def]; simp [nnIntegral_zero]

attribute [irreducible] leb1 leb1Int

/-- 2D iterated Lebesgue integral `∫_ℝ (∫_ℝ F(x, y) dy) dx`. -/
noncomputable def leb2Int (F : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  leb1Int (fun x => leb1Int (fun y => F (x, y)))

lemma leb2Int_def (F : ℝ × ℝ → ℝ≥0∞) :
    leb2Int F = leb1Int (fun x => leb1Int (fun y => F (x, y))) := rfl

lemma leb1Int_slice_isNNMeas {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    IsNNMeas (fun x => leb1Int (fun y => F (x, y))) := by
  have heq : (fun x => leb1Int (fun y => F (x, y))) =
      fun x => ∑' m : ℤ, probExpect unif01 (fun v => F (x, v + (m : ℝ))) := by
    ext x
    rw [leb1Int_def]
    refine tsum_congr fun m => ?_
    have hm : Measurable (fun v : ℝ => (x, v + (m : ℝ))) :=
      (measurable_const (a := x)).prodMk (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ)))))
    exact nnIntegral_eq_probExpect unif01 (hF.comp hm)
  rw [heq]
  have hm_shift : ∀ m : ℤ, IsUnitMeasurable (fun x : ℝ => probExpect unif01 (fun v => F (x, v + (m : ℝ)))) := by
    intro m
    have hshift : Measurable (fun p : ℝ × ℝ => (p.1, p.2 + (m : ℝ))) :=
      measurable_fst.prodMk ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ))))).comp measurable_snd)
    have hFm : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.1, p.2 + (m : ℝ))) := hF.comp hshift
    exact isUnitMeasurable_probExpect_right unif01 hFm
  exact (nnIntegral_tsum_unit_int unif01 hm_shift).1

/-- 2D Tonelli theorem for `[0, 1]`-valued measurable functions on `ℝ × ℝ`. -/
lemma leb2Int_swap {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int F = leb2Int (fun p => F (p.2, p.1)) := by
  have h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, IsUnitMeasurable G →
      leb2Int G = ∑' k : ℤ, ∑' m : ℤ,
        probExpect (prodProb unif01 unif01) (fun p => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) := by
    intro G hG
    rw [leb2Int_def, leb1Int_def]
    refine tsum_congr fun k => ?_
    have hinner : (fun u : ℝ => leb1Int (fun y => G (u + (k : ℝ), y))) =
        fun u : ℝ => ∑' m : ℤ, probExpect unif01 (fun v => G (u + (k : ℝ), v + (m : ℝ))) := by
      ext u; rw [leb1Int_def]; refine tsum_congr fun m => ?_
      have hm : Measurable (fun v : ℝ => (u + (k : ℝ), v + (m : ℝ))) :=
        (measurable_const (a := u + (k : ℝ))).prodMk (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ)))))
      exact nnIntegral_eq_probExpect unif01 (hG.comp hm)
    rw [hinner]
    have hkm : ∀ m : ℤ, IsUnitMeasurable (fun u : ℝ => probExpect unif01 (fun v => G (u + (k : ℝ), v + (m : ℝ)))) := by
      intro m
      have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
        ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))).comp measurable_fst).prodMk
        ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ))))).comp measurable_snd)
      have hGm : IsUnitMeasurable (fun p : ℝ × ℝ => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) := hG.comp hmap
      exact isUnitMeasurable_probExpect_right unif01 hGm
    rw [(nnIntegral_tsum_unit_int unif01 hkm).2]
    refine tsum_congr fun m => ?_
    have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
      ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))).comp measurable_fst).prodMk
      ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ))))).comp measurable_snd)
    have hGm : IsUnitMeasurable (fun p : ℝ × ℝ => G (p.1 + (k : ℝ), p.2 + (m : ℝ))) := hG.comp hmap
    exact (probExpect_prodProb unif01 unif01 hGm).symm
  rw [h1 F hF, h1 (fun p => F (p.2, p.1)) (hF.comp measurable_swap)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => tsum_congr fun k => ?_
  have hmap1 : Measurable (fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (m : ℝ))) :=
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))).comp measurable_fst).prodMk
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ))))).comp measurable_snd)
  have hmap2 : Measurable (fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2 + (k : ℝ))) :=
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (m : ℝ))))).comp measurable_fst).prodMk
    ((measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))).comp measurable_snd)
  have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.1 + (k : ℝ), p.2 + (m : ℝ))) := hF.comp hmap1
  have hF2 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2 + (k : ℝ), p.1 + (m : ℝ))) := (hF.comp measurable_swap).comp hmap2
  rw [probExpect_prodProb_symm unif01 unif01 hF1, probExpect_prodProb unif01 unif01 hF2]

attribute [irreducible] leb2Int

lemma leb2Int_shear_vert (β : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (p.1, p.2 + β * p.1)) = leb2Int F := by
  rw [leb2Int_def, leb2Int_def]
  refine leb1Int_congr fun x => ?_
  have hm : Measurable (fun y : ℝ => (x, y)) := (measurable_const (a := x)).prodMk measurable_id
  exact leb1Int_add_right (β * x) ((IsNNMeas.of_unit hF).comp hm)

lemma leb2Int_shear_horiz (α : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (p.1 + α * p.2, p.2)) = leb2Int F := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 + α * p.2, p.2)) :=
    (measurable_add_real measurable_fst (measurable_const_mul_real α measurable_snd)).prodMk measurable_snd
  rw [leb2Int_swap (hF.comp hm), leb2Int_swap hF]
  have hFs : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) := hF.comp measurable_swap
  exact leb2Int_shear_vert α hFs

lemma leb2Int_squeeze {c : ℝ} (hc : c ≠ 0) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (c * p.1, c⁻¹ * p.2)) = leb2Int F := by
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hinner : ∀ x : ℝ, leb1Int (fun y => F (c * x, c⁻¹ * y)) =
      ENNReal.ofReal |c| * leb1Int (fun y => F (c * x, y)) := by
    intro x
    have hm_slice : Measurable (fun y : ℝ => (c * x, y)) :=
      (measurable_const (a := c * x)).prodMk measurable_id
    have h := leb1Int_mul_left hc' ((IsNNMeas.of_unit hF).comp hm_slice)
    simpa only [abs_inv, inv_inv] using h
  rw [leb2Int_def, leb2Int_def]
  rw [leb1Int_congr hinner]
  have hslice_m : IsNNMeas (fun x => leb1Int (fun y => F (c * x, y))) :=
    (leb1Int_slice_isNNMeas hF).comp (measurable_const_mul_real c measurable_id)
  rw [leb1Int_const_mul (ENNReal.ofReal |c|) ENNReal.ofReal_ne_top hslice_m,
    leb1Int_mul_left hc (leb1Int_slice_isNNMeas hF), ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg c), mul_inv_cancel₀ (abs_ne_zero.mpr hc),
    ENNReal.ofReal_one, one_mul]

lemma leb2Int_neg_fst {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (-p.1, p.2)) = leb2Int F := by
  rw [leb2Int_def, leb2Int_def]
  exact leb1Int_neg (leb1Int_slice_isNNMeas hF)

/-- Exact 2D rotation invariance of 2D Lebesgue measure via Paeth's 3-shear factorization. -/
lemma leb2Int_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (c * p.1 - s * p.2, s * p.1 + c * p.2)) = leb2Int F := by
  by_cases hc : c = 0
  · subst hc
    have hs2 : s ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · have heq : (fun p : ℝ × ℝ => F (0 * p.1 - 1 * p.2, 1 * p.1 + 0 * p.2)) =
          fun p => F (-p.2, p.1) := by ext ⟨x, y⟩; ring_nf
      rw [heq]
      have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (-p.1, p.2)) :=
        hF.comp ((measurable_neg_real measurable_fst).prodMk measurable_snd)
      rw [← leb2Int_swap hF1]
      exact leb2Int_neg_fst hF
    · have heq : (fun p : ℝ × ℝ => F (0 * p.1 - (-1) * p.2, (-1) * p.1 + 0 * p.2)) =
          fun p => F (p.2, -p.1) := by ext ⟨x, y⟩; ring_nf
      rw [heq]
      have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) := hF.comp measurable_swap
      have hF2 : (fun p : ℝ × ℝ => F (p.2, -p.1)) = fun p => (fun q : ℝ × ℝ => F (q.2, q.1)) (-p.1, p.2) := rfl
      rw [hF2, leb2Int_neg_fst hF1, ← leb2Int_swap hF]
  · set G₁ : ℝ × ℝ → ℝ≥0∞ := fun p => F (p.1, p.2 + (s / c) * p.1)
    set G₂ : ℝ × ℝ → ℝ≥0∞ := fun p => G₁ (c * p.1, c⁻¹ * p.2)
    have hG1 : IsUnitMeasurable G₁ :=
      hF.comp (measurable_fst.prodMk (measurable_add_real measurable_snd (measurable_const_mul_real (s / c) measurable_fst)))
    have hG2 : IsUnitMeasurable G₂ :=
      hG1.comp ((measurable_const_mul_real c measurable_fst).prodMk (measurable_const_mul_real c⁻¹ measurable_snd))
    have hcomp : (fun p : ℝ × ℝ => F (c * p.1 - s * p.2, s * p.1 + c * p.2)) =
        fun p => G₂ (p.1 + (-(s / c)) * p.2, p.2) := by
      ext ⟨x, y⟩
      simp only [G₂, G₁]
      congr 1; ext
      · field_simp [hc]; ring
      · have h1 : c⁻¹ * y + s / c * (c * (x + -(s / c) * y)) = s * x + ((1 - s ^ 2) / c) * y := by
          field_simp [hc]; ring
        have h2 : 1 - s ^ 2 = c ^ 2 := by linarith
        rw [h1, h2]
        field_simp [hc]
    rw [hcomp, leb2Int_shear_horiz (-(s / c)) hG2, leb2Int_squeeze hc hG1, leb2Int_shear_vert (s / c) hF]

/-! ### Exact Standard Normal Probability Measure `stdNormalProb` and `noiseProb` -/

/-- Unnormalized Gaussian kernel `exp(-x² / 2)`. -/
noncomputable def gaussKernel (x : ℝ) : ℝ := expReal (-(x ^ 2) / 2)

lemma gaussKernel_pos (x : ℝ) : 0 < gaussKernel x := expReal_pos _

lemma gaussKernel_le_one (x : ℝ) : gaussKernel x ≤ 1 := by
  unfold gaussKernel
  rw [← expReal_zero]
  exact expReal_mono (by nlinarith [sq_nonneg x])

lemma gaussKernel_continuous : Continuous gaussKernel :=
  expReal_continuous.comp ((continuous_pow 2).neg.div_const 2)

lemma gaussKernel_measurable : Measurable gaussKernel :=
  measurable_of_continuous_borel gaussKernel_continuous

lemma gaussKernel_neg (x : ℝ) : gaussKernel (-x) = gaussKernel x := by
  simp [gaussKernel]

/-- Exact Gaussian normalizing constant `Z = ∫_ℝ exp(-x² / 2) dx`. -/
noncomputable def gaussZ : ℝ≥0∞ :=
  leb1Int (fun x => ENNReal.ofReal (gaussKernel x))

lemma gaussZ_pos : 0 < gaussZ := by
  unfold gaussZ; rw [leb1Int_def]
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (expReal (-1 / 2)) := ENNReal.ofReal_pos.mpr (expReal_pos _)
    _ = nnIntegral unif01 (fun _ => ENNReal.ofReal (expReal (-1 / 2))) :=
        (nnIntegral_const_ofReal unif01 (expReal_pos _).le).symm
    _ ≤ nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + ((0 : ℤ) : ℝ)))) := by
        have hm1 := ofReal_measurable_level_sets (h := fun _ : ℝ => expReal (-1 / 2)) measurable_const
        have hm2 := ofReal_measurable_level_sets (h := fun u : ℝ => gaussKernel (u + ((0 : ℤ) : ℝ)))
          (gaussKernel_measurable.comp (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := ((0 : ℤ) : ℝ))))))
        let f1 : ℝ → ℝ≥0∞ := fun u => if u ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (expReal (-1 / 2)) else 0
        have hf1_eq : nnIntegral unif01 (fun _ => ENNReal.ofReal (expReal (-1 / 2))) = nnIntegral unif01 f1 := by
          refine nnIntegral_congr_ae unif01 hm1.1 hm1.2
            (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
            (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2
            (measurableSet_Icc_real 0 1) unif01_Icc01_compl fun u hu => by dsimp only [f1]; rw [if_pos hu]
        rw [hf1_eq]
        refine nnIntegral_mono unif01
          (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
          (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2 hm2.1 hm2.2 fun u => ?_
        dsimp only [f1]; split_ifs with hu
        · apply ENNReal.ofReal_le_ofReal
          simp only [Int.cast_zero, add_zero, gaussKernel]
          apply expReal_mono
          have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
          linarith
        · exact zero_le _
    _ ≤ ∑' k : ℤ, nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) :=
        ENNReal.le_tsum (0 : ℤ)

lemma gaussZ_ne_zero : gaussZ ≠ 0 := ne_of_gt gaussZ_pos

lemma ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun M => g 0 + ∑ n ∈ Finset.range M, g (n + 1)) N
  · refine iSup_le fun N => ?_
    rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun M => ∑ n ∈ Finset.range M, g n) (N + 1)

lemma gaussZ_ne_top : gaussZ ≠ ⊤ := by
  have hdom : ∀ x : ℝ, gaussKernel x ≤ expReal (1 / 2) * expReal (-|x|) := by
    intro x
    rw [← expReal_add]
    apply expReal_mono
    have hsq : (|x| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have hxx : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith
  have hterm : ∀ k : ℤ, nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) ≤
      ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) := by
    intro k
    have hm1 := ofReal_measurable_level_sets (h := fun u : ℝ => gaussKernel (u + (k : ℝ)))
      (gaussKernel_measurable.comp (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))))
    have hm2 := ofReal_measurable_level_sets
      (h := fun _ : ℝ => expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) measurable_const
    let g1 : ℝ → ℝ≥0∞ := fun u => if u ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0
    have hg1_eq : nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) = nnIntegral unif01 g1 := by
      refine nnIntegral_congr_ae unif01 hm1.1 hm1.2
        (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
        (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2
        (measurableSet_Icc_real 0 1) unif01_Icc01_compl fun u hu => by dsimp only [g1]; rw [if_pos hu]
    rw [hg1_eq, ← nnIntegral_const_ofReal unif01 (mul_nonneg (expReal_pos _).le (expReal_pos _).le)]
    refine nnIntegral_mono unif01
      (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
      (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2 hm2.1 hm2.2 fun u => ?_
    dsimp only [g1]; split_ifs with hu
    · apply ENNReal.ofReal_le_ofReal
      refine (hdom (u + (k : ℝ))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (expReal_pos _).le
      apply expReal_mono
      have habs : (k.natAbs : ℝ) - 1 ≤ |u + (k : ℝ)| := by
        have hkabs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have htri := abs_sub_abs_le_abs_sub (k : ℝ) (-u)
        simp only [sub_neg_eq_add, abs_neg] at htri
        rw [add_comm, hkabs, abs_of_nonneg hu.1] at htri
        linarith [hu.2]
      linarith
    · exact zero_le _
  have hsum_le : gaussZ ≤ ∑' k : ℤ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) := by
    unfold gaussZ; rw [leb1Int_def]; exact ENNReal.tsum_le_tsum hterm
  have hgeom_r : expReal (-1) < 1 :=
    calc expReal (-1) < expReal 0 := expReal_strictMono (by norm_num)
      _ = 1 := expReal_zero
  have hnat_sum : (∑' n : ℕ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))) < ⊤ := by
    have hpow : ∀ n : ℕ, expReal (1 / 2) * expReal (-(n : ℝ) + 1) =
        expReal (3 / 2) * (expReal (-1)) ^ n := by
      intro n
      have hnp : expReal (-(n : ℝ)) = (expReal (-1)) ^ n := by
        induction n with
        | zero => simp [expReal_zero]
        | succ n ih =>
          rw [pow_succ, ← ih, ← expReal_add]
          congr 1; push_cast; ring
      rw [← hnp, ← expReal_add, ← expReal_add]
      congr 1; ring
    simp_rw [hpow, ENNReal.ofReal_mul (expReal_pos _).le, ENNReal.ofReal_pow (expReal_pos _).le]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hgeom_r))
  have hint_le : (∑' k : ℤ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1))) ≤
      2 * (∑' n : ℕ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))) := by
    let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))
    have hsplit : (∑' k : ℤ, f k.natAbs) = f 0 + (∑' n : ℕ, f (n + 1)) + (∑' n : ℕ, f (n + 1)) := by
      let e : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl ()) => 0
            | Sum.inl (Sum.inr n) => ((n + 1 : ℕ) : ℤ)
            | Sum.inr n => -((n + 1 : ℕ) : ℤ)
          invFun := fun k =>
            if k = 0 then Sum.inl (Sum.inl ())
            else if 0 < k then Sum.inl (Sum.inr (k.natAbs - 1))
            else Sum.inr (k.natAbs - 1)
          left_inv := by
            rintro ((⟨⟩ | n) | n)
            · simp
            · dsimp only
              have h1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
              have h2 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
              rw [if_neg h1, if_pos h2]
              simp only [Int.natAbs_natCast, Nat.add_sub_cancel]
            · dsimp only
              have h1 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
              have h2 : ¬((0 : ℤ) < -((n + 1 : ℕ) : ℤ)) := by omega
              rw [if_neg h1, if_neg h2]
              simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel]
          right_inv := by
            intro k
            by_cases h0 : k = 0
            · simp [h0]
            · by_cases hp : 0 < k
              · simp only [if_neg h0, if_pos hp]; omega
              · simp only [if_neg h0, if_neg hp]; omega }
      rw [← e.tsum_eq (fun k => f k.natAbs),
        Summable.tsum_sum ENNReal.summable ENNReal.summable,
        Summable.tsum_sum ENNReal.summable ENNReal.summable, tsum_fintype]
      simp only [Fintype.univ_punit, Finset.sum_singleton, e, Equiv.coe_fn_mk, Int.natAbs_zero,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsplit]
    have h0tail : f 0 + ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, f n :=
      (ennreal_tsum_eq_zero_add f).symm
    have htail : (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
      rw [← h0tail]; exact le_add_self
    rw [h0tail, two_mul]
    exact add_le_add_right htail _
  exact ne_top_of_le_ne_top (ne_of_lt (ENNReal.mul_lt_top (by norm_num) hnat_sum))
    (hsum_le.trans hint_le)

lemma gaussKernel_unitMeasurable : IsUnitMeasurable (fun x : ℝ => ENNReal.ofReal (gaussKernel x)) :=
  ⟨fun x => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (gaussKernel_le_one x),
   (IsNNMeas.of_ofReal gaussKernel_measurable).1,
   (IsNNMeas.of_ofReal gaussKernel_measurable).2⟩

/-- Exact standard normal probability measure `N(0, 1)` on `(ℝ, borelMS ℝ)`. -/
noncomputable def stdNormalProb : ProbMeas ℝ where
  toFun E := gaussZ⁻¹ * leb1Int (fun x => if x ∈ E then ENNReal.ofReal (gaussKernel x) else 0)
  empty := by
    simpa using congrArg (gaussZ⁻¹ * ·) leb1Int_zero
  univ := by
    simp only [Set.mem_univ, ↓reduceIte]
    exact ENNReal.inv_mul_cancel gaussZ_ne_zero gaussZ_ne_top
  m_iUnion f hf hd := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    have hpt : ∀ x : ℝ, (if x ∈ ⋃ n, f n then ENNReal.ofReal (gaussKernel x) else 0) =
        ∑' n : ℕ, (if x ∈ f n then ENNReal.ofReal (gaussKernel x) else 0) := by
      intro x
      by_cases hx : x ∈ ⋃ n, f n
      · rw [if_pos hx]
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
        rw [tsum_eq_single n₀]
        · rw [if_pos hn₀]
        · intro n hne
          have hnot : x ∉ f n := fun hxn => Set.disjoint_left.mp (hd hne) hxn hn₀
          rw [if_neg hnot]
      · rw [if_neg hx]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro n
        have hnot : x ∉ f n := fun hxn => hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
        rw [if_neg hnot]
    rw [leb1Int_congr hpt]
    simp_rw [leb1Int_def]
    have hinner : ∀ k : ℤ,
        nnIntegral unif01 (fun u => ∑' n : ℕ, if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) =
        ∑' n : ℕ, nnIntegral unif01 (fun u => if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) := by
      intro k
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))
      have hunit : ∀ n, IsUnitMeasurable (fun u : ℝ => if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) :=
        fun n => (gaussKernel_unitMeasurable.mul_indicator (hf n)).comp hm
      rw [(nnIntegral_tsum_unit_nat unif01 hunit).2]
      exact tsum_congr fun n => (nnIntegral_eq_probExpect unif01 (hunit n)).symm
    simp_rw [hinner]
    exact ENNReal.tsum_comm

/-- Exact density integration formula for `stdNormalProb`. -/
lemma nnIntegral_stdNormalProb {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    nnIntegral stdNormalProb f = gaussZ⁻¹ * leb1Int (fun x => f x * ENNReal.ofReal (gaussKernel x)) := by
  have hstep : ∀ K n : ℕ,
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
        stdNormalProb {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      gaussZ⁻¹ * leb1Int (fun x =>
        (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0)) *
        ENNReal.ofReal (gaussKernel x)) := by
    intro K n
    have hunitK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
    have hlhs : ∀ j ∈ Finset.range (2 ^ n),
        stdNormalProb {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} =
        gaussZ⁻¹ * leb1Int (fun x =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0) *
          ENNReal.ofReal (gaussKernel x)) := by
      intro j _
      unfold stdNormalProb; dsimp only
      congr 1; refine leb1Int_congr fun x => ?_
      by_cases hx : ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))
      · simp only [Set.mem_setOf_eq, if_pos hx, one_mul]
      · simp only [Set.mem_setOf_eq, if_neg hx, zero_mul]
    rw [Finset.sum_congr rfl hlhs, ← Finset.mul_sum, mul_left_comm]
    congr 1
    have hsum_leb : ∑ j ∈ Finset.range (2 ^ n),
        leb1Int (fun x => (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0) *
          ENNReal.ofReal (gaussKernel x)) =
        leb1Int (fun x => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) := by
      simp_rw [leb1Int_def]
      rw [← Summable.tsum_finsetSum (s := Finset.range (2 ^ n)) fun _ _ => ENNReal.summable]
      refine tsum_congr fun k => ?_
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))
      have hu : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun u : ℝ =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) := by
        intro j _
        have heq : (fun u : ℝ =>
            (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) =
            fun u : ℝ => if u + (k : ℝ) ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
              then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0 := by
          ext u; simp only [Set.mem_setOf_eq]; split_ifs <;> simp
        rw [heq]
        exact (gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)).comp hm
      have hfin := (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hu).2
      have hdist : (fun u : ℝ => ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) =
          fun u : ℝ => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ))) := by
        ext u; rw [Finset.sum_mul]
      rw [← hdist, hfin]
      exact Finset.sum_congr rfl fun j hj => nnIntegral_eq_probExpect unif01 (hu j hj)
    have hsum_meas : IsNNMeas (fun x : ℝ => (∑ j ∈ Finset.range (2 ^ n),
        if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) := by
      have hunit_j : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun x : ℝ =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) := fun j _ => by
        have heq : (fun x : ℝ =>
            (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (gaussKernel x)) =
            fun x => if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
              then ENNReal.ofReal (gaussKernel x) else 0 := by
          ext x; simp only [Set.mem_setOf_eq]; split_ifs <;> simp
        rw [heq]; exact gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)
      have hrew : (fun x : ℝ => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) =
          fun x => ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x) := by ext x; rw [Finset.sum_mul]
      rw [hrew]
      exact (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hunit_j).1
    rw [hsum_leb, ← leb1Int_const_mul ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)) hsum_meas]
    exact leb1Int_congr fun x => by ring
  have hdyadic_pt : ∀ (a : ℝ≥0∞), a ≤ 1 →
      Monotone (fun n : ℕ => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n), if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0) ∧
      (⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n), if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0) = a := by
    intro a ha
    have hdirac : ∀ n : ℕ,
        dyadicL n (ProbMeas.dirac ()) (fun _ : Unit => a) =
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n), if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0 := by
      intro n; unfold dyadicL ProbMeas.dirac; simp
    have hunit : IsUnitMeasurable (fun _ : Unit => a) := IsUnitMeasurable.of_const a ha
    refine ⟨monotone_nat_of_le_succ fun n => by rw [← hdirac n, ← hdirac (n + 1)]; exact dyadicL_mono_step n _ hunit, ?_⟩
    simp_rw [← hdirac]
    exact probExpect_const (ProbMeas.dirac ()) a ha
  have hsup_step_meas : ∀ K n : ℕ, IsNNMeas (fun x : ℝ =>
      (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) := by
    intro K n
    have hunitK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
    have hunit_j : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun x : ℝ =>
        if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
        then ENNReal.ofReal (gaussKernel x) else 0) :=
      fun j _ => gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)
    have hrew : (fun x : ℝ => (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) =
        fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
          (if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
           then ENNReal.ofReal (gaussKernel x) else 0) := by
      ext x; rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [Set.mem_setOf_eq]; split_ifs <;> simp
    rw [hrew]
    exact (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hunit_j).1.const_mul _
      (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n))
      (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n))
  have hunit_mul_meas : ∀ K : ℕ, IsNNMeas (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    have hpt : (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) =
        fun x => ⨆ n : ℕ, (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x) := by
      ext x; rw [← ENNReal.iSup_mul, (hdyadic_pt _ (min_le_left _ _)).2]
    rw [hpt]; exact IsNNMeas.iSup (hsup_step_meas K)
  unfold nnIntegral
  have hK_eq : ∀ K : ℕ,
      ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect stdNormalProb (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) =
      gaussZ⁻¹ * leb1Int (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    unfold probExpect dyadicL
    simp_rw [hstep K]
    rw [← ENNReal.mul_iSup, mul_left_comm, ← leb1Int_iSup_of_monotone (hsup_step_meas K)
      (fun n x => mul_le_mul_left ((hdyadic_pt _ (min_le_left _ _)).1 (Nat.le_succ n)) _)]
    have hpt_sup : ∀ x : ℝ,
        (⨆ n : ℕ, (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) =
        min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x) := fun x => by
      rw [← ENNReal.iSup_mul, (hdyadic_pt _ (min_le_left _ _)).2]
    rw [leb1Int_congr hpt_sup, ← leb1Int_const_mul ((2 ^ K : ℕ) : ℝ≥0∞) (ennreal_two_pow_ne_top K) (hunit_mul_meas K)]
    congr 1
    refine leb1Int_congr fun x => ?_
    rw [← mul_assoc]
    congr 1
    have hnz := ennreal_two_pow_ne_zero K
    have hnt := ennreal_two_pow_ne_top K
    rcases le_total ((2 ^ K : ℕ) : ℝ≥0∞) (f x) with hge | hle
    · have h1 : 1 ≤ f x / ((2 ^ K : ℕ) : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)).mpr (by simpa using hge)
      rw [min_eq_left h1, min_eq_left hge, mul_one]
    · have h1 : f x / ((2 ^ K : ℕ) : ℝ≥0∞) ≤ 1 :=
        ENNReal.div_le_of_le_mul (by simpa using hle)
      rw [min_eq_right h1, min_eq_right hle, mul_comm, ENNReal.div_mul_cancel hnz hnt]
  simp_rw [hK_eq]
  rw [← ENNReal.mul_iSup]
  congr 1
  have hKmeas : ∀ K : ℕ, IsNNMeas (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    have hrew : (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) =
        fun x => ((2 ^ K : ℕ) : ℝ≥0∞) * (min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) := by
      ext x; rw [← mul_assoc]; congr 1
      have hnz := ennreal_two_pow_ne_zero K
      have hnt := ennreal_two_pow_ne_top K
      rcases le_total ((2 ^ K : ℕ) : ℝ≥0∞) (f x) with hge | hle
      · rw [min_eq_left hge, min_eq_left ((ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)).mpr (by simpa using hge)), mul_one]
      · rw [min_eq_right hle, min_eq_right (ENNReal.div_le_of_le_mul (by simpa using hle)),
          mul_comm, ENNReal.div_mul_cancel hnz hnt]
    rw [hrew]
    exact (hunit_mul_meas K).const_mul _ (ennreal_two_pow_ne_zero K) (ennreal_two_pow_ne_top K)
  rw [← leb1Int_iSup_of_monotone hKmeas (fun K x => mul_le_mul_left
    (min_le_min_right (f x) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))) _)]
  refine leb1Int_congr fun x => ?_
  rw [← ENNReal.iSup_mul]
  congr 1
  apply le_antisymm (iSup_le fun _ => min_le_right _ _)
  refine le_of_forall_lt fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
  have hbM : b < ((2 ^ M : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (hM.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))
  exact lt_of_lt_of_le (lt_min hbM hb) (le_iSup (fun K : ℕ => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x)) M)

lemma stdNormalProb_neg {E : Set ℝ} (hE : MeasurableSet E) :
    stdNormalProb ((fun x : ℝ => -x) ⁻¹' E) = stdNormalProb E := by
  unfold stdNormalProb; dsimp only
  congr 1
  have hrew : ∀ x : ℝ, (if x ∈ (fun x : ℝ => -x) ⁻¹' E then ENNReal.ofReal (gaussKernel x) else 0) =
      (fun y => if y ∈ E then ENNReal.ofReal (gaussKernel y) else 0) (-x) := fun x => by
    by_cases hx : -x ∈ E <;> simp [hx, gaussKernel_neg]
  rw [leb1Int_congr hrew]
  exact leb1Int_neg (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator hE))

lemma stdNormalProb_singleton (a : ℝ) : stdNormalProb {a} = 0 := by
  change gaussZ⁻¹ * leb1Int (fun x => if x ∈ ({a} : Set ℝ) then ENNReal.ofReal (gaussKernel x) else 0) = 0
  have hle : leb1Int (fun x => if x ∈ ({a} : Set ℝ) then ENNReal.ofReal (gaussKernel x) else 0) ≤
      leb1Int (fun x => if x ∈ ({a} : Set ℝ) then (1 : ℝ≥0∞) else 0) :=
    leb1Int_mono (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_singleton_real a)))
      (IsNNMeas.of_unit (IsUnitMeasurable.of_indicator (measurableSet_singleton_real a) 1 le_rfl))
      fun x => by split_ifs; exact gaussKernel_unitMeasurable.1 x; exact le_rfl
  rw [leb1Int_indicator_one (measurableSet_singleton_real a), leb1_singleton] at hle
  rw [le_antisymm hle (zero_le _), mul_zero]

lemma stdNormalProb_Ioo_pos {a b : ℝ} (hab : a < b) : 0 < stdNormalProb (Set.Ioo a b) := by
  let c : ℝ := min (gaussKernel a) (gaussKernel b)
  have hc_pos : 0 < c := lt_min (gaussKernel_pos a) (gaussKernel_pos b)
  have hge : ∀ x ∈ Set.Ioo a b, c ≤ gaussKernel x := by
    intro x ⟨hax, hxb⟩
    have hx2 : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 x with hx0 | hx0
      · exact (sq_le_sq.mpr (by rw [abs_of_nonneg hx0, abs_of_pos (lt_of_le_of_lt hx0 hxb)]; exact hxb.le)).trans (le_max_right _ _)
      · exact (sq_le_sq.mpr (by rw [abs_of_nonpos hx0, abs_of_neg (lt_of_lt_of_le hax hx0)]; linarith)).trans (le_max_left _ _)
    rcases max_choice (a ^ 2) (b ^ 2) with hmax | hmax
    · rw [hmax] at hx2
      exact (min_le_left _ _).trans (expReal_mono (by linarith))
    · rw [hmax] at hx2
      exact (min_le_right _ _).trans (expReal_mono (by linarith))
  have hlb : ENNReal.ofReal c * leb1 (Set.Ioo a b) ≤
      leb1Int (fun x => if x ∈ Set.Ioo a b then ENNReal.ofReal (gaussKernel x) else 0) := by
    rw [← leb1Int_indicator_one (measurableSet_Ioo_real a b),
      ← leb1Int_const_mul (ENNReal.ofReal c) ENNReal.ofReal_ne_top
        (IsNNMeas.of_unit (IsUnitMeasurable.of_indicator (measurableSet_Ioo_real a b) 1 le_rfl))]
    refine leb1Int_mono
      ((IsNNMeas.of_unit (IsUnitMeasurable.of_indicator (measurableSet_Ioo_real a b) 1 le_rfl)).const_mul
        (ENNReal.ofReal c) (ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos)) ENNReal.ofReal_ne_top)
      (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ioo_real a b))) fun x => ?_
    split_ifs with hx
    · rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hge x hx)
    · simp
  have hpos1 : 0 < ENNReal.ofReal c * leb1 (Set.Ioo a b) := by
    rw [leb1_Ioo]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)))
  unfold stdNormalProb; dsimp only
  have hcongr : leb1Int (fun x => @ite ℝ≥0∞ (x ∈ Set.Ioo a b) (Classical.propDecidable _) (ENNReal.ofReal (gaussKernel x)) 0) =
      leb1Int (fun x => if x ∈ Set.Ioo a b then ENNReal.ofReal (gaussKernel x) else 0) :=
    leb1Int_congr fun x => by by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
  rw [hcongr]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr gaussZ_ne_top) (ne_of_gt (lt_of_lt_of_le hpos1 hlb))

/-- Exact 2D rotation invariance of `prodProb stdNormalProb stdNormalProb`. -/
lemma prodProb_stdNormalProb_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    prodProb stdNormalProb stdNormalProb ((fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' E) =
      prodProb stdNormalProb stdNormalProb E := by
  have hgk2_unit : IsUnitMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2)) := by
    have hm : Measurable (fun p : ℝ × ℝ => gaussKernel p.1 * gaussKernel p.2) :=
      measurable_mul_real (gaussKernel_measurable.comp measurable_fst) (gaussKernel_measurable.comp measurable_snd)
    have h1 : ∀ p : ℝ × ℝ, ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) ≤ 1 := fun p => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_one₀ (gaussKernel_le_one _) (gaussKernel_pos _).le (gaussKernel_le_one _))
    exact ⟨h1, (ofReal_measurable_level_sets hm).1, (ofReal_measurable_level_sets hm).2⟩
  have h2d : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      prodProb stdNormalProb stdNormalProb A =
      (gaussZ * gaussZ)⁻¹ * leb2Int (fun p => if p ∈ A then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) := by
    intro A hA
    change probExpect stdNormalProb (fun x => stdNormalProb {y | (x, y) ∈ A}) = _
    rw [← nnIntegral_eq_probExpect stdNormalProb (isUnitMeasurable_slice stdNormalProb hA),
      nnIntegral_stdNormalProb (IsNNMeas.of_unit (isUnitMeasurable_slice stdNormalProb hA))]
    have hinner : ∀ x : ℝ, stdNormalProb {y | (x, y) ∈ A} * ENNReal.ofReal (gaussKernel x) =
        gaussZ⁻¹ * leb1Int (fun y => if (x, y) ∈ A then ENNReal.ofReal (gaussKernel x * gaussKernel y) else 0) := by
      intro x
      unfold stdNormalProb; dsimp only
      rw [mul_assoc, mul_comm (leb1Int _)]
      congr 1
      have hslice_m : MeasurableSet {y : ℝ | (x, y) ∈ A} := hA.preimage measurable_prodMk_left
      have hcongr1 : leb1Int (fun y => @ite ℝ≥0∞ (y ∈ {y | (x, y) ∈ A}) (Classical.propDecidable _) (ENNReal.ofReal (gaussKernel y)) 0) =
          leb1Int (fun y => if y ∈ {y | (x, y) ∈ A} then ENNReal.ofReal (gaussKernel y) else 0) :=
        leb1Int_congr fun y => by by_cases hy : (x, y) ∈ A <;> simp [hy]
      rw [hcongr1, ← leb1Int_const_mul (ENNReal.ofReal (gaussKernel x)) ENNReal.ofReal_ne_top
        (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator hslice_m))]
      refine leb1Int_congr fun y => ?_
      by_cases hy : (x, y) ∈ A
      · simp [hy, ENNReal.ofReal_mul (gaussKernel_pos x).le]
      · simp [hy]
    rw [leb1Int_congr hinner]
    have hF_unit : IsUnitMeasurable (fun p : ℝ × ℝ => if p ∈ A then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) :=
      hgk2_unit.mul_indicator hA
    rw [leb1Int_const_mul gaussZ⁻¹ (ENNReal.inv_ne_top.mpr gaussZ_ne_zero) (leb1Int_slice_isNNMeas hF_unit),
      ← mul_assoc, ENNReal.mul_inv (Or.inl gaussZ_ne_zero) (Or.inl gaussZ_ne_top), leb2Int_def]
  have hrot_meas : Measurable (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    (measurable_add_real (measurable_const_mul_real c measurable_fst)
      (measurable_neg_real (measurable_const_mul_real s measurable_snd))).prodMk
    (measurable_add_real (measurable_const_mul_real s measurable_fst)
      (measurable_const_mul_real c measurable_snd))
  rw [h2d _ (hrot_meas hE), h2d E hE]
  congr 1
  have hF_unit : IsUnitMeasurable (fun p : ℝ × ℝ => if p ∈ E then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) :=
    hgk2_unit.mul_indicator hE
  have hker_rot : ∀ p : ℝ × ℝ,
      gaussKernel (c * p.1 - s * p.2) * gaussKernel (s * p.1 + c * p.2) =
      gaussKernel p.1 * gaussKernel p.2 := by
    intro ⟨x, y⟩
    simp only [gaussKernel, ← expReal_add]
    congr 1
    have hsq : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [hcs, one_mul] at hsq
    linarith
  have hrew : (fun p : ℝ × ℝ => if p ∈ (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' E
      then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) =
      fun p : ℝ × ℝ => (fun q : ℝ × ℝ => if q ∈ E then ENNReal.ofReal (gaussKernel q.1 * gaussKernel q.2) else 0)
        (c * p.1 - s * p.2, s * p.1 + c * p.2) := by
    ext p; simp only [Set.mem_preimage]; rw [hker_rot p]
  rw [hrew]
  exact leb2Int_rot hcs hF_unit

lemma gaussZ_def : gaussZ = leb1Int (fun x => ENNReal.ofReal (gaussKernel x)) := rfl

lemma stdNormalProb_apply (E : Set ℝ) :
    stdNormalProb E = gaussZ⁻¹ * leb1Int (fun x => if x ∈ E then ENNReal.ofReal (gaussKernel x) else 0) := rfl

attribute [irreducible] stdNormalProb gaussZ

/-- Standard Gaussian product probability measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdNormalPi (n : ℕ) : ProbMeas (Fin n → ℝ) :=
  finPiProb (fun _ : Fin n => stdNormalProb)

/-- Centered 1D normal probability measure `N(0, σ²)`. -/
noncomputable def normalProb (σ : ℝ) : ProbMeas ℝ :=
  stdNormalProb.map (fun z => σ * z) (measurable_const_mul_real σ measurable_id)

/-- Isotropic `n`-dimensional Gaussian noise measure `N(0, σ² I_n)` on `Fin n → ℝ`. -/
noncomputable def noiseProb (n : ℕ) (σ : ℝ) : ProbMeas (Fin n → ℝ) :=
  finPiProb (fun _ : Fin n => normalProb σ)

lemma measurable_mulVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Measurable (fun x : Fin k → ℝ => A.mulVec x) := by
  refine measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun x : Fin k → ℝ => ∑ j : Fin k, A i j * x j)
  exact measurable_finset_sum_real Finset.univ _ fun j _ =>
    measurable_const_mul_real (A i j) (measurable_pi_apply j)

lemma noiseProb_eq_map_scale (n : ℕ) (σ : ℝ) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ E = (stdNormalPi n).map (fun z i => σ * z i)
      (measurable_pi_iff.mpr fun i => measurable_const_mul_real σ (measurable_pi_apply i)) E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  rw [noiseProb, finPiProb_univ_pi _ (fun i => (S i).1) (fun i => (S i).2)]
  change ∏ i : Fin n, stdNormalProb ((fun z => σ * z) ⁻¹' (S i).1) =
    stdNormalPi n ((fun z i => σ * z i) ⁻¹' Set.univ.pi fun i => (S i).1)
  have hpre : (fun z : Fin n → ℝ => fun i => σ * z i) ⁻¹' (Set.univ.pi fun i => (S i).1) =
      Set.univ.pi fun i => (fun z => σ * z) ⁻¹' (S i).1 := by
    ext z; simp
  rw [hpre, stdNormalPi,
    finPiProb_univ_pi _ (fun i => (fun z => σ * z) ⁻¹' (S i).1)
      (fun i => (measurable_const_mul_real σ measurable_id) (S i).2)]

/-- Coordinate flip invariance of `stdNormalPi n`. -/
lemma stdNormalPi_coordFlip {n : ℕ} (i : Fin n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n ((coordFlipMat n i).mulVec ⁻¹' E) = stdNormalPi n E := by
  change (stdNormalPi n).map (coordFlipMat n i).mulVec (measurable_mulVec _) E = stdNormalPi n E
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  change stdNormalPi n ((coordFlipMat n i).mulVec ⁻¹' (Set.univ.pi fun k => (S k).1)) =
    stdNormalPi n (Set.univ.pi fun k => (S k).1)
  have hpre : (coordFlipMat n i).mulVec ⁻¹' (Set.univ.pi fun k => (S k).1) =
      Set.univ.pi fun k => if k = i then (fun x : ℝ => -x) ⁻¹' (S k).1 else (S k).1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun k => ?_
    rw [coordFlipMat_mulVec]
    split_ifs <;> simp
  rw [hpre, stdNormalPi,
    finPiProb_univ_pi _ _ (fun k => by split_ifs; exact measurable_neg_real measurable_id (S k).2; exact (S k).2),
    finPiProb_univ_pi _ _ (fun k => (S k).2)]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · exact stdNormalProb_neg (S k).2
  · rfl

/-- Givens rotation invariance of `stdNormalPi n`. -/
lemma stdNormalPi_givens {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n ((givensMat n i j c s).mulVec ⁻¹' E) = stdNormalPi n E := by
  change (stdNormalPi n).map (givensMat n i j c s).mulVec (measurable_mulVec _) E = stdNormalPi n E
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  change stdNormalPi n ((givensMat n i j c s).mulVec ⁻¹' (Set.univ.pi fun k => (S k).1)) =
    stdNormalPi n (Set.univ.pi fun k => (S k).1)
  -- Define `A : Set (ℝ × ℝ) := (S i).1 ×ˢ (S j).1` and `R_rot := {(x, y) | (c*x - s*y, s*x + c*y) ∈ A}`
  let A : Set (ℝ × ℝ) := (S i).1 ×ˢ (S j).1
  let B : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' A
  have hAm : MeasurableSet A := (S i).2.prod (S j).2
  have hrot_m : Measurable (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    (measurable_add_real (measurable_const_mul_real c measurable_fst)
      (measurable_neg_real (measurable_const_mul_real s measurable_snd))).prodMk
    (measurable_add_real (measurable_const_mul_real s measurable_fst)
      (measurable_const_mul_real c measurable_snd))
  have hBm : MeasurableSet B := hrot_m hAm
  -- Show `stdNormalPi n {x | (x i, x j) ∈ C ∧ ∀ k ∉ {i, j}, x k ∈ S k} = prodProb stdNormalProb stdNormalProb C * ∏_{k ∉ {i, j}} stdNormalProb (S k)`
  -- for ANY measurable `C : Set (ℝ × ℝ)` by `ext_of_piSystem` on `ℝ × ℝ`!
  have hfact : ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      stdNormalPi n {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} =
      prodProb stdNormalProb stdNormalProb C *
        ∏ k ∈ (Finset.univ.erase i).erase j, stdNormalProb (S k).1 := by
    have hrest_m : MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} := by
      have heq : {x : Fin n → ℝ | ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} =
          ⋂ k : Fin n, ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j), (fun x : Fin n → ℝ => x k) ⁻¹' (S k).1 := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (measurable_pi_apply k) (S k).2
    let P_rest : ℝ≥0∞ := ∏ k ∈ (Finset.univ.erase i).erase j, stdNormalProb (S k).1
    by_cases hPr0 : P_rest = 0
    · intro C hC
      change _ = prodProb stdNormalProb stdNormalProb C * P_rest
      rw [hPr0, mul_zero]
      apply le_antisymm _ (zero_le _)
      have hsub : {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} ⊆
          Set.univ.pi (fun k => if k = i ∨ k = j then Set.univ else (S k).1) := by
        intro x hx k _
        dsimp only
        split_ifs with hk
        · trivial
        · push_neg at hk; exact hx.2 k hk.1 hk.2
      have hm1 : MeasurableSet {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j) hC).inter hrest_m
      have hm2 : MeasurableSet (Set.univ.pi fun k : Fin n => if k = i ∨ k = j then Set.univ else (S k).1) :=
        MeasurableSet.univ_pi fun k => by split_ifs; exact MeasurableSet.univ; exact (S k).2
      refine (stdNormalPi n |>.mono hm1 hm2 hsub).trans ?_
      rw [stdNormalPi, finPiProb_univ_pi _ _ (fun k => by split_ifs; exact MeasurableSet.univ; exact (S k).2)]
      have hprod_eq : ∏ k : Fin n, stdNormalProb (if k = i ∨ k = j then Set.univ else (S k).1) = P_rest := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        simp only [or_true, true_or, ↓reduceIte, stdNormalProb.univ, one_mul]
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        rw [if_neg (by tauto)]
      rw [hprod_eq, hPr0]
    · have hPr_nt : P_rest ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Finset.prod_le_one' fun k _ => stdNormalProb.le_one (S k).2)
      let Q : ProbMeas (ℝ × ℝ) :=
        { toFun := fun C => P_rest⁻¹ *
            stdNormalPi n {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1}
          empty := by simp [(stdNormalPi n).empty]
          univ := by
            have heq : {x : Fin n → ℝ | (x i, x j) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} =
                Set.univ.pi fun k : Fin n => if k = i ∨ k = j then Set.univ else (S k).1 := by
              ext x; simp only [Set.mem_setOf_eq, Set.mem_univ, true_and, Set.mem_univ_pi]
              constructor
              · intro h k; split_ifs with hk; trivial; push_neg at hk; exact h k hk.1 hk.2
              · intro h k hki hkj; have := h k; rwa [if_neg (by tauto)] at this
            rw [heq, stdNormalPi,
              finPiProb_univ_pi _ _ (fun k => by split_ifs; exact MeasurableSet.univ; exact (S k).2)]
            have hprod_eq : ∏ k : Fin n, stdNormalProb (if k = i ∨ k = j then Set.univ else (S k).1) = P_rest := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
              simp only [or_true, true_or, ↓reduceIte, stdNormalProb.univ, one_mul]
              refine Finset.prod_congr rfl fun k hk => ?_
              simp only [Finset.mem_erase] at hk
              rw [if_neg (by tauto)]
            rw [hprod_eq, ENNReal.inv_mul_cancel hPr0 hPr_nt]
          m_iUnion := fun f hf hd => by
            have hu : {x : Fin n → ℝ | (x i, x j) ∈ ⋃ m, f m ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).1} =
                ⋃ m, {x : Fin n → ℝ | (x i, x j) ∈ f m ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).1} := by
              ext x; simp
            have hmf : ∀ m, MeasurableSet {x : Fin n → ℝ | (x i, x j) ∈ f m ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} :=
              fun m => ((measurable_pi_apply i).prodMk (measurable_pi_apply j) (hf m)).inter hrest_m
            rw [hu, (stdNormalPi n).m_iUnion _ hmf
              (fun a b hab => by
                change Disjoint _ _
                rw [Set.disjoint_left]; intro x hxa hxb
                exact Set.disjoint_left.mp (hd hab) hxa.1 hxb.1),
              ENNReal.tsum_mul_left] }
      intro C hC
      have hQeq : Q C = prodProb stdNormalProb stdNormalProb C := by
        refine ProbMeas.ext_of_piSystem generateFrom_prod.symm isPiSystem_prod_measurable ?_ C hC
        rintro _ ⟨s1, hs1, s2, hs2, rfl⟩
        rw [prodProb_prod stdNormalProb stdNormalProb hs1 hs2]
        change P_rest⁻¹ * stdNormalPi n _ = _
        have heq : {x : Fin n → ℝ | (x i, x j) ∈ s1 ×ˢ s2 ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).1} =
            Set.univ.pi fun k : Fin n => if k = i then s1 else if k = j then s2 else (S k).1 := by
          ext x; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi]
          constructor
          · rintro ⟨⟨h1, h2⟩, hrest⟩ k
            split_ifs with hki hkj
            · rwa [hki]
            · rwa [hkj]
            · exact hrest k hki hkj
          · intro h
            refine ⟨⟨by simpa using h i, by simpa [hij.symm] using h j⟩, fun k hki hkj => ?_⟩
            have := h k; rwa [if_neg hki, if_neg hkj] at this
        rw [heq, stdNormalPi, finPiProb_univ_pi _ _ (fun k => by split_ifs; exact hs1; exact hs2; exact (S k).2)]
        have hprod_eq : ∏ k : Fin n, stdNormalProb (if k = i then s1 else if k = j then s2 else (S k).1) =
            stdNormalProb s1 * stdNormalProb s2 * P_rest := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          simp only [↓reduceIte, hij.symm, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun k hk => ?_
          simp only [Finset.mem_erase] at hk
          rw [if_neg hk.2.1, if_neg hk.1]
        rw [hprod_eq, mul_comm (stdNormalProb s1 * stdNormalProb s2) P_rest, ← mul_assoc,
          ENNReal.inv_mul_cancel hPr0 hPr_nt, one_mul]
      have hmul := congrArg (P_rest * ·) hQeq
      dsimp only [Q] at hmul
      rw [← mul_assoc, ENNReal.mul_inv_cancel hPr0 hPr_nt, one_mul, mul_comm] at hmul
      exact hmul
  -- Now compare `B` and `A` using `hfact` and `prodProb_stdNormalProb_rot`!
  have hpre_eq : (givensMat n i j c s).mulVec ⁻¹' (Set.univ.pi fun k => (S k).1) =
      {x : Fin n → ℝ | (x i, x j) ∈ B ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_setOf_eq, B, A, Set.mem_prod]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, fun k hki hkj => ?_⟩
      · have := h i; rwa [givensMat_mulVec hij c s x i, if_pos rfl] at this
      · have := h j; rwa [givensMat_mulVec hij c s x j, if_neg hij.symm, if_pos rfl] at this
      · have := h k; rwa [givensMat_mulVec hij c s x k, if_neg hki, if_neg hkj] at this
    · rintro ⟨⟨hi, hj⟩, hrest⟩ k
      rw [givensMat_mulVec hij c s x k]
      split_ifs with hki hkj
      · rwa [hki]
      · rwa [hkj]
      · exact hrest k hki hkj
  have hA_eq : (Set.univ.pi fun k : Fin n => (S k).1) =
      {x : Fin n → ℝ | (x i, x j) ∈ A ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).1} := by
    ext x; simp only [Set.mem_univ_pi, Set.mem_setOf_eq, A, Set.mem_prod]
    constructor
    · intro h; exact ⟨⟨h i, h j⟩, fun k _ _ => h k⟩
    · rintro ⟨⟨hi, hj⟩, hrest⟩ k
      by_cases hki : k = i
      · rwa [hki]
      · by_cases hkj : k = j
        · rwa [hkj]
        · exact hrest k hki hkj
  rw [hpre_eq, hA_eq, hfact B hBm, hfact A hAm, prodProb_stdNormalProb_rot hcs hAm]

/-- Every Givens-generated orthogonal matrix preserves `stdNormalPi n`. -/
lemma stdNormalPi_givensGen {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsGivensGen G)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n (G.mulVec ⁻¹' E) = stdNormalPi n E := by
  induction hG generalizing E with
  | one =>
    have hpre : (1 : Matrix (Fin n) (Fin n) ℝ).mulVec ⁻¹' E = E := by
      ext x; simp [Matrix.one_mulVec]
    rw [hpre]
  | flip i => exact stdNormalPi_coordFlip i hE
  | givens i j hij c s hcs => exact stdNormalPi_givens hij hcs hE
  | @mul A B _ _ ihA ihB =>
    have hpre : (A * B).mulVec ⁻¹' E = B.mulVec ⁻¹' (A.mulVec ⁻¹' E) := by
      ext x; simp [Matrix.mulVec_mulVec]
    rw [hpre, ihB (measurable_mulVec A hE), ihA hE]

/-- Lemma 3(1) (Standard Normal Orthonormal Projection Law):
If `Q : Matrix (Fin n) (Fin k) ℝ` has orthonormal columns (`Qᵀ * Q = 1`),
then `Qᵀ *ᵥ z ~ stdNormalPi k` whenever `z ~ stdNormalPi n`. -/
lemma stdNormalPi_orthonormal_proj : ∀ {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ),
    Q.transpose * Q = 1 →
    ∀ {E : Set (Fin k → ℝ)}, MeasurableSet E →
      stdNormalPi n ((fun z => Q.transpose.mulVec z) ⁻¹' E) = stdNormalPi k E := by
  intro n k
  induction k generalizing n with
  | zero =>
    intro Q _ E hE
    -- Both sides are `ProbMeas` on `Fin 0 → ℝ`, where `E = ∅` or `E = Set.univ`!
    by_cases hne : E.Nonempty
    · have huniv : E = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hne
        have : x = y := funext fun i => Fin.elim0 i
        rwa [this]
      rw [huniv, Set.preimage_univ, (stdNormalPi n).univ, (stdNormalPi 0).univ]
    · have hemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Set.preimage_empty, (stdNormalPi n).empty, (stdNormalPi 0).empty]
  | succ k ih =>
    intro Q hQ E hE
    -- Column 0 of `Q` has unit norm, forcing `n = m + 1`
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have h00 := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M 0 0) hQ
      simp [Matrix.mul_apply] at h00
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
    let v : Fin (m + 1) → ℝ := fun i => Q i 0
    have hv : ∑ i : Fin (m + 1), (v i) ^ 2 = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M 0 0) hQ
      simpa [v, Matrix.mul_apply, sq] using h00
    obtain ⟨G, hG, hG0, hGsucc⟩ := exists_givensGen_to_e0 v hv
    let M : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ := G * Q
    have hM_orth : M.transpose * M = 1 := by
      simp only [M, Matrix.transpose_mul]
      calc Q.transpose * G.transpose * (G * Q)
          = Q.transpose * ((G.transpose * G) * Q) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * Q := by rw [hG.orth, Matrix.one_mul]
        _ = 1 := hQ
    have hM00 : M 0 0 = 1 := by
      have : M 0 0 = G.mulVec v 0 := rfl
      rw [this, hG0]
    have hMi0 : ∀ i : Fin m, M i.succ 0 = 0 := fun i => hGsucc i
    have hM0j : ∀ j : Fin k, M 0 j.succ = 0 := by
      intro j
      have h0j := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => A 0 j.succ) hM_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
      rw [Fin.sum_univ_succ, hM00, one_mul] at h0j
      have hrest : ∑ i : Fin m, M i.succ 0 * M i.succ j.succ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hMi0 i, zero_mul]
      linarith
    let Qsub : Matrix (Fin m) (Fin k) ℝ := fun i j => M i.succ j.succ
    have hQsub : Qsub.transpose * Qsub = 1 := by
      ext j₁ j₂
      have hij := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => A j₁.succ j₂.succ) hM_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij
      rw [Fin.sum_univ_succ, hM0j j₁, zero_mul, zero_add] at hij
      exact hij
    -- Replace `Qᵀ *ᵥ z` by `Mᵀ *ᵥ (G *ᵥ z)` using `stdNormalPi_givensGen`
    have hQM : ∀ z : Fin (m + 1) → ℝ, Q.transpose.mulVec z = M.transpose.mulVec (G.mulVec z) := by
      intro z
      simp only [M, Matrix.transpose_mul, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, hG.orth, Matrix.mul_one]
    have hpre1 : (fun z => Q.transpose.mulVec z) ⁻¹' E =
        G.mulVec ⁻¹' ((fun z => M.transpose.mulVec z) ⁻¹' E) := by
      ext z; simp [hQM]
    rw [hpre1, stdNormalPi_givensGen hG (measurable_mulVec M.transpose hE)]
    -- Now decompose `z = Fin.cons x₀ xs` via `stdNormalPi (m + 1)`
    have hMcons : ∀ (x₀ : ℝ) (xs : Fin m → ℝ),
        M.transpose.mulVec (Fin.cons x₀ xs) = Fin.cons x₀ (Qsub.transpose.mulVec xs) := by
      intro x₀ xs
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.cons_zero]
        rw [Fin.sum_univ_succ, hM00, one_mul, Fin.cons_zero]
        have hrest : ∑ i : Fin m, M i.succ 0 * (Fin.cons x₀ xs : Fin (m + 1) → ℝ) i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hMi0 i, zero_mul]
        linarith
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.cons_succ]
        rw [Fin.sum_univ_succ, hM0j j', zero_mul, zero_add]
        rfl
    have hmap : (stdNormalPi (m + 1)).map (fun z => M.transpose.mulVec z) (measurable_mulVec M.transpose) E =
        stdNormalPi (k + 1) E := by
      refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
      rintro _ ⟨S, rfl⟩
      dsimp only
      conv_rhs => rw [stdNormalPi, finPiProb_univ_pi _ (fun j => (S j).1) (fun j => (S j).2), Fin.prod_univ_succ]
      change prodProb stdNormalProb (stdNormalPi m)
        ((fun p : ℝ × (Fin m → ℝ) => M.transpose.mulVec (Fin.cons p.1 p.2)) ⁻¹' Set.univ.pi fun j => (S j).1) = _
      have hpre2 : (fun p : ℝ × (Fin m → ℝ) => M.transpose.mulVec (Fin.cons p.1 p.2)) ⁻¹' (Set.univ.pi fun j => (S j).1) =
          (S 0).1 ×ˢ ((fun xs => Qsub.transpose.mulVec xs) ⁻¹' Set.univ.pi fun j : Fin k => (S j.succ).1) := by
        ext ⟨x₀, xs⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, hMcons]
        constructor
        · intro h; exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
        · rintro ⟨h0, hs⟩ j; exact Fin.cases (by simpa using h0) (fun j' => by simpa using hs j') j
      rw [hpre2, prodProb_prod stdNormalProb (stdNormalPi m) (S 0).2
        (measurable_mulVec Qsub.transpose (MeasurableSet.univ_pi fun j => (S j.succ).2)),
        ih Qsub hQsub (MeasurableSet.univ_pi fun j => (S j.succ).2),
        stdNormalPi, finPiProb_univ_pi _ (fun j => (S j.succ).1) (fun j => (S j.succ).2)]
    exact hmap

/-- Lemma 3(1) for `noiseProb n σ`: `Qᵀ *ᵥ ε ~ noiseProb k σ` whenever `Qᵀ * Q = 1`. -/
lemma noiseProb_orthonormal_proj {n k : ℕ} (σ : ℝ) (Q : Matrix (Fin n) (Fin k) ℝ)
    (hQ : Q.transpose * Q = 1) {E : Set (Fin k → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ ((fun ε => Q.transpose.mulVec ε) ⁻¹' E) = noiseProb k σ E := by
  rw [noiseProb_eq_map_scale n σ (measurable_mulVec Q.transpose hE),
    noiseProb_eq_map_scale k σ hE]
  change stdNormalPi n ((fun z => Q.transpose.mulVec (fun i => σ * z i)) ⁻¹' E) =
    stdNormalPi k ((fun z j => σ * z j) ⁻¹' E)
  have hcomm : ∀ z : Fin n → ℝ, Q.transpose.mulVec (fun i => σ * z i) =
      fun j => σ * (Q.transpose.mulVec z j) := by
    intro z; funext j
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpre : (fun z => Q.transpose.mulVec (fun i => σ * z i)) ⁻¹' E =
      (fun z => Q.transpose.mulVec z) ⁻¹' ((fun w j => σ * w j) ⁻¹' E) := by
    ext z; simp [hcomm]
  rw [hpre]
  exact stdNormalPi_orthonormal_proj Q hQ
    ((measurable_pi_iff.mpr fun j => measurable_const_mul_real σ (measurable_pi_apply j)) hE)

/-! ## Section 7B: Lemma 3(2–4) — 1D Gaussian Tails, Laurent–Massart χ_r² Tail, and Localization Bound -/

/-- Standard normal CDF `Φ(z) = P(Z ≤ z)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  (stdNormalProb (Set.Iic z)).toReal

lemma stdNormalCDF_nonneg (z : ℝ) : 0 ≤ stdNormalCDF z :=
  ENNReal.toReal_nonneg

lemma stdNormalCDF_le_one (z : ℝ) : stdNormalCDF z ≤ 1 := by
  unfold stdNormalCDF
  calc (stdNormalProb (Set.Iic z)).toReal
      ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real z))
    _ = 1 := by simp

lemma stdNormalCDF_mono : Monotone stdNormalCDF := fun _ _ hab =>
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real _)))
    (stdNormalProb.mono (measurableSet_Iic_real _) (measurableSet_Iic_real _) (Set.Iic_subset_Iic.mpr hab))

lemma stdNormalProb_Ici_eq_Iic_neg (a : ℝ) :
    stdNormalProb (Set.Ici a) = stdNormalProb (Set.Iic (-a)) := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici a = Set.Iic (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  rw [← hpre, stdNormalProb_neg (measurableSet_Ici_real a)]

lemma stdNormalProb_Ioi_eq_Ici (a : ℝ) :
    stdNormalProb (Set.Ioi a) = stdNormalProb (Set.Ici a) := by
  have hu : Set.Ici a = Set.Ioi a ∪ {a} := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hd : Disjoint (Set.Ioi a) ({a} : Set ℝ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1; simp only [Set.mem_singleton_iff] at hx2; linarith
  rw [hu, stdNormalProb.union_disjoint (measurableSet_Ioi_real a) (measurableSet_singleton_real a) hd,
    stdNormalProb_singleton a, add_zero]

lemma stdNormalProb_Ici_zero : stdNormalProb (Set.Ici (0 : ℝ)) = 2⁻¹ := by
  have hu : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]; exact lt_or_ge 0 x
  have hd : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic 0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1; simp only [Set.mem_Iic] at hx2; linarith
  have hsum : stdNormalProb (Set.Ici (0 : ℝ)) + stdNormalProb (Set.Ici (0 : ℝ)) = 1 := by
    calc stdNormalProb (Set.Ici (0 : ℝ)) + stdNormalProb (Set.Ici (0 : ℝ))
        = stdNormalProb (Set.Ioi (0 : ℝ)) + stdNormalProb (Set.Iic (0 : ℝ)) := by
          rw [stdNormalProb_Ioi_eq_Ici 0, stdNormalProb_Ici_eq_Iic_neg 0, neg_zero]
      _ = stdNormalProb (Set.Ioi (0 : ℝ) ∪ Set.Iic 0) :=
          (stdNormalProb.union_disjoint (measurableSet_Ioi_real 0) (measurableSet_Iic_real 0) hd).symm
      _ = 1 := by rw [hu, stdNormalProb.univ]
  have h2 : (2 : ℝ≥0∞) * stdNormalProb (Set.Ici (0 : ℝ)) = 1 := by rw [two_mul]; exact hsum
  calc stdNormalProb (Set.Ici (0 : ℝ))
      = 2⁻¹ * (2 * stdNormalProb (Set.Ici (0 : ℝ))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2⁻¹ := by rw [h2, mul_one]

lemma normalProb_singleton {σ : ℝ} (hσ : 0 < σ) (a : ℝ) : normalProb σ {a} = 0 := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' {a}) = 0
  have hpre : (fun z : ℝ => σ * z) ⁻¹' {a} = {a / σ} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by field_simp [ne_of_gt hσ]; linarith, fun h => by rw [h]; field_simp [ne_of_gt hσ]⟩
  rw [hpre, stdNormalProb_singleton]

lemma normalProb_Ici {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Ici c) = stdNormalProb (Set.Iic (-c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ici c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ici c = Set.Ici (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun h => (div_le_iff₀ hσ).mpr (by linarith), fun h => by have := (div_le_iff₀ hσ).mp h; linarith⟩
  rw [hpre, stdNormalProb_Ici_eq_Iic_neg, neg_div]

lemma normalProb_Ioi {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Ioi c) = stdNormalProb (Set.Iic (-c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioi c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ioi c = Set.Ioi (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h => (div_lt_iff₀ hσ).mpr (by linarith), fun h => by have := (div_lt_iff₀ hσ).mp h; linarith⟩
  rw [hpre, stdNormalProb_Ioi_eq_Ici, stdNormalProb_Ici_eq_Iic_neg, neg_div]

lemma normalProb_Iic {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Iic c) = stdNormalProb (Set.Iic (c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Iic c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Iic c = Set.Iic (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => (le_div_iff₀ hσ).mpr (by linarith), fun h => by have := (le_div_iff₀ hσ).mp h; linarith⟩
  rw [hpre]

lemma normalProb_Ioo {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    normalProb σ (Set.Ioo a b) = stdNormalProb (Set.Ioo (a / σ) (b / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioo a b) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ioo a b = Set.Ioo (a / σ) (b / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hσ).mpr (by linarith), (lt_div_iff₀ hσ).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := (div_lt_iff₀ hσ).mp h1; linarith, by have := (lt_div_iff₀ hσ).mp h2; linarith⟩
  rw [hpre]

/-- Lemma 3(2a): 1D Gaussian upper tail `P(Z ≥ a) ≤ (1/2) exp(-a²/2)` for `a ≥ 0`. -/
lemma stdNormalProb_Ici_le {a : ℝ} (ha : 0 ≤ a) :
    stdNormalProb (Set.Ici a) ≤ ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2)) := by
  rw [stdNormalProb_apply]
  have hm_a : IsNNMeas (fun x : ℝ => if x ∈ Set.Ici a then ENNReal.ofReal (gaussKernel x) else 0) :=
    IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ici_real a))
  have hm_0 : IsNNMeas (fun x : ℝ => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0) :=
    IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ici_real 0))
  have hshift := (leb1Int_add_right a hm_a).symm
  have hrew : ∀ x : ℝ, (if x + a ∈ Set.Ici a then ENNReal.ofReal (gaussKernel (x + a)) else 0) =
      if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0 := fun x => by
    by_cases hx : 0 ≤ x
    · have hxa : a ≤ x + a := by linarith
      simp only [Set.mem_Ici, if_pos hxa, if_pos hx]
    · have hxa : ¬(a ≤ x + a) := by linarith
      simp only [Set.mem_Ici, if_neg hxa, if_neg hx]
  have hm_shift : IsNNMeas (fun x : ℝ => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) := by
    have hcomp := hm_a.comp (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := a))))
    have hfun : (fun x : ℝ => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) =
        fun x : ℝ => if x + a ∈ Set.Ici a then ENNReal.ofReal (gaussKernel (x + a)) else 0 :=
      funext fun x => (hrew x).symm
    rw [hfun]; exact hcomp
  have hle_pt : ∀ x : ℝ,
      (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) ≤
      ENNReal.ofReal (expReal (-(a ^ 2) / 2)) *
        (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0) := by
    intro x
    by_cases hx : x ∈ Set.Ici (0 : ℝ)
    · rw [if_pos hx, if_pos hx, ← ENNReal.ofReal_mul (expReal_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      simp only [gaussKernel, ← expReal_add]
      apply expReal_mono
      have hx0 : 0 ≤ x := hx
      nlinarith [mul_nonneg hx0 ha]
    · rw [if_neg hx, if_neg hx, mul_zero]
  calc gaussZ⁻¹ * leb1Int (fun x => if x ∈ Set.Ici a then ENNReal.ofReal (gaussKernel x) else 0)
      = gaussZ⁻¹ * leb1Int (fun x => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel (x + a)) else 0) := by
        rw [hshift, leb1Int_congr hrew]
    _ ≤ gaussZ⁻¹ * leb1Int (fun x => ENNReal.ofReal (expReal (-(a ^ 2) / 2)) *
          (if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0)) := by
        gcongr
        exact leb1Int_mono hm_shift
          (hm_0.const_mul _ (ne_of_gt (ENNReal.ofReal_pos.mpr (expReal_pos _))) ENNReal.ofReal_ne_top) hle_pt
    _ = ENNReal.ofReal (expReal (-(a ^ 2) / 2)) * stdNormalProb (Set.Ici (0 : ℝ)) := by
        rw [leb1Int_const_mul _ ENNReal.ofReal_ne_top hm_0, mul_left_comm, ← stdNormalProb_apply]
    _ = ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2)) := by
        rw [stdNormalProb_Ici_zero, ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
          mul_comm]

lemma stdNormalCDF_neg_le_half_exp {a : ℝ} (ha : 0 ≤ a) :
    stdNormalCDF (-a) ≤ (1 / 2) * expReal (-(a ^ 2) / 2) := by
  unfold stdNormalCDF
  rw [← stdNormalProb_Ici_eq_Iic_neg a]
  calc (stdNormalProb (Set.Ici a)).toReal
      ≤ (ENNReal.ofReal ((1 / 2) * expReal (-(a ^ 2) / 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (stdNormalProb_Ici_le ha)
    _ = (1 / 2) * expReal (-(a ^ 2) / 2) :=
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (expReal_pos _).le)

lemma stdNormalCDF_neg_le_exp (a : ℝ) :
    stdNormalCDF (-a) ≤ expReal (-((max a 0) ^ 2 / 2)) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    have h1 := stdNormalCDF_neg_le_half_exp ha
    have hpos := expReal_pos (-(a ^ 2) / 2)
    have heq : -(a ^ 2 / 2) = -(a ^ 2) / 2 := by ring
    rw [heq]; linarith
  · push_neg at ha
    rw [max_eq_right ha.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, expReal_zero]
    exact stdNormalCDF_le_one (-a)

lemma normalProb_abs_ge_le {σ : ℝ} (hσ : 0 < σ) {c : ℝ} (hc : 0 ≤ c) :
    normalProb σ {x | c ≤ |x|} ≤ ENNReal.ofReal (expReal (-(c ^ 2) / (2 * σ ^ 2))) := by
  have hu : {x : ℝ | c ≤ |x|} = Set.Ici c ∪ Set.Iic (-c) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
    · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
  have hm1 : MeasurableSet (Set.Ici c) := measurableSet_Ici_real c
  have hm2 : MeasurableSet (Set.Iic (-c)) := measurableSet_Iic_real (-c)
  have hle_u : normalProb σ (Set.Ici c ∪ Set.Iic (-c)) ≤ normalProb σ (Set.Ici c) + normalProb σ (Set.Iic (-c)) := by
    have h2 : Set.Ici c ∪ Set.Iic (-c) = Set.Ici c ∪ (Set.Iic (-c) \ Set.Ici c) := by
      ext x; by_cases hx : x ∈ Set.Ici c <;> simp [hx]
    rw [h2, (normalProb σ).union_disjoint hm1 (hm2.diff hm1) disjoint_sdiff_self_right]
    gcongr
    exact (normalProb σ).mono (hm2.diff hm1) hm2 Set.diff_subset
  rw [hu]
  have h1 : normalProb σ (Set.Ici c) = stdNormalProb (Set.Ici (c / σ)) := by
    rw [normalProb_Ici hσ c, show -c / σ = -(c / σ) by ring, ← stdNormalProb_Ici_eq_Iic_neg]
  have h2 : normalProb σ (Set.Iic (-c)) = stdNormalProb (Set.Ici (c / σ)) := by
    rw [normalProb_Iic hσ (-c), show -c / σ = -(c / σ) by ring, ← stdNormalProb_Ici_eq_Iic_neg]
  have htail := stdNormalProb_Ici_le (div_nonneg hc hσ.le)
  have hexp_eq : -((c / σ) ^ 2) / 2 = -(c ^ 2) / (2 * σ ^ 2) := by
    field_simp [ne_of_gt hσ]
  rw [hexp_eq] at htail
  have hhalf_nn : 0 ≤ (1 / 2 : ℝ) * expReal (-(c ^ 2) / (2 * σ ^ 2)) :=
    mul_nonneg (by norm_num) (expReal_pos _).le
  calc normalProb σ (Set.Ici c ∪ Set.Iic (-c))
      ≤ normalProb σ (Set.Ici c) + normalProb σ (Set.Iic (-c)) := hle_u
    _ = stdNormalProb (Set.Ici (c / σ)) + stdNormalProb (Set.Ici (c / σ)) := by rw [h1, h2]
    _ ≤ ENNReal.ofReal ((1 / 2) * expReal (-(c ^ 2) / (2 * σ ^ 2))) +
        ENNReal.ofReal ((1 / 2) * expReal (-(c ^ 2) / (2 * σ ^ 2))) := add_le_add htail htail
    _ = ENNReal.ofReal (expReal (-(c ^ 2) / (2 * σ ^ 2))) := by
        rw [← ENNReal.ofReal_add hhalf_nn hhalf_nn]
        congr 1; ring

/-- Zero-calculus elementary Laurent–Massart log inequality:
`-logReal (1 - u) - u ≤ u² / (2 (1 - u))` for `0 ≤ u < 1`. -/
lemma neg_logReal_one_sub_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -logReal (1 - u) - u ≤ u ^ 2 / (2 * (1 - u)) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  let t : ℝ := u + u ^ 2 / (2 * (1 - u))
  have ht0 : 0 ≤ t := add_nonneg hu0 (div_nonneg (sq_nonneg u) (by positivity))
  have hpoly : 1 ≤ (1 - u) * (1 + t + t ^ 2 / 2) := by
    have hident : (1 - u) * (1 + t + t ^ 2 / 2) - 1 = u ^ 4 / (8 * (1 - u)) := by
      dsimp only [t]
      field_simp [ne_of_gt h1u]
      ring
    have hnn : 0 ≤ u ^ 4 / (8 * (1 - u)) := div_nonneg (by positivity) (by positivity)
    linarith
  have hexp_ge : 1 ≤ (1 - u) * expReal t :=
    hpoly.trans (mul_le_mul_of_nonneg_left (expReal_ge_one_add_sq ht0) h1u.le)
  have hinv_le : expReal (-t) ≤ 1 - u := by
    rw [expReal_neg]
    exact (inv_le_iff_one_le_mul₀' (expReal_pos t)).mpr (by linarith)
  have hlog : -t ≤ logReal (1 - u) := by
    have h := logReal_mono (expReal_pos (-t)) hinv_le
    rwa [logReal_expReal] at h
  dsimp only [t] at hlog
  linarith

/-- Exact `χ₁²` MGF: `E[exp(λ Z²)] = (1 - 2λ)^{-1/2}` for `Z ~ N(0, 1)` and `0 < λ < 1/2`. -/
lemma nnIntegral_stdNormalProb_exp_sq {lam : ℝ} (_hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    nnIntegral stdNormalProb (fun x => ENNReal.ofReal (expReal (lam * x ^ 2))) =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * lam))⁻¹) := by
  have h12 : 0 < 1 - 2 * lam := by linarith
  set c : ℝ := Real.sqrt (1 - 2 * lam)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h12
  have hc_sq : c ^ 2 = 1 - 2 * lam := Real.sq_sqrt h12.le
  have hm_exp : Measurable (fun x : ℝ => expReal (lam * x ^ 2)) :=
    measurable_of_continuous_borel (expReal_continuous.comp (continuous_const.mul (continuous_pow 2)))
  rw [nnIntegral_stdNormalProb (IsNNMeas.of_ofReal hm_exp)]
  have hrew : ∀ x : ℝ, ENNReal.ofReal (expReal (lam * x ^ 2)) * ENNReal.ofReal (gaussKernel x) =
      ENNReal.ofReal (gaussKernel (c * x)) := by
    intro x
    rw [← ENNReal.ofReal_mul (expReal_pos _).le]
    congr 1
    simp only [gaussKernel, ← expReal_add]
    congr 1
    have hcx : (c * x) ^ 2 = (1 - 2 * lam) * x ^ 2 := by rw [mul_pow, hc_sq]
    rw [hcx]; ring
  rw [leb1Int_congr hrew,
    leb1Int_mul_left (ne_of_gt hc_pos) (IsNNMeas.of_ofReal gaussKernel_measurable),
    abs_of_pos hc_pos, ← gaussZ_def, mul_left_comm,
    ENNReal.inv_mul_cancel gaussZ_ne_zero gaussZ_ne_top, mul_one]

lemma ennreal_iSup_mul_iSup_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, a n * b n) = (⨆ n, a n) * (⨆ n, b n) := by
  apply le_antisymm
  · exact iSup_le fun n => mul_le_mul (le_iSup a n) (le_iSup b n) (zero_le _) (zero_le _)
  · rw [ENNReal.iSup_mul]
    refine iSup_le fun m => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    exact (mul_le_mul (ha (le_max_left m n)) (hb (le_max_right m n)) (zero_le _) (zero_le _)).trans
      (le_iSup (fun k => a k * b k) (max m n))

private lemma measurable_min_const_real {α : Type*} [MeasurableSpace α] (M : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x => min M (f x)) :=
  (measurable_of_continuous_borel ((continuous_const (y := M)).min continuous_id)).comp hf

/-- Unbounded product-measure integral factorization for nonnegative measurable real functions. -/
lemma nnIntegral_prod_mul_ofReal_unbounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbMeas α) (ν : ProbMeas β)
    {f : α → ℝ} {g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) :
    nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (f p.1 * g p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) *
      nnIntegral ν (fun y => ENNReal.ofReal (g y)) := by
  let fK : ℕ → α → ℝ := fun K x => min ((2 ^ K : ℕ) : ℝ) (f x)
  let gK : ℕ → β → ℝ := fun K y => min ((2 ^ K : ℕ) : ℝ) (g y)
  have hfm : ∀ K, Measurable (fK K) := fun K => measurable_min_const_real _ hf
  have hgm : ∀ K, Measurable (gK K) := fun K => measurable_min_const_real _ hg
  have hfK_nn : ∀ K x, 0 ≤ fK K x := fun K x => le_min (by positivity) (hf_nn x)
  have hgK_nn : ∀ K y, 0 ≤ gK K y := fun K y => le_min (by positivity) (hg_nn y)
  have hfK_mono : ∀ K x, ENNReal.ofReal (fK K x) ≤ ENNReal.ofReal (fK (K + 1) x) := fun K x =>
    ENNReal.ofReal_le_ofReal (min_le_min_right (f x) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
  have hgK_mono : ∀ K y, ENNReal.ofReal (gK K y) ≤ ENNReal.ofReal (gK (K + 1) y) := fun K y =>
    ENNReal.ofReal_le_ofReal (min_le_min_right (g y) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
  have hsup_min : ∀ r : ℝ, 0 ≤ r → (⨆ K : ℕ, ENNReal.ofReal (min ((2 ^ K : ℕ) : ℝ) r)) = ENNReal.ofReal r := by
    intro r _
    apply le_antisymm
    · exact iSup_le fun K => ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · obtain ⟨K, hK⟩ := exists_nat_ge r
      have hr : r ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
      calc ENNReal.ofReal r = ENNReal.ofReal (min ((2 ^ K : ℕ) : ℝ) r) := by rw [min_eq_right hr]
        _ ≤ ⨆ K' : ℕ, ENNReal.ofReal (min ((2 ^ K' : ℕ) : ℝ) r) :=
          le_iSup (fun K' : ℕ => ENNReal.ofReal (min ((2 ^ K' : ℕ) : ℝ) r)) K
  have hpt_fg : (fun p : α × β => ENNReal.ofReal (f p.1 * g p.2)) =
      fun p => ⨆ K : ℕ, ENNReal.ofReal (fK K p.1 * gK K p.2) := by
    ext p
    simp_rw [ENNReal.ofReal_mul (hfK_nn _ p.1)]
    rw [ennreal_iSup_mul_iSup_of_monotone (monotone_nat_of_le_succ fun K => hfK_mono K p.1)
      (monotone_nat_of_le_succ fun K => hgK_mono K p.2),
      hsup_min (f p.1) (hf_nn p.1), hsup_min (g p.2) (hg_nn p.2), ENNReal.ofReal_mul (hf_nn p.1)]
  have hpt_f : (fun x : α => ENNReal.ofReal (f x)) = fun x => ⨆ K : ℕ, ENNReal.ofReal (fK K x) :=
    funext fun x => (hsup_min (f x) (hf_nn x)).symm
  have hpt_g : (fun y : β => ENNReal.ofReal (g y)) = fun y => ⨆ K : ℕ, ENNReal.ofReal (gK K y) :=
    funext fun y => (hsup_min (g y) (hg_nn y)).symm
  have hmeas_fg : ∀ K : ℕ, IsNNMeas (fun p : α × β => ENNReal.ofReal (fK K p.1 * gK K p.2)) :=
    fun K => IsNNMeas.of_ofReal (measurable_mul_real ((hfm K).comp measurable_fst) ((hgm K).comp measurable_snd))
  rw [hpt_fg, nnIntegral_iSup_of_monotone (prodProb μ ν) hmeas_fg
    (fun K p => ENNReal.ofReal_le_ofReal (mul_le_mul
      (min_le_min_right (f p.1) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
      (min_le_min_right (g p.2) (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)))
      (hgK_nn K p.2) (hfK_nn (K + 1) p.1)))]
  have hstep : ∀ K : ℕ, nnIntegral (prodProb μ ν) (fun p => ENNReal.ofReal (fK K p.1 * gK K p.2)) =
      nnIntegral μ (fun x => ENNReal.ofReal (fK K x)) * nnIntegral ν (fun y => ENNReal.ofReal (gK K y)) := fun K =>
    nnIntegral_prod_mul μ ν (hfm K) (hgm K) (by positivity : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ))
      (by positivity : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ)) (hfK_nn K) (hgK_nn K)
      (fun x => min_le_left _ _) (fun y => min_le_left _ _)
  simp_rw [hstep]
  rw [ennreal_iSup_mul_iSup_of_monotone
    (monotone_nat_of_le_succ fun K => nnIntegral_mono μ (IsNNMeas.of_ofReal (hfm K)).1 (IsNNMeas.of_ofReal (hfm K)).2
      (IsNNMeas.of_ofReal (hfm (K + 1))).1 (IsNNMeas.of_ofReal (hfm (K + 1))).2 (hfK_mono K))
    (monotone_nat_of_le_succ fun K => nnIntegral_mono ν (IsNNMeas.of_ofReal (hgm K)).1 (IsNNMeas.of_ofReal (hgm K)).2
      (IsNNMeas.of_ofReal (hgm (K + 1))).1 (IsNNMeas.of_ofReal (hgm (K + 1))).2 (hgK_mono K)),
    ← nnIntegral_iSup_of_monotone μ (fun K => IsNNMeas.of_ofReal (hfm K)) hfK_mono,
    ← nnIntegral_iSup_of_monotone ν (fun K => IsNNMeas.of_ofReal (hgm K)) hgK_mono,
    ← hpt_f, ← hpt_g]

private lemma measurable_finset_prod_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact measurable_mul_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finPiProb_succ_real {r : ℕ} (μs : Fin (r + 1) → ProbMeas ℝ) :
    finPiProb μs = (prodProb (μs 0) (finPiProb fun i : Fin r => μs i.succ)).map
      (fun p : ℝ × (Fin r → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2)
      (measurable_pi_iff.mpr fun i => Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i) := rfl

/-- Factorization of `nnIntegral` of a product of coordinate functions under `finPiProb`. -/
lemma nnIntegral_finPiProb_prod_ofReal : ∀ {r : ℕ} (μs : Fin r → ProbMeas ℝ)
    (f : Fin r → ℝ → ℝ),
    (∀ i, Measurable (f i)) →
    (∀ i t, 0 ≤ f i t) →
    nnIntegral (finPiProb μs) (fun x => ENNReal.ofReal (∏ i : Fin r, f i (x i))) =
      ∏ i : Fin r, nnIntegral (μs i) (fun t => ENNReal.ofReal (f i t)) := by
  intro r
  induction r with
  | zero =>
    intro μs f _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [nnIntegral_const_ofReal _ zero_le_one, ENNReal.ofReal_one]
  | succ r ih =>
    intro μs f hf hnn
    rw [Fin.prod_univ_succ, finPiProb_succ_real, nnIntegral_map]
    have hrew : (fun p : ℝ × (Fin r → ℝ) => ENNReal.ofReal (∏ i : Fin (r + 1), f i (Fin.cons (α := fun _ => ℝ) p.1 p.2 i))) =
        fun p : ℝ × (Fin r → ℝ) => ENNReal.ofReal (f 0 p.1 * ∏ i : Fin r, f i.succ (p.2 i)) := by
      ext ⟨x₀, xs⟩; congr 1; rw [Fin.prod_univ_succ]; simp
    rw [hrew, nnIntegral_prod_mul_ofReal_unbounded (μs 0) (finPiProb fun i => μs i.succ) (hf 0)
      (measurable_finset_prod_real Finset.univ (fun i (xs : Fin r → ℝ) => f i.succ (xs i))
        (fun i _ => (hf i.succ).comp (measurable_pi_apply i)))
      (hnn 0) (fun xs => Finset.prod_nonneg fun i _ => hnn i.succ (xs i)),
      ih (fun i => μs i.succ) (fun i => f i.succ) (fun i => hf i.succ) (fun i => hnn i.succ)]

/-- Markov's inequality for `nnIntegral` of a nonnegative measurable real function. -/
lemma mul_prob_le_nnIntegral_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c * μ {x | c ≤ f x} ≤ nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
  have hs : MeasurableSet {x | c ≤ f x} := hf (measurableSet_Ici_real c)
  have h1m : Measurable (fun x => if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0) :=
    measurable_ite_real hs measurable_const
  have hcm : Measurable (fun x => c * (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) :=
    measurable_const_mul_real c h1m
  have hind : nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) =
      μ {x | c ≤ f x} := by
    have heq : (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) =
        fun x => if x ∈ {x | c ≤ f x} then (1 : ℝ≥0∞) else 0 := by
      ext x; by_cases hx : c ≤ f x <;> simp [hx]
    rw [heq, nnIntegral_indicator_one μ hs]
  calc ENNReal.ofReal c * μ {x | c ≤ f x}
      = ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0)) := by
        rw [hind]
    _ = nnIntegral μ (fun x => ENNReal.ofReal (c * (if x ∈ {x | c ≤ f x} then (1 : ℝ) else 0))) :=
        (nnIntegral_const_mul_ofReal μ hc h1m zero_le_one
          (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)).symm
    _ ≤ nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
        refine nnIntegral_mono μ (IsNNMeas.of_ofReal hcm).1 (IsNNMeas.of_ofReal hcm).2
          (IsNNMeas.of_ofReal hf).1 (IsNNMeas.of_ofReal hf).2 fun x => ?_
        apply ENNReal.ofReal_le_ofReal
        by_cases hx : c ≤ f x
        · simp only [Set.mem_setOf_eq, if_pos hx, mul_one]; exact hx
        · simp only [Set.mem_setOf_eq, if_neg hx, mul_zero]; exact hf_nn x

/-- Lemma 3(3): Laurent–Massart `χ_r²` norm tail via elementary MGF. -/
lemma noiseProb_l2Norm_ge_le {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    noiseProb r σ {w : Fin r → ℝ | c ≤ l2Norm w} ≤
      ENNReal.ofReal (expReal (-((max (c / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
  have hm_l2 : Measurable (fun w : Fin r → ℝ => l2Norm w) :=
    measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun i _ =>
      (continuous_apply i).pow 2))
  have hm_set : MeasurableSet {w : Fin r → ℝ | c ≤ l2Norm w} := hm_l2 (measurableSet_Ici_real c)
  by_cases hle : c / σ - Real.sqrt r ≤ 0
  · rw [max_eq_right hle]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      expReal_zero, ENNReal.ofReal_one]
    exact (noiseProb r σ).le_one hm_set
  · push_neg at hle
    set t : ℝ := c / σ - Real.sqrt r
    have ht_pos : 0 < t := hle
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hc_pos : 0 < c := by
      have hcs : Real.sqrt r < c / σ := by linarith
      have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have : 0 < c / σ := lt_trans hsr hcs
      exact (div_pos_iff_of_pos_right hσ).mp this
    set x : ℝ := t ^ 2 / 2
    have hx_pos : 0 < x := by positivity
    set s : ℝ := Real.sqrt (x / (r : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hx_pos hr_pos)
    have hs_sq : s ^ 2 = x / (r : ℝ) := Real.sq_sqrt (div_nonneg hx_pos.le hr_pos.le)
    set lam : ℝ := s / (1 + 2 * s)
    have hlam0 : 0 < lam := div_pos hs_pos (by linarith)
    have hlam1 : lam < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + 2 * s)]; linarith
    have h12 : 1 - 2 * lam = (1 + 2 * s)⁻¹ := by
      dsimp only [lam]; field_simp [show (1 + 2 * s) ≠ 0 by linarith]; ring
    rw [max_eq_left ht_pos.le]
    -- Reduce to `stdNormalPi r` by scaling
    rw [noiseProb_eq_map_scale r σ hm_set]
    change stdNormalPi r ((fun z i => σ * z i) ⁻¹' {w | c ≤ l2Norm w}) ≤ _
    have hpre_sub : (fun z : Fin r → ℝ => fun i => σ * z i) ⁻¹' {w | c ≤ l2Norm w} ⊆
        {z : Fin r → ℝ | expReal (lam * (c / σ) ^ 2) ≤ ∏ i : Fin r, expReal (lam * (z i) ^ 2)} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_setOf_eq] at hz ⊢
      have hnorm : l2Norm (fun i => σ * z i) = σ * l2Norm z := by
        have h := l2Norm_smul σ z
        rw [abs_of_pos hσ] at h
        exact h
      rw [hnorm] at hz
      have hcs_le : c / σ ≤ l2Norm z := (div_le_iff₀ hσ).mpr (by linarith)
      have hsq_le : (c / σ) ^ 2 ≤ l2NormSq z := by
        rw [← l2Norm_sq z]
        exact pow_le_pow_left₀ (div_nonneg hc_pos.le hσ.le) hcs_le 2
      have hprod : (∏ i : Fin r, expReal (lam * (z i) ^ 2)) = expReal (lam * l2NormSq z) := by
        unfold l2NormSq
        rw [Finset.mul_sum]
        have hpe : ∀ (I : Finset (Fin r)) (g : Fin r → ℝ), ∏ i ∈ I, expReal (g i) = expReal (∑ i ∈ I, g i) := by
          intro I g
          classical
          induction I using Finset.induction_on with
          | empty => simp [expReal_zero]
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expReal_add]
        exact hpe Finset.univ (fun i => lam * (z i) ^ 2)
      rw [hprod]
      exact expReal_mono (mul_le_mul_of_nonneg_left hsq_le hlam0.le)
    have hf_meas : ∀ i : Fin r, Measurable (fun u : ℝ => expReal (lam * u ^ 2)) := fun _ =>
      measurable_of_continuous_borel (expReal_continuous.comp (continuous_const.mul (continuous_pow 2)))
    have hprod_meas : Measurable (fun z : Fin r → ℝ => ∏ i : Fin r, expReal (lam * (z i) ^ 2)) :=
      measurable_of_continuous_fin_real (continuous_finset_prod Finset.univ fun i _ =>
        expReal_continuous.comp (continuous_const.mul ((continuous_apply i).pow 2)))
    have hmono := (stdNormalPi r).mono
      ((measurable_pi_iff.mpr fun i => measurable_const_mul_real σ (measurable_pi_apply i)) hm_set)
      (hprod_meas (measurableSet_Ici_real _)) hpre_sub
    have hmarkov := mul_prob_le_nnIntegral_ofReal (stdNormalPi r) hprod_meas
      (fun z => Finset.prod_nonneg fun i _ => (expReal_pos _).le)
      (c := expReal (lam * (c / σ) ^ 2)) (expReal_pos _).le
    have hmgf : nnIntegral (stdNormalPi r) (fun z => ENNReal.ofReal (∏ i : Fin r, expReal (lam * (z i) ^ 2))) =
        ENNReal.ofReal (((Real.sqrt (1 - 2 * lam))⁻¹) ^ r) := by
      rw [stdNormalPi, nnIntegral_finPiProb_prod_ofReal _ _ hf_meas (fun _ _ => (expReal_pos _).le)]
      simp_rw [nnIntegral_stdNormalProb_exp_sq hlam0 hlam1]
      rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow (by positivity)]
    rw [hmgf] at hmarkov
    have hprob_le : stdNormalPi r {z : Fin r → ℝ | expReal (lam * (c / σ) ^ 2) ≤ ∏ i : Fin r, expReal (lam * (z i) ^ 2)} ≤
        ENNReal.ofReal (expReal (-(lam * (c / σ) ^ 2)) * ((Real.sqrt (1 - 2 * lam))⁻¹) ^ r) := by
      have hnz : ENNReal.ofReal (expReal (lam * (c / σ) ^ 2)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (expReal_pos _))
      have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (expReal (-(lam * (c / σ) ^ 2))))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (expReal_pos _).le, ← expReal_add, neg_add_cancel,
        expReal_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (expReal_pos _).le] at hmul
      exact hmul
    refine (hmono.trans hprob_le).trans (ENNReal.ofReal_le_ofReal ?_)
    -- Show `expReal (-(lam * (c/σ)^2)) * ((√(1 - 2λ))⁻¹)^r ≤ expReal (-x)`
    have hpow_exp : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ r = expReal (-(r : ℝ) / 2 * logReal (1 - 2 * lam)) := by
      have h12_pos : 0 < 1 - 2 * lam := by linarith
      have hsq1 : (Real.sqrt (1 - 2 * lam))⁻¹ = expReal (-(1 / 2) * logReal (1 - 2 * lam)) := by
        have hpos : 0 < expReal (-(1 / 2) * logReal (1 - 2 * lam)) := expReal_pos _
        have hsq_eq : (expReal (-(1 / 2) * logReal (1 - 2 * lam))) ^ 2 = (1 - 2 * lam)⁻¹ := by
          rw [sq, ← expReal_add, show -(1 / 2) * logReal (1 - 2 * lam) + -(1 / 2) * logReal (1 - 2 * lam) =
            -logReal (1 - 2 * lam) by ring, expReal_neg, expReal_logReal h12_pos]
        have hsr_sq : ((Real.sqrt (1 - 2 * lam))⁻¹) ^ 2 = (1 - 2 * lam)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt h12_pos.le]
        nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr h12_pos), hpos]
      rw [hsq1]
      have hnp : ∀ (n : ℕ) (a : ℝ), (expReal a) ^ n = expReal ((n : ℝ) * a) := by
        intro n a
        induction n with
        | zero => simp [expReal_zero]
        | succ n ihn => rw [pow_succ, ihn, ← expReal_add]; congr 1; push_cast; ring
      rw [hnp]; congr 1; ring
    rw [hpow_exp, ← expReal_add]
    apply expReal_mono
    have hlog := neg_logReal_one_sub_sub_le (by linarith : 0 ≤ 2 * lam) (by linarith : 2 * lam < 1)
    have hmgf_exp : -(r : ℝ) / 2 * logReal (1 - 2 * lam) ≤ (r : ℝ) * lam + (r : ℝ) * lam ^ 2 / (1 - 2 * lam) := by
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
      have h1 : (r : ℝ) / 2 * (-logReal (1 - 2 * lam) - 2 * lam) = -(r : ℝ) / 2 * logReal (1 - 2 * lam) - (r : ℝ) * lam := by ring
      have h2 : (r : ℝ) / 2 * ((2 * lam) ^ 2 / (2 * (1 - 2 * lam))) = (r : ℝ) * lam ^ 2 / (1 - 2 * lam) := by
        field_simp [show (1 - 2 * lam) ≠ 0 by linarith]
      linarith
    have hcs_sq : (r : ℝ) + 2 * (r : ℝ) * s * (1 + s) ≤ (c / σ) ^ 2 := by
      have hc_eq : c / σ = Real.sqrt r + t := by dsimp only [t]; ring
      rw [hc_eq]
      have hrt : (Real.sqrt r + t) ^ 2 = (r : ℝ) + 2 * Real.sqrt r * t + t ^ 2 := by
        rw [add_sq, Real.sq_sqrt hr_pos.le]
      have hts : t ^ 2 = 2 * (r : ℝ) * s ^ 2 := by
        rw [hs_sq]; dsimp only [x]; field_simp [ne_of_gt hr_pos]
      have hsr_t : Real.sqrt r * t = Real.sqrt 2 * ((r : ℝ) * s) := by
        have hpos1 : 0 ≤ Real.sqrt r * t := mul_nonneg (Real.sqrt_nonneg _) ht_pos.le
        have hpos2 : 0 ≤ Real.sqrt 2 * ((r : ℝ) * s) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr_pos.le hs_pos.le)
        have hsq_eq : (Real.sqrt r * t) ^ 2 = (Real.sqrt 2 * ((r : ℝ) * s)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hr_pos.le, hts, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
          ring
        nlinarith
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [mul_nonneg hr_pos.le hs_pos.le]
    have halg : -(lam * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) + ((r : ℝ) * lam + (r : ℝ) * lam ^ 2 / (1 - 2 * lam)) = -x := by
      rw [h12]
      dsimp only [lam]
      have h12s : (1 + 2 * s) ≠ 0 := by linarith
      have hstep : -(s / (1 + 2 * s) * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) +
          ((r : ℝ) * (s / (1 + 2 * s)) + (r : ℝ) * (s / (1 + 2 * s)) ^ 2 / (1 + 2 * s)⁻¹) = -((r : ℝ) * s ^ 2) := by
        field_simp [h12s]; ring
      rw [hstep, hs_sq]
      field_simp [ne_of_gt hr_pos]
    have hlam_cs : -(lam * (c / σ) ^ 2) ≤ -(lam * ((r : ℝ) + 2 * (r : ℝ) * s * (1 + s))) := by
      linarith [mul_le_mul_of_nonneg_left hcs_sq hlam0.le]
    have hxeq : -(t ^ 2 / 2) = -x := rfl
    rw [hxeq]
    linarith

lemma dotProduct_windowInsert_right {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1))
    (u : Fin d → ℝ) (y : Fin n → ℝ) :
    dotProduct (windowInsert hdn t u) y = dotProduct u (windowExtract hdn t y) := by
  simp only [dotProduct, windowInsert, windowExtract]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => t.1 ≤ i.1 ∧ i.1 < t.1 + d
  have hfilter : ∑ i : Fin n, (if h : t.1 ≤ i.1 ∧ i.1 < t.1 + d then u ⟨i.1 - t.1, by omega⟩ else 0) * y i =
      ∑ i ∈ S, (if h : t.1 ≤ i.1 ∧ i.1 < t.1 + d then u ⟨i.1 - t.1, by omega⟩ else 0) * y i := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [dif_neg hi, zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (k : Fin d) _ => (⟨t.1 + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1 - t.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro k _
    have hk : t.1 ≤ t.1 + k.1 ∧ t.1 + k.1 < t.1 + d := by omega
    rw [dif_pos hk]
    congr 2; ext; simp

lemma dotProduct_windowInsert {n d : ℕ} (hdn : d ≤ n) (t : Fin (n - d + 1))
    (u v : Fin d → ℝ) :
    dotProduct (windowInsert hdn t u) (windowInsert hdn t v) = dotProduct u v := by
  rw [dotProduct_windowInsert_right, windowExtract_windowInsert]; simp

/-- Specialization of Lemma 3(1): `projectedVec U hdn t ε ~ noiseProb r σ`. -/
lemma noiseProb_projectedVec_law {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hdn : d ≤ n) (σ : ℝ) (t : Fin (n - d + 1))
    {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ ((fun ε => projectedVec U hdn t ε) ⁻¹' E) = noiseProb r σ E := by
  let Q : Matrix (Fin n) (Fin r) ℝ := fun i l => windowInsert hdn t (fun k => U k l) i
  have hQ_orth : Q.transpose * Q = 1 := by
    ext l₁ l₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q]
    have hdot := dotProduct_windowInsert hdn t (fun k => U k l₁) (fun k => U k l₂)
    change dotProduct (windowInsert hdn t (fun k => U k l₁)) (windowInsert hdn t (fun k => U k l₂)) =
      (1 : Matrix (Fin r) (Fin r) ℝ) l₁ l₂
    rw [hdot]
    have hUij := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M l₁ l₂) hU
    simpa [Matrix.mul_apply, dotProduct] using hUij
  have hQ_eq : ∀ ε : Fin n → ℝ, Q.transpose.mulVec ε = projectedVec U hdn t ε := by
    intro ε; funext l
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, projectedVec]
    have hadj := dotProduct_windowInsert_right hdn t (fun k => U k l) ε
    simpa [dotProduct] using hadj
  have hpre : (fun ε => projectedVec U hdn t ε) ⁻¹' E = (fun ε => Q.transpose.mulVec ε) ⁻¹' E := by
    ext ε; simp [hQ_eq]
  rw [hpre]
  exact noiseProb_orthonormal_proj σ Q hQ_orth hE

/-- Specialization of Lemma 3(1): `-⟨a_hat_j, z_ε(τ_j)⟩ ~ normalProb σ`. -/
lemma noiseProb_neg_center_dot_law {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (j : Fin K)
    {A : Set ℝ} (hA : MeasurableSet A) :
    noiseProb n M.σ ((fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' A) =
      normalProb M.σ A := by
  let v : Fin d → ℝ := M.U.mulVec (unitDir M j)
  let Q : Matrix (Fin n) (Fin 1) ℝ := fun i _ => -windowInsert M.hdn (M.τ j) v i
  have hQ_orth : Q.transpose * Q = 1 := by
    ext a b
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    subst ha hb
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, Q, neg_mul_neg]
    change dotProduct (windowInsert M.hdn (M.τ j) v) (windowInsert M.hdn (M.τ j) v) = 1
    rw [dotProduct_windowInsert, ← l2NormSq_eq_dotProduct]
    have hUv : l2NormSq v = l2NormSq (unitDir M j) := by
      rw [l2NormSq_eq_dotProduct, l2NormSq_eq_dotProduct]
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
        M.hU, Matrix.transpose_one, Matrix.one_mulVec]
    rw [hUv, ← l2Norm_sq, l2Norm_unitDir, one_pow]
  have hQ_eq : ∀ ε : Fin n → ℝ, (Q.transpose.mulVec ε) 0 =
      -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) := by
    intro ε
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, neg_mul, Finset.sum_neg_distrib]
    congr 1
    have hadj := dotProduct_windowInsert_right M.hdn (M.τ j) v ε
    change dotProduct (windowInsert M.hdn (M.τ j) v) ε =
      dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)
    rw [hadj]
    dsimp only [v, projectedVec]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  let E : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ => x 0) ⁻¹' A
  have hE : MeasurableSet E := (measurable_pi_apply (0 : Fin 1)) hA
  have hpre : (fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' A =
      (fun ε => Q.transpose.mulVec ε) ⁻¹' E := by
    ext ε; simp [E, hQ_eq]
  rw [hpre, noiseProb_orthonormal_proj M.σ Q hQ_orth hE]
  have hE_pi : E = Set.univ.pi (fun _ : Fin 1 => A) := by
    ext x; simp only [E, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun hx i => by rw [Fin.eq_zero i]; exact hx, fun h => h 0⟩
  rw [hE_pi, noiseProb, finPiProb_univ_pi _ (fun _ => A) (fun _ => hA)]
  simp

/-- Dimensionless localization margin `Δ_loc = ((1 - γ) μ_min - σ √r) / (2 σ)`. -/
noncomputable def DeltaLoc {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  ((1 - shiftIncoherence M.U M.s_min) * M.μ_min - M.σ * Real.sqrt r) / (2 * M.σ)

/-- Worst-case sidelobe count `N̄_side = min(m - K, 2 (d - 1) K)`. -/
def barNSide {n d r K : ℕ} (_M : LinearSubspaceModel n d r K) : ℕ :=
  min (n - d + 1 - K) (2 * (d - 1) * K)

/-- Worst-case pure-null count `N̄_null = (m - K) - N̄_side`. -/
def barNNull {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℕ :=
  (n - d + 1 - K) - barNSide M

/-- Explicit finite-sample localization failure bound `δ̄_loc` (Lemma 3(4)). -/
noncomputable def barDeltaLoc {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  if 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 then
    min 1 (
      (K : ℝ) * stdNormalCDF (-DeltaLoc M) +
      (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
      (barNNull M : ℝ) * expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)))
  else 0

lemma barDeltaLoc_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    0 ≤ barDeltaLoc M := by
  unfold barDeltaLoc
  split_ifs
  · exact le_min zero_le_one (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (stdNormalCDF_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le)) (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le))
  · exact le_rfl

lemma barDeltaLoc_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    barDeltaLoc M ≤ 1 := by
  unfold barDeltaLoc
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

/-- Balanced localization failure event `E₁ᶜ` (empty in the exact degenerate cases `K = 0 ∨ d = 1 ∨ K = m`). -/
def locFailureEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : Set (Fin n → ℝ) :=
  if 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 then
    let c₁ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    (⋃ j : Fin K, {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)}) ∪
    (⋃ t ∈ sidelobeSet M, {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)}) ∪
    (⋃ t ∈ pureNullSet M, {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)})
  else ∅

lemma measurable_projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun ε : Fin n → ℝ => projectedVec U hdn t ε) := by
  refine measurable_pi_iff.mpr fun l => ?_
  change Measurable (fun ε : Fin n → ℝ => ∑ k : Fin d, U k l * ε ⟨t.1 + k.1, by omega⟩)
  exact measurable_finset_sum_real Finset.univ _ fun k _ =>
    measurable_const_mul_real (U k l) (measurable_pi_apply (⟨t.1 + k.1, by omega⟩ : Fin n))

lemma measurable_l2Norm_projectedVec {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun ε : Fin n → ℝ => l2Norm (projectedVec U hdn t ε)) :=
  (measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun i _ =>
    (continuous_apply i).pow 2))).comp (measurable_projectedVec U hdn t)

lemma measurable_scoreMap {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hdn : d ≤ n)
    (t : Fin (n - d + 1)) : Measurable (fun y : Fin n → ℝ => scoreMap U hdn y t) :=
  (measurable_of_continuous_fin_real (continuous_finset_sum Finset.univ fun i _ =>
    (continuous_apply i).pow 2)).comp (measurable_projectedVec U hdn t)

lemma locFailureEvent_measurable {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    MeasurableSet (locFailureEvent M) := by
  unfold locFailureEvent
  split_ifs
  · refine ((MeasurableSet.iUnion fun j => ?_).union (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_)).union
      (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ?_)
    · have hm : Measurable (fun ε : Fin n → ℝ => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) :=
        measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
          measurable_const_mul_real (unitDir M j l) ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j))))
      exact hm (measurableSet_Ici_real _)
    · exact (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real _)
    · exact (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real _)
  · exact MeasurableSet.empty

/-- Unified localization implication covering both non-degenerate Lemma 1(4) and degenerate Lemma 1(5). -/
lemma locEvent_implies_greedy {n d r K : ℕ} (M : LinearSubspaceModel n d r K) {ε : Fin n → ℝ}
    (hloc : ε ∉ locFailureEvent M) :
    let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))
    trueSet M ⊆ L.toFinset ∧
    (∀ t ∈ L, t ∉ trueSet M →
      scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t) ∧
    (1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1 → K ≤ L.length ∧ (L.take K).toFinset = trueSet M) := by
  by_cases hnd : 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1
  · unfold locFailureEvent at hloc
    rw [if_pos hnd] at hloc
    let c₁ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    have hc12 : c₁ + c₂ ≤ (1 - shiftIncoherence M.U M.s_min) * M.μ_min := by dsimp only [c₁, c₂]; linarith
    have hc13 : c₁ + c₃ ≤ M.μ_min := by dsimp only [c₁, c₃]; linarith
    have hgood : (∀ j : Fin K, -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) < c₁) ∧
        (∀ t ∈ sidelobeSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₂) ∧
        (∀ t ∈ pureNullSet M, l2Norm (projectedVec M.U M.hdn t ε) < c₃) := by
      refine ⟨fun j => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · by_contra hge; push_neg at hge
        exact hloc (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, hge⟩)))
      · by_contra hge; push_neg at hge
        exact hloc (Or.inl (Or.inr (Set.mem_biUnion ht hge)))
      · by_contra hge; push_neg at hge
        exact hloc (Or.inr (Set.mem_biUnion ht hge))
    have hL := greedyPeaks_localization M hc12 hc13 hgood
    refine ⟨?_, fun t ht hnot => (hL.2.2 t ht hnot).2, fun _ => ⟨hL.1, hL.2.1⟩⟩
    intro t ht
    rw [← hL.2.1, List.mem_toFinset] at ht
    exact List.mem_toFinset.mpr (List.mem_of_mem_take ht)
  · have hdeg : K = 0 ∨ K = n - d + 1 ∨ d = 1 := by
      have hKle : K ≤ n - d + 1 := by
        have hcard : K = (trueSet M).card := (trueSet_card M).symm
        have hsub : (trueSet M).card ≤ Fintype.card (Fin (n - d + 1)) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hsub
        omega
      have hd1 := M.hd
      omega
    have hD := greedyPeaks_degenerate_exact M hdeg ε
    exact ⟨hD.1, hD.2, fun h => absurd h hnd⟩

/-- Lemma 3(4): Explicit finite-sample localization failure probability bound `P(E₁ᶜ) ≤ δ̄_loc`. -/
lemma noiseProb_locFailureEvent_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    noiseProb n M.σ (locFailureEvent M) ≤ ENNReal.ofReal (barDeltaLoc M) := by
  by_cases hnd : 1 ≤ K ∧ 2 ≤ d ∧ K < n - d + 1
  · unfold locFailureEvent barDeltaLoc
    rw [if_pos hnd, if_pos hnd]
    let c₁ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min - M.σ * Real.sqrt r) / 2
    let c₂ := ((1 - shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    let c₃ := ((1 + shiftIncoherence M.U M.s_min) * M.μ_min + M.σ * Real.sqrt r) / 2
    set E_cen : Set (Fin n → ℝ) := ⋃ j : Fin K, {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)}
    set E_side : Set (Fin n → ℝ) := ⋃ t ∈ sidelobeSet M, {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)}
    set E_null : Set (Fin n → ℝ) := ⋃ t ∈ pureNullSet M, {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)}
    have hm_cen_j : ∀ j : Fin K, MeasurableSet {ε : Fin n → ℝ | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} :=
      fun j => (measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
        measurable_const_mul_real (unitDir M j l) ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j)))))
        (measurableSet_Ici_real c₁)
    have hm_side_t : ∀ t : Fin (n - d + 1), MeasurableSet {ε : Fin n → ℝ | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
      fun t => (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real c₂)
    have hm_null_t : ∀ t : Fin (n - d + 1), MeasurableSet {ε : Fin n → ℝ | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
      fun t => (measurable_l2Norm_projectedVec M.U M.hdn t) (measurableSet_Ici_real c₃)
    have hm_cen : MeasurableSet E_cen := MeasurableSet.iUnion hm_cen_j
    have hm_side : MeasurableSet E_side := MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hm_side_t t
    have hm_null : MeasurableSet E_null := MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hm_null_t t
    have hle1 : noiseProb n M.σ (E_cen ∪ E_side ∪ E_null) ≤ 1 :=
      (noiseProb n M.σ).le_one ((hm_cen.union hm_side).union hm_null)
    change noiseProb n M.σ (E_cen ∪ E_side ∪ E_null) ≤ _
    have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
      rcases le_total 1 x with h | h
      · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    rw [hofmin]
    refine le_min hle1 ?_
    have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
        noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
      intro A B hA hB
      have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
      gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.diff_subset
    have hcen_ub : noiseProb n M.σ E_cen ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) := by
      have hbi : E_cen = ⋃ j ∈ (Finset.univ : Finset (Fin K)),
          {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} := by ext ε; simp [E_cen]
      rw [hbi]
      calc noiseProb n M.σ (⋃ j ∈ (Finset.univ : Finset (Fin K)), _)
          ≤ ∑ j : Fin K, noiseProb n M.σ {ε | c₁ ≤ -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)} :=
            (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_cen_j j
        _ = ∑ _j : Fin K, ENNReal.ofReal (stdNormalCDF (-DeltaLoc M)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hlaw := noiseProb_neg_center_dot_law M j (measurableSet_Ici_real c₁)
            change noiseProb n M.σ ((fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ici c₁) = _
            rw [hlaw, normalProb_Ici M.hσ c₁]
            have hc1_eq : -c₁ / M.σ = -DeltaLoc M := by dsimp only [c₁, DeltaLoc]; field_simp [ne_of_gt M.hσ]
            rw [hc1_eq, stdNormalCDF, ENNReal.ofReal_toReal
              (ne_top_of_le_ne_top ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real _)))]
        _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg K),
              ENNReal.ofReal_natCast]
    have hside_ub : noiseProb n M.σ E_side ≤
        ENNReal.ofReal (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) := by
      calc noiseProb n M.σ E_side
          ≤ ∑ t ∈ sidelobeSet M, noiseProb n M.σ {ε | c₂ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
            (noiseProb n M.σ).biUnion_finset_le (sidelobeSet M) _ fun t _ => hm_side_t t
        _ ≤ ∑ _t ∈ sidelobeSet M, ENNReal.ofReal (expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hm_l2 : MeasurableSet {w : Fin r → ℝ | c₂ ≤ l2Norm w} :=
              (measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun i _ =>
                (continuous_apply i).pow 2))) (measurableSet_Ici_real c₂)
            have hlaw := noiseProb_projectedVec_law M.U M.hU M.hdn M.σ t hm_l2
            change noiseProb n M.σ ((fun ε => projectedVec M.U M.hdn t ε) ⁻¹' {w | c₂ ≤ l2Norm w}) ≤ _
            rw [hlaw]
            have hc2_eq : c₂ / M.σ - Real.sqrt r = DeltaLoc M := by
              dsimp only [c₂, DeltaLoc]; field_simp [ne_of_gt M.hσ]; ring
            simpa only [hc2_eq] using noiseProb_l2Norm_ge_le M.hr M.hσ c₂
        _ = ENNReal.ofReal (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hnull_ub : noiseProb n M.σ E_null ≤
        ENNReal.ofReal (((pureNullSet M).card : ℝ) *
          expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2))) := by
      calc noiseProb n M.σ E_null
          ≤ ∑ t ∈ pureNullSet M, noiseProb n M.σ {ε | c₃ ≤ l2Norm (projectedVec M.U M.hdn t ε)} :=
            (noiseProb n M.σ).biUnion_finset_le (pureNullSet M) _ fun t _ => hm_null_t t
        _ ≤ ∑ _t ∈ pureNullSet M, ENNReal.ofReal (expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2))) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hm_l2 : MeasurableSet {w : Fin r → ℝ | c₃ ≤ l2Norm w} :=
              (measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun i _ =>
                (continuous_apply i).pow 2))) (measurableSet_Ici_real c₃)
            have hlaw := noiseProb_projectedVec_law M.U M.hU M.hdn M.σ t hm_l2
            change noiseProb n M.σ ((fun ε => projectedVec M.U M.hdn t ε) ⁻¹' {w | c₃ ≤ l2Norm w}) ≤ _
            rw [hlaw]
            have hc3_eq : c₃ / M.σ - Real.sqrt r = DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ := by
              dsimp only [c₃, DeltaLoc]; field_simp [ne_of_gt M.hσ]; ring
            simpa only [hc3_eq] using noiseProb_l2Norm_ge_le M.hr M.hσ c₃
        _ = ENNReal.ofReal (((pureNullSet M).card : ℝ) *
              expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    -- Replace `(|S_side|, |S_null|)` by `(barNSide M, barNNull M)` using `e_null ≤ e_side`
    have hcard_sum : (sidelobeSet M).card + (pureNullSet M).card = n - d + 1 - K :=
      sidelobe_pureNull_card_sum M
    have hside_le : (sidelobeSet M).card ≤ barNSide M := sidelobeSet_card_le M
    have hbar_sum : barNSide M + barNNull M = n - d + 1 - K := by
      unfold barNNull barNSide; omega
    have hγ_nn : 0 ≤ shiftIncoherence M.U M.s_min := shiftIncoherence_nonneg M.U M.s_min
    have hexp_le : expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)) ≤
        expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) := by
      apply expReal_mono
      have hge : max (DeltaLoc M) 0 ≤ max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0 :=
        max_le_max_right 0 (by linarith [div_nonneg (mul_nonneg hγ_nn M.hμ_min.le) M.hσ.le])
      have hsq : (max (DeltaLoc M) 0) ^ 2 ≤ (max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hge 2
      linarith
    have hswap_real : ((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
        ((pureNullSet M).card : ℝ) * expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)) ≤
        (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
        (barNNull M : ℝ) * expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)) := by
      have hdiff_nat : ((barNSide M : ℝ) - ((sidelobeSet M).card : ℝ)) =
          ((pureNullSet M).card : ℝ) - (barNNull M : ℝ) := by
        have h1 : ((sidelobeSet M).card : ℝ) + ((pureNullSet M).card : ℝ) = ((n - d + 1 - K : ℕ) : ℝ) := by
          exact_mod_cast hcard_sum
        have h2 : (barNSide M : ℝ) + (barNNull M : ℝ) = ((n - d + 1 - K : ℕ) : ℝ) := by
          exact_mod_cast hbar_sum
        linarith
      have hdiff_nn : 0 ≤ (barNSide M : ℝ) - ((sidelobeSet M).card : ℝ) := by
        have : ((sidelobeSet M).card : ℝ) ≤ (barNSide M : ℝ) := by exact_mod_cast hside_le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hexp_le hdiff_nn
      have hmul2 : ((pureNullSet M).card : ℝ) * expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)) -
          (barNNull M : ℝ) * expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)) ≤
          (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) -
          ((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) := by
        rw [← sub_mul, ← sub_mul, ← hdiff_nat]; exact hmul
      linarith
    calc noiseProb n M.σ (E_cen ∪ E_side ∪ E_null)
        ≤ noiseProb n M.σ (E_cen ∪ E_side) + noiseProb n M.σ E_null :=
          hunion2 _ _ (hm_cen.union hm_side) hm_null
      _ ≤ noiseProb n M.σ E_cen + noiseProb n M.σ E_side + noiseProb n M.σ E_null :=
          add_le_add_left (hunion2 _ _ hm_cen hm_side) _
      _ ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M)) +
          ENNReal.ofReal (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2))) +
          ENNReal.ofReal (((pureNullSet M).card : ℝ) *
            expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2))) :=
          add_le_add (add_le_add hcen_ub hside_ub) hnull_ub
      _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M) +
            (((sidelobeSet M).card : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
             ((pureNullSet M).card : ℝ) *
               expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2)))) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le)
            (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le),
            ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (stdNormalCDF_nonneg _))
              (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le)
                (mul_nonneg (Nat.cast_nonneg _) (expReal_pos _).le))]
      _ ≤ ENNReal.ofReal ((K : ℝ) * stdNormalCDF (-DeltaLoc M) +
            (barNSide M : ℝ) * expReal (-((max (DeltaLoc M) 0) ^ 2 / 2)) +
            (barNNull M : ℝ) *
              expReal (-((max (DeltaLoc M + shiftIncoherence M.U M.s_min * M.μ_min / M.σ) 0) ^ 2 / 2))) := by
          apply ENNReal.ofReal_le_ofReal; linarith
  · unfold locFailureEvent barDeltaLoc
    rw [if_neg hnd, if_neg hnd, (noiseProb n M.σ).empty, ENNReal.ofReal_zero]

/-! ## Section 7C: Lemma 4 — Null Block-Max Calibration, Continuity, Bijection, Block-Tail Domination & Threshold Bounds -/

/-- Length-`d` subwindow at shift `t : Fin d` inside a canonical length-`(2d - 1)` null block. -/
def blockWindow (d : ℕ) (hd : 1 ≤ d) (t : Fin d) (z : Fin (2 * d - 1) → ℝ) : Fin d → ℝ :=
  fun k => z ⟨t.1 + k.1, by omega⟩

/-- Projected `r`-vector at shift `t : Fin d` inside a canonical length-`(2d - 1)` null block. -/
def blockProj {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (t : Fin d)
    (z : Fin (2 * d - 1) → ℝ) : Fin r → ℝ :=
  U.transpose.mulVec (blockWindow d hd t z)

/-- Mode A canonical block-max score `Z_A(z) = max_{t ∈ Fin d} ‖Uᵀ z_{t:t+d-1}‖₂²`. -/
noncomputable def blockScoreA {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun t : Fin d => l2NormSq (blockProj U hd t z))

/-- Mode B canonical block-max coordinate surrogate `Z_B(z) = max_{t ∈ Fin d} r max_{ℓ ∈ Fin r} (Uᵀ z_{t:t+d-1})_ℓ²`. -/
noncomputable def blockScoreB {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun t : Fin d =>
    (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2))

/-- Unified block-max calibration statistic `Z(z)` for Mode A or Mode B. -/
noncomputable def blockMaxScore (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (z : Fin (2 * d - 1) → ℝ) : ℝ :=
  match mode with
  | .scoreMax => blockScoreA U hd z
  | .coordMax => blockScoreB U hr hd z

/-- Exact calibrated null block-max p-value `p(u) = P(Z > u)` on `N(0, σ² I_{2d - 1})`. -/
noncomputable def nullPValue (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : ℝ) (u : ℝ) : ℝ :=
  (noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z}).toReal

lemma blockScoreA_nonneg {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : 0 ≤ blockScoreA U hd z :=
  (l2NormSq_nonneg _).trans (Finset.le_sup' (fun t : Fin d => l2NormSq (blockProj U hd t z)) (Finset.mem_univ ⟨0, hd⟩))

lemma blockScoreA_le_blockScoreB {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (z : Fin (2 * d - 1) → ℝ) : blockScoreA U hd z ≤ blockScoreB U hr hd z := by
  unfold blockScoreA blockScoreB
  refine Finset.sup'_le _ _ fun t _ => ?_
  have ht : l2NormSq (blockProj U hd t z) ≤
      (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2) := by
    unfold l2NormSq
    calc ∑ l : Fin r, (blockProj U hd t z l) ^ 2
        ≤ ∑ _l : Fin r, Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l' : Fin r => (blockProj U hd t z l') ^ 2) :=
          Finset.sum_le_sum fun l _ => Finset.le_sup' (fun l' : Fin r => (blockProj U hd t z l') ^ 2) (Finset.mem_univ l)
      _ = (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l' : Fin r => (blockProj U hd t z l') ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact ht.trans (Finset.le_sup' (fun t' : Fin d =>
    (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t' z l) ^ 2)) (Finset.mem_univ t))

lemma blockMaxScore_nonneg (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (z : Fin (2 * d - 1) → ℝ) : 0 ≤ blockMaxScore mode U hr hd z := by
  cases mode
  · exact blockScoreA_nonneg U hd z
  · exact (blockScoreA_nonneg U hd z).trans (blockScoreA_le_blockScoreB U hr hd z)

private lemma continuous_finset_sup' {α ι : Type*} [TopologicalSpace α] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → α → ℝ) (hf : ∀ i ∈ I, Continuous (f i)) :
    Continuous (fun x => I.sup' hI (fun i => f i x)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact absurd hI Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun x => (insert a s).sup' hI (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs (fun i => f i x)) := by
        ext x; exact Finset.sup'_insert hs _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max (ih hs fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs'
      have heq : (fun x => (insert a ∅ : Finset ι).sup' hI (fun i => f i x)) = f a := by
        ext x; simp
      rw [heq]; exact hf a (Finset.mem_insert_self a ∅)

lemma blockProj_continuous {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (t : Fin d) (l : Fin r) :
    Continuous (fun z : Fin (2 * d - 1) → ℝ => blockProj U hd t z l) := by
  change Continuous (fun z : Fin (2 * d - 1) → ℝ => ∑ k : Fin d, U k l * z ⟨t.1 + k.1, by omega⟩)
  exact continuous_finset_sum Finset.univ fun k _ =>
    continuous_const.mul (continuous_apply (⟨t.1 + k.1, by omega⟩ : Fin (2 * d - 1)))

lemma blockMaxScore_continuous (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) : Continuous (blockMaxScore mode U hr hd) := by
  cases mode
  · exact continuous_finset_sup' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _ fun t _ =>
      continuous_finset_sum Finset.univ fun l _ => (blockProj_continuous U hd t l).pow 2
  · exact continuous_finset_sup' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ _ fun t _ =>
      continuous_const.mul (continuous_finset_sup' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ _ fun l _ =>
        (blockProj_continuous U hd t l).pow 2)

lemma blockMaxScore_measurable (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) : Measurable (blockMaxScore mode U hr hd) :=
  measurable_of_continuous_fin_real (blockMaxScore_continuous mode U hr hd)

private lemma finset_sup'_const_mul {ι : Type*} (I : Finset ι) (hI : I.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ℝ) : I.sup' hI (fun i => c * g i) = c * I.sup' hI g := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' g hi) hc
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hI g
    rw [heq]; exact Finset.le_sup' (fun i => c * g i) hi₀

lemma blockMaxScore_smul (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (c : ℝ) (z : Fin (2 * d - 1) → ℝ) :
    blockMaxScore mode U hr hd (fun i => c * z i) = c ^ 2 * blockMaxScore mode U hr hd z := by
  have hproj : ∀ t l, blockProj U hd t (fun i => c * z i) l = c * blockProj U hd t z l := by
    intro t l
    simp only [blockProj, blockWindow, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  cases mode
  · unfold blockMaxScore blockScoreA
    have hrew : (fun t : Fin d => l2NormSq (blockProj U hd t (fun i => c * z i))) =
        fun t : Fin d => c ^ 2 * l2NormSq (blockProj U hd t z) := by
      funext t; unfold l2NormSq; simp_rw [hproj, mul_pow, ← Finset.mul_sum]
    rw [hrew, finset_sup'_const_mul _ _ (sq_nonneg c)]
  · unfold blockMaxScore blockScoreB
    have hrew : (fun t : Fin d => (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          (fun l : Fin r => (blockProj U hd t (fun i => c * z i) l) ^ 2)) =
        fun t : Fin d => c ^ 2 * ((r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
          (fun l : Fin r => (blockProj U hd t z l) ^ 2)) := by
      funext t
      have h1 : (fun l : Fin r => (blockProj U hd t (fun i => c * z i) l) ^ 2) =
          fun l : Fin r => c ^ 2 * (blockProj U hd t z l) ^ 2 := by
        funext l; rw [hproj, mul_pow]
      rw [h1, finset_sup'_const_mul _ _ (sq_nonneg c)]; ring
    rw [hrew, finset_sup'_const_mul _ _ (sq_nonneg c)]

lemma normalProb_sq_eq_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    normalProb σ {x : ℝ | x ^ 2 = y} = 0 := by
  by_cases hy : y < 0
  · have hemp : {x : ℝ | x ^ 2 = y} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg x]
    rw [hemp, (normalProb σ).empty]
  · push_neg at hy
    have hsub : {x : ℝ | x ^ 2 = y} ⊆ ({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      have hsq : x ^ 2 = (Real.sqrt y) ^ 2 := by rw [hx, Real.sq_sqrt hy]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hm1 : MeasurableSet {x : ℝ | x ^ 2 = y} :=
      (measurable_of_continuous_borel (continuous_pow 2)) (measurableSet_singleton_real y)
    have hm2 : MeasurableSet (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) :=
      (measurableSet_singleton_real _).union (measurableSet_singleton_real _)
    apply le_antisymm _ (zero_le _)
    have hu : normalProb σ (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) ≤
        normalProb σ {Real.sqrt y} + normalProb σ {-Real.sqrt y} := by
      have hsp : ({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y} =
          {Real.sqrt y} ∪ ({-Real.sqrt y} \ {Real.sqrt y}) := by
        ext x; by_cases hx : x ∈ ({Real.sqrt y} : Set ℝ) <;> simp [hx]
      rw [hsp, (normalProb σ).union_disjoint (measurableSet_singleton_real _)
        ((measurableSet_singleton_real _).diff (measurableSet_singleton_real _)) disjoint_sdiff_self_right]
      gcongr; exact (normalProb σ).mono ((measurableSet_singleton_real _).diff (measurableSet_singleton_real _))
        (measurableSet_singleton_real _) Set.diff_subset
    calc normalProb σ {x : ℝ | x ^ 2 = y}
        ≤ normalProb σ (({Real.sqrt y} : Set ℝ) ∪ {-Real.sqrt y}) := (normalProb σ).mono hm1 hm2 hsub
      _ ≤ normalProb σ {Real.sqrt y} + normalProb σ {-Real.sqrt y} := hu
      _ = 0 := by rw [normalProb_singleton hσ, normalProb_singleton hσ, add_zero]

lemma noiseProb_l2NormSq_eq_zero {r : ℕ} (hr : 1 ≤ r) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb r σ {w : Fin r → ℝ | l2NormSq w = u} = 0 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  change (prodProb (normalProb σ) (noiseProb r' σ))
    ((fun p : ℝ × (Fin r' → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) ⁻¹' {w | l2NormSq w = u}) = 0
  let A : Set (ℝ × (Fin r' → ℝ)) := (fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2) ⁻¹' {w | l2NormSq w = u}
  have hAm : MeasurableSet A := by
    have hcons_m : Measurable (fun p : ℝ × (Fin r' → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) :=
      measurable_pi_iff.mpr fun i => Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    exact hcons_m ((measurable_of_continuous_fin_real (continuous_finset_sum Finset.univ fun i _ =>
      (continuous_apply i).pow 2)) (measurableSet_singleton_real u))
  have hswap : prodProb (normalProb σ) (noiseProb r' σ) A =
      probExpect (noiseProb r' σ) (fun rest => normalProb σ {x : ℝ | (x, rest) ∈ A}) :=
    prodProb_symm (normalProb σ) (noiseProb r' σ) hAm
  rw [hswap]
  have hzero : (fun rest : Fin r' → ℝ => normalProb σ {x : ℝ | (x, rest) ∈ A}) = fun _ => 0 := by
    funext rest
    have hset : {x : ℝ | (x, rest) ∈ A} = {x : ℝ | x ^ 2 = u - l2NormSq rest} := by
      ext x
      simp only [A, Set.mem_preimage, Set.mem_setOf_eq, l2NormSq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      constructor <;> intro h <;> linarith
    rw [hset, normalProb_sq_eq_zero hσ]
  rw [hzero, probExpect_const _ 0 (zero_le 1)]

lemma noiseProb_blockProj_law {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hd : 1 ≤ d) (σ : ℝ) (t : Fin d) {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z) ⁻¹' E) = noiseProb r σ E := by
  have hd2 : d ≤ 2 * d - 1 := by omega
  let t' : Fin ((2 * d - 1) - d + 1) := ⟨t.1, by omega⟩
  have heq : ∀ z : Fin (2 * d - 1) → ℝ, blockProj U hd t z = projectedVec U hd2 t' z := by
    intro z; funext l
    simp only [blockProj, blockWindow, projectedVec, windowExtract, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, t']
  have hpre : (fun z => blockProj U hd t z) ⁻¹' E = (fun z => projectedVec U hd2 t' z) ⁻¹' E := by
    ext z; simp [heq]
  rw [hpre]
  exact noiseProb_projectedVec_law U hU hd2 σ t' hE

lemma noiseProb_blockProj_coord_law {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hd : 1 ≤ d) (σ : ℝ) (t : Fin d) (l : Fin r) {A : Set ℝ} (hA : MeasurableSet A) :
    noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z l) ⁻¹' A) = normalProb σ A := by
  let E : Set (Fin r → ℝ) := (fun w : Fin r → ℝ => w l) ⁻¹' A
  have hE : MeasurableSet E := (measurable_pi_apply l) hA
  have hpre : (fun z => blockProj U hd t z l) ⁻¹' A = (fun z => blockProj U hd t z) ⁻¹' E := rfl
  rw [hpre, noiseProb_blockProj_law U hU hd σ t hE]
  have hE_pi : E = Set.univ.pi (fun j : Fin r => if j = l then A else Set.univ) := by
    ext w; simp only [E, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hw j; split_ifs with hj; rwa [hj]; trivial
    · intro h; simpa using h l
  rw [hE_pi, noiseProb, finPiProb_univ_pi _ _ (fun j => by split_ifs; exact hA; exact MeasurableSet.univ)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), if_pos rfl]
  have hrest : ∏ j ∈ Finset.univ.erase l, normalProb σ (if j = l then A else Set.univ) = 1 :=
    Finset.prod_eq_one fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj), (normalProb σ).univ]
  rw [hrest, mul_one]

/-- Lemma 4(1a): Zero atoms `P(Z = u) = 0` for both Mode A and Mode B. -/
lemma noiseProb_blockMaxScore_eq_zero (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb (2 * d - 1) σ {z | blockMaxScore mode U hr hd z = u} = 0 := by
  have hm_eq : MeasurableSet {z : Fin (2 * d - 1) → ℝ | blockMaxScore mode U hr hd z = u} :=
    (blockMaxScore_measurable mode U hr hd) (measurableSet_singleton_real u)
  apply le_antisymm _ (zero_le _)
  cases mode
  · have hsub : {z : Fin (2 * d - 1) → ℝ | blockScoreA U hd z = u} ⊆
        ⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | l2NormSq (blockProj U hd t z) = u} := by
      intro z hz
      simp only [Set.mem_setOf_eq, blockScoreA] at hz
      obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun t : Fin d => l2NormSq (blockProj U hd t z))
      exact Set.mem_biUnion ht (by change l2NormSq (blockProj U hd t z) = u; linarith)
    have hmt : ∀ t : Fin d, MeasurableSet {z : Fin (2 * d - 1) → ℝ | l2NormSq (blockProj U hd t z) = u} :=
      fun t => (measurable_of_continuous_fin_real (continuous_finset_sum Finset.univ fun l _ =>
        (blockProj_continuous U hd t l).pow 2)) (measurableSet_singleton_real u)
    calc noiseProb (2 * d - 1) σ {z | blockScoreA U hd z = u}
        ≤ noiseProb (2 * d - 1) σ (⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | l2NormSq (blockProj U hd t z) = u}) :=
          (noiseProb (2 * d - 1) σ).mono hm_eq (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hmt t) hsub
      _ ≤ ∑ t : Fin d, noiseProb (2 * d - 1) σ {z | l2NormSq (blockProj U hd t z) = u} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun t _ => hmt t
      _ = ∑ _t : Fin d, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hm_l2 : MeasurableSet {w : Fin r → ℝ | l2NormSq w = u} :=
            (measurable_of_continuous_fin_real (continuous_finset_sum Finset.univ fun l _ =>
              (continuous_apply l).pow 2)) (measurableSet_singleton_real u)
          change noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z) ⁻¹' {w | l2NormSq w = u}) = 0
          rw [noiseProb_blockProj_law U hU hd σ t hm_l2, noiseProb_l2NormSq_eq_zero hr hσ u]
      _ = 0 := by simp
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hsub : {z : Fin (2 * d - 1) → ℝ | blockScoreB U hr hd z = u} ⊆
        ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)), {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} := by
      intro z hz
      simp only [Set.mem_setOf_eq, blockScoreB] at hz
      obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun t : Fin d => (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2))
      obtain ⟨l, _, hleq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun l : Fin r => (blockProj U hd t z l) ^ 2)
      refine Set.mem_biUnion (Finset.mem_univ (t, l)) ?_
      change (blockProj U hd t z l) ^ 2 = u / (r : ℝ)
      rw [hleq] at hteq
      have : (r : ℝ) * (blockProj U hd t z l) ^ 2 = u := by linarith
      field_simp [ne_of_gt hr_pos]; linarith
    have hmp : ∀ p : Fin d × Fin r, MeasurableSet {z : Fin (2 * d - 1) → ℝ | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} :=
      fun p => (measurable_of_continuous_fin_real ((blockProj_continuous U hd p.1 p.2).pow 2)) (measurableSet_singleton_real _)
    calc noiseProb (2 * d - 1) σ {z | blockScoreB U hr hd z = u}
        ≤ noiseProb (2 * d - 1) σ (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)),
            {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)}) :=
          (noiseProb (2 * d - 1) σ).mono hm_eq (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => hmp p) hsub
      _ ≤ ∑ p : Fin d × Fin r, noiseProb (2 * d - 1) σ {z | (blockProj U hd p.1 z p.2) ^ 2 = u / (r : ℝ)} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun p _ => hmp p
      _ = ∑ _p : Fin d × Fin r, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hmsq : MeasurableSet {x : ℝ | x ^ 2 = u / (r : ℝ)} :=
            (measurable_of_continuous_borel (continuous_pow 2)) (measurableSet_singleton_real _)
          change noiseProb (2 * d - 1) σ ((fun z => blockProj U hd p.1 z p.2) ⁻¹' {x : ℝ | x ^ 2 = u / (r : ℝ)}) = 0
          rw [noiseProb_blockProj_coord_law U hU hd σ p.1 p.2 hmsq, normalProb_sq_eq_zero hσ]
      _ = 0 := by simp

lemma noiseProb_blockMaxScore_ge_eq_gt (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    noiseProb (2 * d - 1) σ {z | u ≤ blockMaxScore mode U hr hd z} =
      noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z} := by
  have hu : {z | u ≤ blockMaxScore mode U hr hd z} =
      {z | u < blockMaxScore mode U hr hd z} ∪ {z | blockMaxScore mode U hr hd z = u} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hdisj : Disjoint {z | u < blockMaxScore mode U hr hd z} {z | blockMaxScore mode U hr hd z = u} := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; linarith
  have hm := blockMaxScore_measurable mode U hr hd
  have hm1 : MeasurableSet {z | u < blockMaxScore mode U hr hd z} := hm (measurableSet_Ioi_real u)
  have hm2 : MeasurableSet {z | blockMaxScore mode U hr hd z = u} := hm (measurableSet_singleton_real u)
  rw [hu, (noiseProb (2 * d - 1) σ).union_disjoint hm1 hm2 hdisj,
    noiseProb_blockMaxScore_eq_zero mode U hU hr hd hσ u, add_zero]

lemma nullPValue_nonneg (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ u : ℝ) : 0 ≤ nullPValue mode U hr hd σ u :=
  ENNReal.toReal_nonneg

lemma nullPValue_le_one (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ u : ℝ) : nullPValue mode U hr hd σ u ≤ 1 := by
  unfold nullPValue
  have hm := (blockMaxScore_measurable mode U hr hd) (measurableSet_Ioi_real u)
  calc (noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z}).toReal
      ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top ((noiseProb (2 * d - 1) σ).le_one hm)
    _ = 1 := by simp

lemma nullPValue_antitone (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hr : 1 ≤ r) (hd : 1 ≤ d) (σ : ℝ) : Antitone (nullPValue mode U hr hd σ) := by
  intro u₁ u₂ hu
  unfold nullPValue
  have hm := blockMaxScore_measurable mode U hr hd
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb (2 * d - 1) σ).le_one (hm (measurableSet_Ioi_real u₁))))
    ((noiseProb (2 * d - 1) σ).mono (hm (measurableSet_Ioi_real u₂)) (hm (measurableSet_Ioi_real u₁))
      fun z hz => lt_of_le_of_lt hu hz)

lemma nullPValue_zero (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    nullPValue mode U hr hd σ 0 = 1 := by
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ 0]
  have huniv : {z : Fin (2 * d - 1) → ℝ | 0 ≤ blockMaxScore mode U hr hd z} = Set.univ := by
    ext z; simp [blockMaxScore_nonneg]
  rw [huniv, (noiseProb (2 * d - 1) σ).univ]; simp

/-- Lemma 4(1b): Continuity of `nullPValue` on all of `ℝ`. -/
lemma nullPValue_continuous (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (nullPValue mode U hr hd σ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  set μ := noiseProb (2 * d - 1) σ
  set Z := blockMaxScore mode U hr hd
  have hmZ : Measurable Z := blockMaxScore_measurable mode U hr hd
  -- Right limit: `⋃ k, {Z > u + 1/(k+1)} = {Z > u}`
  have hright : ∃ k₁ : ℕ, nullPValue mode U hr hd σ u - nullPValue mode U hr hd σ (u + 1 / ((k₁ + 1 : ℕ) : ℝ)) < ε := by
    let s : ℕ → Set (Fin (2 * d - 1) → ℝ) := fun k => {z | u + 1 / ((k + 1 : ℕ) : ℝ) < Z z}
    have hsm : ∀ k, MeasurableSet (s k) := fun k => hmZ (measurableSet_Ioi_real _)
    have hs_mono : Monotone s := fun a b hab z hz => by
      have h1 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      simp only [s, Set.mem_setOf_eq] at hz ⊢; linarith
    have hs_union : (⋃ k : ℕ, s k) = {z | u < Z z} := by
      ext z; simp only [Set.mem_iUnion, Set.mem_setOf_eq, s]
      constructor
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      · intro hz
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        exact ⟨k, by push_cast at hk ⊢; linarith⟩
    have hsup := μ.iUnion_eq_iSup_of_monotone s hsm hs_mono
    rw [hs_union] at hsup
    by_contra hno; push_neg at hno
    have hle_b : ∀ k, μ (s k) ≤ ENNReal.ofReal (nullPValue mode U hr hd σ u - ε) := by
      intro k
      have hk : ε ≤ nullPValue mode U hr hd σ u - (μ (s k)).toReal := hno k
      have hnt : μ (s k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hsm k))
      rw [← ENNReal.ofReal_toReal hnt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hle_sup : μ {z | u < Z z} ≤ ENNReal.ofReal (nullPValue mode U hr hd σ u - ε) := by
      rw [hsup]; exact iSup_le hle_b
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_sup
    rw [ENNReal.toReal_ofReal'] at htr
    have h1 : nullPValue mode U hr hd σ u ≤ max (nullPValue mode U hr hd σ u - ε) 0 := htr
    rcases le_total 0 (nullPValue mode U hr hd σ u - ε) with hnn | hnp
    · rw [max_eq_left hnn] at h1; linarith
    · rw [max_eq_right hnp] at h1
      have h0 : nullPValue mode U hr hd σ u = 0 := le_antisymm h1 (nullPValue_nonneg mode U hr hd σ u)
      have hk0 := hno 0
      linarith [nullPValue_nonneg mode U hr hd σ (u + 1 / ((0 + 1 : ℕ) : ℝ))]
  -- Left limit: `⋂ k, {Z > u - 1/(k+1)} = {Z ≥ u}` and `μ {Z ≥ u} = μ {Z > u}`
  have hleft : ∃ k₂ : ℕ, nullPValue mode U hr hd σ (u - 1 / ((k₂ + 1 : ℕ) : ℝ)) - nullPValue mode U hr hd σ u < ε := by
    let s : ℕ → Set (Fin (2 * d - 1) → ℝ) := fun k => {z | u - 1 / ((k + 1 : ℕ) : ℝ) < Z z}
    have hsm : ∀ k, MeasurableSet (s k) := fun k => hmZ (measurableSet_Ioi_real _)
    have hs_anti : Antitone s := fun a b hab z hz => by
      have h1 : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      simp only [s, Set.mem_setOf_eq] at hz ⊢; linarith
    have hs_inter : (⋂ k : ℕ, s k) = {z | u ≤ Z z} := by
      ext z; simp only [Set.mem_iInter, Set.mem_setOf_eq, s]
      constructor
      · intro h
        by_contra hlt; push_neg at hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hzk := h k
        push_cast at hk hzk; linarith
      · intro h k
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hinf := μ.iInter_eq_iInf_of_antitone s hsm hs_anti
    rw [hs_inter, noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ u] at hinf
    by_contra hno; push_neg at hno
    have hge_b : ∀ k, ENNReal.ofReal (nullPValue mode U hr hd σ u + ε) ≤ μ (s k) := by
      intro k
      have hk : ε ≤ (μ (s k)).toReal - nullPValue mode U hr hd σ u := hno k
      have hnt : μ (s k) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hsm k))
      rw [← ENNReal.ofReal_toReal hnt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hge_inf : ENNReal.ofReal (nullPValue mode U hr hd σ u + ε) ≤ μ {z | u < Z z} := by
      rw [hinf]; exact le_iInf hge_b
    have hnt0 : μ {z | u < Z z} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one (hmZ (measurableSet_Ioi_real u)))
    have htr := ENNReal.toReal_mono hnt0 hge_inf
    rw [ENNReal.toReal_ofReal (add_nonneg (nullPValue_nonneg mode U hr hd σ u) hε.le)] at htr
    change nullPValue mode U hr hd σ u + ε ≤ nullPValue mode U hr hd σ u at htr
    linarith
  obtain ⟨k₁, hk₁⟩ := hright
  obtain ⟨k₂, hk₂⟩ := hleft
  refine ⟨min (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)), lt_min (by positivity) (by positivity), fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_lo : u - 1 / ((k₂ + 1 : ℕ) : ℝ) ≤ v := by
    have := (abs_lt.mp hv).1; have := min_le_right (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)); linarith
  have hv_hi : v ≤ u + 1 / ((k₁ + 1 : ℕ) : ℝ) := by
    have := (abs_lt.mp hv).2; have := min_le_left (1 / ((k₁ + 1 : ℕ) : ℝ)) (1 / ((k₂ + 1 : ℕ) : ℝ)); linarith
  have hp1 := nullPValue_antitone mode U hr hd σ hv_lo
  have hp2 := nullPValue_antitone mode U hr hd σ hv_hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Lemma 4(2a): `nullPValue` is strictly decreasing on `[0, ∞)`. -/
lemma nullPValue_strictAntiOn (mode : CalibrationMode) {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (nullPValue mode U hr hd σ) (Set.Ici 0) := by
  intro u₁ hu₁ u₂ _ hlt
  have hu1_nn : 0 ≤ u₁ := hu₁
  set u_mid : ℝ := (u₁ + u₂) / 2
  have humid_pos : 0 < u_mid := by dsimp only [u_mid]; linarith
  -- Construct witness `w` with `Z(w) ≥ 1 > 0`
  let w : Fin (2 * d - 1) → ℝ := fun i => if h : i.1 < d then U ⟨i.1, h⟩ ⟨0, hr⟩ else 0
  have hw_proj : blockProj U hd ⟨0, hd⟩ w ⟨0, hr⟩ = 1 := by
    simp only [blockProj, blockWindow, Matrix.mulVec, dotProduct, Matrix.transpose_apply, w]
    have hsum : ∑ k : Fin d, U k ⟨0, hr⟩ * (if h : 0 + k.1 < d then U ⟨0 + k.1, h⟩ ⟨0, hr⟩ else 0) =
        ∑ k : Fin d, U k ⟨0, hr⟩ * U k ⟨0, hr⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : 0 + k.1 < d := by omega
      rw [dif_pos hk]; congr 2; ext; simp
    rw [hsum]
    have h00 := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M ⟨0, hr⟩ ⟨0, hr⟩) hU
    simpa [Matrix.mul_apply] using h00
  have hw_pos : 0 < blockMaxScore mode U hr hd w := by
    have hA : 1 ≤ blockScoreA U hd w := by
      have h1 : (1 : ℝ) ≤ l2NormSq (blockProj U hd ⟨0, hd⟩ w) := by
        unfold l2NormSq
        calc (1 : ℝ) = (blockProj U hd ⟨0, hd⟩ w ⟨0, hr⟩) ^ 2 := by rw [hw_proj, one_pow]
          _ ≤ ∑ l : Fin r, (blockProj U hd ⟨0, hd⟩ w l) ^ 2 :=
            Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      exact h1.trans (Finset.le_sup' (fun t : Fin d => l2NormSq (blockProj U hd t w)) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
    cases mode
    · exact lt_of_lt_of_le zero_lt_one hA
    · exact lt_of_lt_of_le zero_lt_one (hA.trans (blockScoreA_le_blockScoreB U hr hd w))
  let c : ℝ := Real.sqrt (u_mid / blockMaxScore mode U hr hd w)
  let w₀ : Fin (2 * d - 1) → ℝ := fun i => c * w i
  have hw0_val : blockMaxScore mode U hr hd w₀ = u_mid := by
    rw [blockMaxScore_smul, show c ^ 2 = u_mid / blockMaxScore mode U hr hd w from
      Real.sq_sqrt (div_nonneg humid_pos.le hw_pos.le)]
    field_simp [ne_of_gt hw_pos]
  -- Open preimage `O = Z⁻¹(Ioo u₁ u₂)` contains an open product box around `w₀`
  let O : Set (Fin (2 * d - 1) → ℝ) := (blockMaxScore mode U hr hd) ⁻¹' Set.Ioo u₁ u₂
  have hO_open : IsOpen O := isOpen_Ioo.preimage (blockMaxScore_continuous mode U hr hd)
  have hw0_mem : w₀ ∈ O := by
    change blockMaxScore mode U hr hd w₀ ∈ Set.Ioo u₁ u₂
    rw [hw0_val]; exact ⟨by dsimp only [u_mid]; linarith, by dsimp only [u_mid]; linarith⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hO_open w₀ hw0_mem
  let box : Set (Fin (2 * d - 1) → ℝ) := Set.univ.pi fun i => Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)
  have hbox_sub : box ⊆ O := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    have hi := hz i (Set.mem_univ i)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hbox_pos : 0 < noiseProb (2 * d - 1) σ box := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => measurableSet_Ioo_real _ _)]
    have hterm_pos : ∀ i : Fin (2 * d - 1), 0 < normalProb σ (Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)) := by
      intro i
      rw [normalProb_Ioo hσ]
      exact stdNormalProb_Ioo_pos (div_lt_div_of_pos_right (by linarith) hσ)
    have hprod_ne : ∏ i : Fin (2 * d - 1), normalProb σ (Set.Ioo (w₀ i - δ / 2) (w₀ i + δ / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ne_of_gt (hterm_pos i)
    exact pos_iff_ne_zero.mpr hprod_ne
  -- `{Z > u₁} = {Z > u₂} ∪ {u₁ < Z ≤ u₂}` disjointly, and `box ⊆ {u₁ < Z ≤ u₂}`
  set μ := noiseProb (2 * d - 1) σ
  set Z := blockMaxScore mode U hr hd
  have hmZ := blockMaxScore_measurable mode U hr hd
  have hm1 : MeasurableSet {z | u₁ < Z z} := hmZ (measurableSet_Ioi_real u₁)
  have hm2 : MeasurableSet {z | u₂ < Z z} := hmZ (measurableSet_Ioi_real u₂)
  have hm_mid : MeasurableSet {z | u₁ < Z z ∧ Z z ≤ u₂} := hm1.inter (hmZ (measurableSet_Iic_real u₂))
  have hsplit : {z | u₁ < Z z} = {z | u₂ < Z z} ∪ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h; rcases lt_or_ge u₂ (Z z) with h2 | h2; exact Or.inl h2; exact Or.inr ⟨h, h2⟩
    · rintro (h | ⟨h, _⟩); exact lt_trans hlt h; exact h
  have hdisj : Disjoint {z | u₂ < Z z} {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    rw [Set.disjoint_left]; intro z h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; linarith
  have hmid_pos : 0 < μ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    have hbox_m : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioo_real _ _
    have hbox_mid : box ⊆ {z | u₁ < Z z ∧ Z z ≤ u₂} :=
      hbox_sub.trans fun z hz => ⟨hz.1, hz.2.le⟩
    exact lt_of_lt_of_le hbox_pos (μ.mono hbox_m hm_mid hbox_mid)
  have hadd : μ {z | u₁ < Z z} = μ {z | u₂ < Z z} + μ {z | u₁ < Z z ∧ Z z ≤ u₂} := by
    rw [hsplit, μ.union_disjoint hm2 hm_mid hdisj]
  have hnt1 : μ {z | u₁ < Z z} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm1)
  have hnt2 : μ {z | u₂ < Z z} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm2)
  have hntm : μ {z | u₁ < Z z ∧ Z z ≤ u₂} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (μ.le_one hm_mid)
  unfold nullPValue
  change (μ {z | u₂ < Z z}).toReal < (μ {z | u₁ < Z z}).toReal
  rw [hadd, ENNReal.toReal_add hnt2 hntm]
  linarith [ENNReal.toReal_pos (ne_of_gt hmid_pos) hntm]

/-- Mode A explicit tail upper bound on `nullPValue`. -/
lemma nullPValue_modeA_le {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (_hu : 0 ≤ u) :
    nullPValue .scoreMax U hr hd σ u ≤
      (d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)) := by
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt .scoreMax U hU hr hd hσ u]
  have hsub : {z : Fin (2 * d - 1) → ℝ | u ≤ blockScoreA U hd z} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} := by
    intro z hz
    simp only [Set.mem_setOf_eq, blockScoreA] at hz
    obtain ⟨t, ht, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun t : Fin d => l2NormSq (blockProj U hd t z))
    refine Set.mem_biUnion ht ?_
    change Real.sqrt u ≤ l2Norm (blockProj U hd t z)
    rw [l2Norm]; exact Real.sqrt_le_sqrt (by linarith)
  have hmt : ∀ t : Fin d, MeasurableSet {z : Fin (2 * d - 1) → ℝ | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} :=
    fun t => (measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun l _ =>
      (blockProj_continuous U hd t l).pow 2))) (measurableSet_Ici_real _)
  have hle_e : noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z} ≤
      ENNReal.ofReal ((d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
    calc noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z}
        ≤ noiseProb (2 * d - 1) σ (⋃ t ∈ (Finset.univ : Finset (Fin d)), {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)}) :=
          (noiseProb (2 * d - 1) σ).mono ((blockMaxScore_measurable .scoreMax U hr hd) (measurableSet_Ici_real u))
            (MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hmt t) hsub
      _ ≤ ∑ t : Fin d, noiseProb (2 * d - 1) σ {z | Real.sqrt u ≤ l2Norm (blockProj U hd t z)} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun t _ => hmt t
      _ ≤ ∑ _t : Fin d, ENNReal.ofReal (expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hm_l2 : MeasurableSet {w : Fin r → ℝ | Real.sqrt u ≤ l2Norm w} :=
            (measurable_of_continuous_fin_real (Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun l _ =>
              (continuous_apply l).pow 2))) (measurableSet_Ici_real _)
          change noiseProb (2 * d - 1) σ ((fun z => blockProj U hd t z) ⁻¹' {w | Real.sqrt u ≤ l2Norm w}) ≤ _
          rw [noiseProb_blockProj_law U hU hd σ t hm_l2]
          exact noiseProb_l2Norm_ge_le hr hσ (Real.sqrt u)
      _ = ENNReal.ofReal ((d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg d),
            ENNReal.ofReal_natCast]
  calc (noiseProb (2 * d - 1) σ {z | u ≤ blockScoreA U hd z}).toReal
      ≤ (ENNReal.ofReal ((d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
    _ = (d : ℝ) * expReal (-((max (Real.sqrt u / σ - Real.sqrt r) 0) ^ 2 / 2)) :=
        ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (expReal_pos _).le)

/-- Mode B explicit tail upper bound on `nullPValue`. -/
lemma nullPValue_modeB_le {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1)
    (hr : 1 ≤ r) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) {u : ℝ} (hu : 0 ≤ u) :
    nullPValue .coordMax U hr hd σ u ≤
      ((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  unfold nullPValue
  rw [← noiseProb_blockMaxScore_ge_eq_gt .coordMax U hU hr hd hσ u]
  set c : ℝ := Real.sqrt (u / (r : ℝ))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hsub : {z : Fin (2 * d - 1) → ℝ | u ≤ blockScoreB U hr hd z} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)), {z | c ≤ |blockProj U hd p.1 z p.2|} := by
    intro z hz
    simp only [Set.mem_setOf_eq, blockScoreB] at hz
    obtain ⟨t, _, hteq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (fun t : Fin d => (r : ℝ) * Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun l : Fin r => (blockProj U hd t z l) ^ 2))
    obtain ⟨l, _, hleq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      (fun l : Fin r => (blockProj U hd t z l) ^ 2)
    refine Set.mem_biUnion (Finset.mem_univ (t, l)) ?_
    change Real.sqrt (u / (r : ℝ)) ≤ |blockProj U hd t z l|
    rw [hleq] at hteq
    have hsq : u / (r : ℝ) ≤ (blockProj U hd t z l) ^ 2 := (div_le_iff₀ hr_pos).mpr (by linarith)
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hmp : ∀ p : Fin d × Fin r, MeasurableSet {z : Fin (2 * d - 1) → ℝ | c ≤ |blockProj U hd p.1 z p.2|} :=
    fun p => (measurable_of_continuous_fin_real (blockProj_continuous U hd p.1 p.2).abs) (measurableSet_Ici_real c)
  have hle_e : noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z} ≤
      ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
    calc noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z}
        ≤ noiseProb (2 * d - 1) σ (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin r)), {z | c ≤ |blockProj U hd p.1 z p.2|}) :=
          (noiseProb (2 * d - 1) σ).mono ((blockMaxScore_measurable .coordMax U hr hd) (measurableSet_Ici_real u))
            (MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => hmp p) hsub
      _ ≤ ∑ p : Fin d × Fin r, noiseProb (2 * d - 1) σ {z | c ≤ |blockProj U hd p.1 z p.2|} :=
          (noiseProb (2 * d - 1) σ).biUnion_finset_le Finset.univ _ fun p _ => hmp p
      _ ≤ ∑ _p : Fin d × Fin r, ENNReal.ofReal (expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hm_abs : MeasurableSet {x : ℝ | c ≤ |x|} :=
            (measurable_of_continuous_borel continuous_abs) (measurableSet_Ici_real c)
          change noiseProb (2 * d - 1) σ ((fun z => blockProj U hd p.1 z p.2) ⁻¹' {x : ℝ | c ≤ |x|}) ≤ _
          rw [noiseProb_blockProj_coord_law U hU hd σ p.1 p.2 hm_abs]
          have hcsq : -(c ^ 2) / (2 * σ ^ 2) = -u / (2 * (r : ℝ) * σ ^ 2) := by
            dsimp only [c]; rw [Real.sq_sqrt (div_nonneg hu hr_pos.le)]
            field_simp [ne_of_gt hr_pos, ne_of_gt hσ]
          simpa only [hcsq] using normalProb_abs_ge_le hσ hc_nn
      _ = ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg d)),
            ← Nat.cast_mul, mul_comm r d, ENNReal.ofReal_natCast]
  calc (noiseProb (2 * d - 1) σ {z | u ≤ blockScoreB U hr hd z}).toReal
      ≤ (ENNReal.ofReal (((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
    _ = ((r : ℝ) * (d : ℝ)) * expReal (-u / (2 * (r : ℝ) * σ ^ 2)) :=
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg d)) (expReal_pos _).le)

/-- Lemma 4(2b): Exact unique inverse existence on `[0, ∞)` for every `q ∈ (0, 1]`. -/
lemma existsUnique_nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃! u : ℝ, 0 ≤ u ∧ nullPValue mode U hr hd σ u = q := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  -- Pick explicit `u_hi ≥ 0` with `nullPValue ... u_hi ≤ q`
  have hex_hi : ∃ u_hi : ℝ, 0 ≤ u_hi ∧ nullPValue mode U hr hd σ u_hi ≤ q := by
    cases mode
    · let u_hi : ℝ := σ ^ 2 * (Real.sqrt r + Real.sqrt (2 * logReal ((d : ℝ) / q))) ^ 2
      have hdq : 1 ≤ (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by exact_mod_cast hd))
      have hlog_nn : 0 ≤ logReal ((d : ℝ) / q) := logReal_nonneg hdq
      have hu_nn : 0 ≤ u_hi := by positivity
      refine ⟨u_hi, hu_nn, ?_⟩
      have hsq : Real.sqrt u_hi = σ * (Real.sqrt r + Real.sqrt (2 * logReal ((d : ℝ) / q))) := by
        dsimp only [u_hi]
        rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, Real.sqrt_sq (by positivity)]
      have hsub : Real.sqrt u_hi / σ - Real.sqrt r = Real.sqrt (2 * logReal ((d : ℝ) / q)) := by
        rw [hsq]; field_simp [ne_of_gt hσ]; ring
      have htail := nullPValue_modeA_le U hU hr hd hσ hu_nn
      rw [hsub, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
        show -(2 * logReal ((d : ℝ) / q) / 2) = -logReal ((d : ℝ) / q) by ring,
        expReal_neg, expReal_logReal (div_pos hd_pos hq0)] at htail
      have hcancel : (d : ℝ) * ((d : ℝ) / q)⁻¹ = q := by field_simp [ne_of_gt hd_pos, ne_of_gt hq0]
      linarith
    · let u_hi : ℝ := 2 * (r : ℝ) * σ ^ 2 * logReal ((r : ℝ) * (d : ℝ) / q)
      have hrdq : 1 ≤ (r : ℝ) * (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by
        have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith))
      have hlog_nn : 0 ≤ logReal ((r : ℝ) * (d : ℝ) / q) := logReal_nonneg hrdq
      have hu_nn : 0 ≤ u_hi := by positivity
      refine ⟨u_hi, hu_nn, ?_⟩
      have htail := nullPValue_modeB_le U hU hr hd hσ hu_nn
      have harg : -u_hi / (2 * (r : ℝ) * σ ^ 2) = -logReal ((r : ℝ) * (d : ℝ) / q) := by
        dsimp only [u_hi]; field_simp [ne_of_gt hr_pos, ne_of_gt hσ]
      rw [harg, expReal_neg, expReal_logReal (div_pos (mul_pos hr_pos hd_pos) hq0)] at htail
      have hcancel : (r : ℝ) * (d : ℝ) * ((r : ℝ) * (d : ℝ) / q)⁻¹ = q := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hd_pos, ne_of_gt hq0]
      linarith
  obtain ⟨u_hi, hu_hi_nn, hu_hi_le⟩ := hex_hi
  have hivt := intermediate_value_Icc' hu_hi_nn
    ((nullPValue_continuous mode U hU hr hd hσ).continuousOn (s := Set.Icc 0 u_hi))
  have hmem : q ∈ Set.Icc (nullPValue mode U hr hd σ u_hi) (nullPValue mode U hr hd σ 0) :=
    ⟨hu_hi_le, by rw [nullPValue_zero mode U hU hr hd hσ]; exact hq1⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt hmem
  refine ⟨u, ⟨hu_mem.1, hu_eq⟩, fun u' ⟨hu'_nn, hu'_eq⟩ => ?_⟩
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · exfalso
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hu'_nn hu_mem.1 hlt
    linarith
  · rfl
  · exfalso
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hu_mem.1 hu'_nn hgt
    linarith

/-- Unique exact calibrated threshold `p⁻¹(q) ∈ [0, ∞)` for `q ∈ (0, 1]` (zero fallback branch). -/
noncomputable def nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) : ℝ :=
  Classical.choose (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)

lemma nullThreshold_nonneg (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ nullThreshold mode U hU hr hd hσ hq0 hq1 :=
  (Classical.choose_spec (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)).1.1

lemma nullPValue_nullThreshold (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    nullPValue mode U hr hd σ (nullThreshold mode U hU hr hd hσ hq0 hq1) = q :=
  (Classical.choose_spec (existsUnique_nullThreshold mode U hU hr hd hσ hq0 hq1)).1.2

lemma nullThreshold_le_iff (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    nullThreshold mode U hU hr hd hσ hq0 hq1 ≤ x ↔ nullPValue mode U hr hd σ x ≤ q := by
  set u := nullThreshold mode U hU hr hd hσ hq0 hq1
  have hu_nn : 0 ≤ u := nullThreshold_nonneg mode U hU hr hd hσ hq0 hq1
  have hu_eq : nullPValue mode U hr hd σ u = q := nullPValue_nullThreshold mode U hU hr hd hσ hq0 hq1
  constructor
  · intro hle; rw [← hu_eq]; exact nullPValue_antitone mode U hr hd σ hle
  · intro hle
    by_contra hlt; push_neg at hlt
    have := nullPValue_strictAntiOn mode U hU hr hd hσ hx hu_nn hlt
    linarith

lemma nullThreshold_anti (mode : CalibrationMode) {d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d)
    {σ : ℝ} (hσ : 0 < σ) {q₁ q₂ : ℝ} (hq10 : 0 < q₁) (hq11 : q₁ ≤ 1)
    (hq20 : 0 < q₂) (hq21 : q₂ ≤ 1) (hq : q₁ ≤ q₂) :
    nullThreshold mode U hU hr hd hσ hq20 hq21 ≤ nullThreshold mode U hU hr hd hσ hq10 hq11 := by
  rw [nullThreshold_le_iff mode U hU hr hd hσ hq20 hq21 (nullThreshold_nonneg mode U hU hr hd hσ hq10 hq11),
    nullPValue_nullThreshold]
  exact hq

/-- Lemma 4(3): Block-tail domination `P(Z_j ≥ u) ≤ p_A(u) ≤ p_B(u)` for every block `j`
(including the possibly shorter final block `B_{M_n}`). -/
lemma noiseProb_nullBlockMax_ge_le (mode : CalibrationMode) {n d r : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) (hr : 1 ≤ r) (hd : 1 ≤ d) (hdn : d ≤ n)
    {σ : ℝ} (hσ : 0 < σ) (j : Fin (blockCount n d)) (u : ℝ) :
    noiseProb n σ {ε | u ≤ nullBlockMax U hd hdn j ε} ≤
      ENNReal.ofReal (nullPValue mode U hr hd σ u) := by
  -- Extract length `L_j = min d (n - d + 1 - j*d) ∈ [1, d]` and window `W_len = L_j + d - 1 ≤ 2d - 1`
  have hj_lt : j.1 * d < n - d + 1 := by
    have hne := blockSet_nonempty hd hdn j
    obtain ⟨t, ht⟩ := hne
    rw [mem_blockSet_iff] at ht
    have hdiv : j.1 * d ≤ t.1 := by rw [← ht]; exact Nat.div_mul_le_self t.1 d
    omega
  let L : ℕ := min d (n - d + 1 - j.1 * d)
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_d : L ≤ d := min_le_left _ _
  let W : ℕ := L + d - 1
  have hW_le_2d : W ≤ 2 * d - 1 := by dsimp only [W]; omega
  have hjW_le_n : j.1 * d + W ≤ n := by dsimp only [W, L]; omega
  -- Sub-identity coordinate selection matrices `Q_n : Fin n × Fin W` and `Q_2d : Fin (2d-1) × Fin W`
  let Qn : Matrix (Fin n) (Fin W) ℝ := fun i k => if i.1 = j.1 * d + k.1 then 1 else 0
  let Q2 : Matrix (Fin (2 * d - 1)) (Fin W) ℝ := fun i k => if i.1 = k.1 then 1 else 0
  have hQn_orth : Qn.transpose * Qn = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Qn]
    let i₀ : Fin n := ⟨j.1 * d + k₁.1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [i₀]
      · have hne : k₁.1 ≠ k₂.1 := fun h => hk (Fin.ext h)
        simp [i₀, hk, hne]
    · intro i _ hi
      have hne : i.1 ≠ j.1 * d + k₁.1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQ2_orth : Q2.transpose * Q2 = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q2]
    let i₀ : Fin (2 * d - 1) := ⟨k₁.1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · by_cases hk : k₁ = k₂
      · subst hk; simp [i₀]
      · have hne : k₁.1 ≠ k₂.1 := fun h => hk (Fin.ext h)
        simp [i₀, hk, hne]
    · intro i _ hi
      have hne : i.1 ≠ k₁.1 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQn_mul : ∀ (ε : Fin n → ℝ) (k : Fin W), Qn.transpose.mulVec ε k = ε ⟨j.1 * d + k.1, by omega⟩ := by
    intro ε k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Qn]
    let i₀ : Fin n := ⟨j.1 * d + k.1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; have hne : i.1 ≠ j.1 * d + k.1 := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hQ2_mul : ∀ (z : Fin (2 * d - 1) → ℝ) (k : Fin W), Q2.transpose.mulVec z k = z ⟨k.1, by omega⟩ := by
    intro z k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q2]
    let i₀ : Fin (2 * d - 1) := ⟨k.1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; have hne : i.1 ≠ k.1 := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  -- Define truncated block-max score on `Fin W → ℝ`
  let truncScore : (Fin W → ℝ) → ℝ := fun v =>
    Finset.univ.sup' ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ fun s : Fin L =>
      l2NormSq (U.transpose.mulVec (fun m : Fin d => v ⟨s.1 + m.1, by omega⟩))
  have htrunc_cont : Continuous truncScore :=
    continuous_finset_sup' Finset.univ ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩ _ fun s _ =>
      continuous_finset_sum Finset.univ fun l _ =>
        (continuous_finset_sum Finset.univ fun (m : Fin d) _ =>
          continuous_const.mul (continuous_apply (⟨s.1 + m.1, by omega⟩ : Fin W))).pow 2
  have hA_meas : MeasurableSet {v : Fin W → ℝ | u ≤ truncScore v} :=
    (measurable_of_continuous_fin_real htrunc_cont) (measurableSet_Ici_real u)
  -- Identify `nullBlockMax U hd hdn j ε = truncScore (Qnᵀ *ᵥ ε)`
  have hmatch_n : ∀ ε : Fin n → ℝ, nullBlockMax U hd hdn j ε = truncScore (Qn.transpose.mulVec ε) := by
    intro ε
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun t ht => ?_
      rw [mem_blockSet_iff] at ht
      have ht_lo : j.1 * d ≤ t.1 := by rw [← ht]; exact Nat.div_mul_le_self t.1 d
      have ht_hi : t.1 < j.1 * d + d := by
        have hlt := Nat.lt_mul_div_succ t.1 (by omega : 0 < d)
        rw [ht] at hlt; linarith
      let s : Fin L := ⟨t.1 - j.1 * d, by dsimp only [L]; omega⟩
      have hsc_eq : scoreMap U hdn ε t =
          l2NormSq (U.transpose.mulVec (fun m : Fin d => (Qn.transpose.mulVec ε) ⟨s.1 + m.1, by omega⟩)) := by
        unfold scoreMap projectedVec
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQn_mul]
        change ε ⟨t.1 + m.1, _⟩ = ε ⟨j.1 * d + (s.1 + m.1), _⟩
        congr 1; ext; dsimp only [s]; omega
      rw [hsc_eq]
      exact Finset.le_sup' (fun s' : Fin L =>
        l2NormSq (U.transpose.mulVec (fun m : Fin d => (Qn.transpose.mulVec ε) ⟨s'.1 + m.1, by omega⟩))) (Finset.mem_univ s)
    · refine Finset.sup'_le _ _ fun s _ => ?_
      let t : Fin (n - d + 1) := ⟨j.1 * d + s.1, by dsimp only [L] at s; omega⟩
      have ht_mem : t ∈ blockSet n d j := by
        rw [mem_blockSet_iff]
        dsimp only [t]
        have hs_lt_d : s.1 < d := lt_of_lt_of_le s.2 hL_le_d
        rw [Nat.mul_comm j.1 d, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hs_lt_d, add_zero]
      have hsc_eq : l2NormSq (U.transpose.mulVec (fun m : Fin d => (Qn.transpose.mulVec ε) ⟨s.1 + m.1, by omega⟩)) =
          scoreMap U hdn ε t := by
        unfold scoreMap projectedVec
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQn_mul]
        change ε ⟨j.1 * d + (s.1 + m.1), _⟩ = ε ⟨t.1 + m.1, _⟩
        congr 1; ext; dsimp only [t]; omega
      rw [hsc_eq]
      exact Finset.le_sup' (scoreMap U hdn ε) ht_mem
  -- Dominate `truncScore (Q2ᵀ *ᵥ z) ≤ blockMaxScore mode U hr hd z`
  have hdom_2d : ∀ z : Fin (2 * d - 1) → ℝ, truncScore (Q2.transpose.mulVec z) ≤ blockMaxScore mode U hr hd z := by
    intro z
    have hA : truncScore (Q2.transpose.mulVec z) ≤ blockScoreA U hd z := by
      refine Finset.sup'_le _ _ fun s _ => ?_
      let s' : Fin d := ⟨s.1, lt_of_lt_of_le s.2 hL_le_d⟩
      have hsc_eq : l2NormSq (U.transpose.mulVec (fun m : Fin d => (Q2.transpose.mulVec z) ⟨s.1 + m.1, by omega⟩)) =
          l2NormSq (blockProj U hd s' z) := by
        unfold blockProj
        refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
        funext m
        rw [hQ2_mul]
        rfl
      rw [hsc_eq]
      exact Finset.le_sup' (fun t : Fin d => l2NormSq (blockProj U hd t z)) (Finset.mem_univ s')
    cases mode
    · exact hA
    · exact hA.trans (blockScoreA_le_blockScoreB U hr hd z)
  have hpre_n : {ε : Fin n → ℝ | u ≤ nullBlockMax U hd hdn j ε} =
      (fun ε => Qn.transpose.mulVec ε) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v} := by
    ext ε; simp [hmatch_n]
  have hsub_2d : (fun z : Fin (2 * d - 1) → ℝ => Q2.transpose.mulVec z) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v} ⊆
      {z | u ≤ blockMaxScore mode U hr hd z} := fun z hz => le_trans hz (hdom_2d z)
  calc noiseProb n σ {ε | u ≤ nullBlockMax U hd hdn j ε}
      = noiseProb W σ {v : Fin W → ℝ | u ≤ truncScore v} := by
        rw [hpre_n, noiseProb_orthonormal_proj σ Qn hQn_orth hA_meas]
    _ = noiseProb (2 * d - 1) σ ((fun z => Q2.transpose.mulVec z) ⁻¹' {v : Fin W → ℝ | u ≤ truncScore v}) :=
        (noiseProb_orthonormal_proj σ Q2 hQ2_orth hA_meas).symm
    _ ≤ noiseProb (2 * d - 1) σ {z | u ≤ blockMaxScore mode U hr hd z} :=
        (noiseProb (2 * d - 1) σ).mono (measurable_mulVec Q2.transpose hA_meas)
          ((blockMaxScore_measurable mode U hr hd) (measurableSet_Ici_real u)) hsub_2d
    _ = ENNReal.ofReal (nullPValue mode U hr hd σ u) := by
        rw [noiseProb_blockMaxScore_ge_eq_gt mode U hU hr hd hσ u, nullPValue]
        have hnt : noiseProb (2 * d - 1) σ {z | u < blockMaxScore mode U hr hd z} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top
            ((noiseProb (2 * d - 1) σ).le_one ((blockMaxScore_measurable mode U hr hd) (measurableSet_Ioi_real u)))
        exact (ENNReal.ofReal_toReal hnt).symm

/-- Lemma 4(4) explicit closed-form `√u_Bon^{ub}` upper bound for Bonferroni threshold. -/
noncomputable def sqrtThresholdUBBon {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  match mode with
  | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal ((n : ℝ) / M.α)))
  | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * (n : ℝ) / M.α))

/-- Lemma 4(4) explicit closed-form `√u_BH^{(K),ub}` upper bound for BH `K`-th threshold (`1 ≤ K`). -/
noncomputable def sqrtThresholdUBBH {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (_hK : 1 ≤ K) : ℝ :=
  match mode with
  | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal ((n : ℝ) / ((K : ℝ) * M.α))))
  | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * (n : ℝ) / ((K : ℝ) * M.α)))

lemma sqrt_nullThreshold_le_general {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {N : ℝ} (hN : (d : ℝ) / q ≤ N) :
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤
      match mode with
      | .scoreMax => M.σ * (Real.sqrt r + Real.sqrt (2 * logReal N))
      | .coordMax => M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * N)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := M.hd; omega : 0 < d)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by have := M.hr; omega : 0 < r)
  have hdq_ge1 : 1 ≤ (d : ℝ) / q := (one_le_div hq0).mpr (hq1.trans (by exact_mod_cast M.hd))
  have hN_ge1 : 1 ≤ N := hdq_ge1.trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge1
  cases mode
  · dsimp only
    set R : ℝ := M.σ * (Real.sqrt r + Real.sqrt (2 * logReal N))
    have hlog_nn : 0 ≤ logReal N := logReal_nonneg hN_ge1
    have hR_nn : 0 ≤ R := mul_nonneg M.hσ.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_sq hR_nn]
    apply Real.sqrt_le_sqrt
    rw [nullThreshold_le_iff .scoreMax M.U M.hU M.hr M.hd M.hσ hq0 hq1 (sq_nonneg R)]
    have htail := nullPValue_modeA_le M.U M.hU M.hr M.hd M.hσ (sq_nonneg R)
    rw [Real.sqrt_sq hR_nn] at htail
    have hsub : R / M.σ - Real.sqrt r = Real.sqrt (2 * logReal N) := by
      dsimp only [R]; field_simp [ne_of_gt M.hσ]; ring
    rw [hsub, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      show -(2 * logReal N / 2) = -logReal N by ring, expReal_neg, expReal_logReal hN_pos] at htail
    have hdiv : (d : ℝ) * N⁻¹ ≤ q := by
      rw [mul_inv_le_iff₀ hN_pos]
      have := (div_le_iff₀ hq0).mp hN
      linarith
    linarith
  · dsimp only
    set R : ℝ := M.σ * Real.sqrt (2 * (r : ℝ) * logReal ((r : ℝ) * N))
    have hrN_ge1 : 1 ≤ (r : ℝ) * N := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast M.hr
      nlinarith
    have hlog_nn : 0 ≤ logReal ((r : ℝ) * N) := logReal_nonneg hrN_ge1
    have hR_nn : 0 ≤ R := mul_nonneg M.hσ.le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hR_nn]
    apply Real.sqrt_le_sqrt
    rw [nullThreshold_le_iff .coordMax M.U M.hU M.hr M.hd M.hσ hq0 hq1 (sq_nonneg R)]
    have htail := nullPValue_modeB_le M.U M.hU M.hr M.hd M.hσ (sq_nonneg R)
    have hRsq : R ^ 2 = 2 * (r : ℝ) * M.σ ^ 2 * logReal ((r : ℝ) * N) := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have harg : -(R ^ 2) / (2 * (r : ℝ) * M.σ ^ 2) = -logReal ((r : ℝ) * N) := by
      rw [hRsq]; field_simp [ne_of_gt hr_pos, ne_of_gt M.hσ]
    rw [harg, expReal_neg, expReal_logReal (mul_pos hr_pos hN_pos)] at htail
    have hdiv : (r : ℝ) * (d : ℝ) * ((r : ℝ) * N)⁻¹ ≤ q := by
      rw [mul_inv_le_iff₀ (mul_pos hr_pos hN_pos)]
      have := (div_le_iff₀ hq0).mp hN
      nlinarith
    linarith

lemma sqrt_nullThreshold_bon_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤ sqrtThresholdUBBon M mode := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  have hN : (d : ℝ) / (M.α / (blockCount n d : ℝ)) ≤ (n : ℝ) / M.α := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ M.hα0.le
    exact_mod_cast blockCount_mul_le (n := n) (d := d)
  have h := sqrt_nullThreshold_le_general M mode hq0 hq1 hN
  cases mode
  · exact h
  · have hmul : (r : ℝ) * ((n : ℝ) / M.α) = (r : ℝ) * (n : ℝ) / M.α := by ring
    simpa only [sqrtThresholdUBBon, hmul] using h

lemma sqrt_nullThreshold_bh_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    Real.sqrt (nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1) ≤ sqrtThresholdUBBH M mode hK := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
    nlinarith [M.hα1]
  have hN : (d : ℝ) / ((K : ℝ) * M.α / (blockCount n d : ℝ)) ≤ (n : ℝ) / ((K : ℝ) * M.α) := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (mul_pos hK_pos M.hα0).le
    exact_mod_cast blockCount_mul_le (n := n) (d := d)
  have h := sqrt_nullThreshold_le_general M mode hq0 hq1 hN
  cases mode
  · exact h
  · have hmul : (r : ℝ) * ((n : ℝ) / ((K : ℝ) * M.α)) = (r : ℝ) * (n : ℝ) / ((K : ℝ) * M.α) := by ring
    simpa only [sqrtThresholdUBBH, hmul] using h

/-! ## Section 8: Literal Detection Procedures, Measurability, and Theorem 1 (Bonferroni FWER & Power) -/

/-- Exact characterization of the smallest-index maximizer `argmaxFin s A hA`. -/
lemma argmaxFin_eq_iff {m : ℕ} (s : Fin m → ℝ) (A : Finset (Fin m)) (hA : A.Nonempty) (t₀ : Fin m) :
    argmaxFin s A hA = t₀ ↔
      t₀ ∈ A ∧ (∀ u ∈ A, s u ≤ s t₀) ∧ (∀ u ∈ A, u.1 < t₀.1 → s u < s t₀) := by
  constructor
  · rintro rfl
    refine ⟨argmaxFin_mem s A hA, fun u hu => argmaxFin_ge s A hA hu, fun u hu hlt => ?_⟩
    have hle := argmaxFin_ge s A hA hu
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hmem : u ∈ A.filter (fun t => s t = A.sup' hA s) :=
        Finset.mem_filter.mpr ⟨hu, heq.trans (argmaxFin_eq_sup' s A hA)⟩
      have hmin : argmaxFin s A hA ≤ u := Finset.min'_le _ u hmem
      have : (argmaxFin s A hA).1 ≤ u.1 := hmin
      omega
  · rintro ⟨ht0A, hmax, hstrict⟩
    set t := argmaxFin s A hA
    have htA : t ∈ A := argmaxFin_mem s A hA
    have hst : s t = s t₀ := le_antisymm (hmax t htA) (argmaxFin_ge s A hA ht0A)
    have hmem0 : t₀ ∈ A.filter (fun u => s u = A.sup' hA s) :=
      Finset.mem_filter.mpr ⟨ht0A, hst.symm.trans (argmaxFin_eq_sup' s A hA)⟩
    have hle : t.1 ≤ t₀.1 := Finset.min'_le _ t₀ hmem0
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso; have := hstrict t htA hlt; linarith
    · exact Fin.ext heq

lemma measurable_scoreMap_obs {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (t : Fin (n - d + 1)) :
    Measurable (fun ε : Fin n → ℝ => scoreMap M.U M.hdn (observedSignal M ε) t) := by
  have hcont : Continuous (fun ε : Fin n → ℝ => scoreMap M.U M.hdn (observedSignal M ε) t) := by
    unfold scoreMap l2NormSq projectedVec windowExtract observedSignal
    refine continuous_finset_sum Finset.univ fun l _ => ?_
    refine Continuous.pow ?_ 2
    change Continuous (fun ε : Fin n → ℝ => ∑ k : Fin d, M.U k l * (cleanSignal M + ε) ⟨t.1 + k.1, by have := M.hdn; omega⟩)
    exact continuous_finset_sum Finset.univ fun k _ =>
      continuous_const.mul (continuous_const.add (continuous_apply (⟨t.1 + k.1, by have := M.hdn; omega⟩ : Fin n)))
  exact measurable_of_continuous_fin_real hcont

lemma measurableSet_greedyPeaksAux_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K) :
    ∀ (A : Finset (Fin (n - d + 1))) (L : List (Fin (n - d + 1))),
      MeasurableSet {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = L} := by
  intro A
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    intro L
    by_cases hAne : A.Nonempty
    · cases L with
      | nil =>
        have hemp : {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = []} = ∅ := by
          ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rw [greedyPeaksAux, dif_pos hAne]; simp
        rw [hemp]; exact MeasurableSet.empty
      | cons t₀ L' =>
        have heq : {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = t₀ :: L'} =
            {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} ∩
            {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) (eraseNbhd d A t₀) = L'} := by
          ext ε
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          rw [greedyPeaksAux, dif_pos hAne, List.cons.injEq]
          constructor
          · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
          · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
        rw [heq]
        have hm1 : MeasurableSet {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} := by
          by_cases ht0A : t₀ ∈ A
          · have hch : {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} =
                (⋂ u ∈ A, {ε | scoreMap M.U M.hdn (observedSignal M ε) u ≤ scoreMap M.U M.hdn (observedSignal M ε) t₀}) ∩
                (⋂ u ∈ A, ⋂ (_ : u.1 < t₀.1), {ε | scoreMap M.U M.hdn (observedSignal M ε) u < scoreMap M.U M.hdn (observedSignal M ε) t₀}) := by
              ext ε
              simp only [Set.mem_setOf_eq, argmaxFin_eq_iff, ht0A, true_and, Set.mem_inter_iff, Set.mem_iInter]
            rw [hch]
            refine (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_).inter
              (MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
            · have hdiff : Measurable (fun ε : Fin n → ℝ =>
                  scoreMap M.U M.hdn (observedSignal M ε) t₀ - scoreMap M.U M.hdn (observedSignal M ε) u) :=
                measurable_add_real (measurable_scoreMap_obs M t₀) (measurable_neg_real (measurable_scoreMap_obs M u))
              have hset : {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) u ≤ scoreMap M.U M.hdn (observedSignal M ε) t₀} =
                  (fun ε => scoreMap M.U M.hdn (observedSignal M ε) t₀ - scoreMap M.U M.hdn (observedSignal M ε) u) ⁻¹' Set.Ici 0 := by
                ext ε; simp [sub_nonneg]
              rw [hset]; exact hdiff (measurableSet_Ici_real 0)
            · have hdiff : Measurable (fun ε : Fin n → ℝ =>
                  scoreMap M.U M.hdn (observedSignal M ε) t₀ - scoreMap M.U M.hdn (observedSignal M ε) u) :=
                measurable_add_real (measurable_scoreMap_obs M t₀) (measurable_neg_real (measurable_scoreMap_obs M u))
              have hset : {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) u < scoreMap M.U M.hdn (observedSignal M ε) t₀} =
                  (fun ε => scoreMap M.U M.hdn (observedSignal M ε) t₀ - scoreMap M.U M.hdn (observedSignal M ε) u) ⁻¹' Set.Ioi 0 := by
                ext ε; simp [sub_pos]
              rw [hset]; exact hdiff (measurableSet_Ioi_real 0)
          · have hemp : {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} = ∅ := by
              ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              intro h; exact ht0A (h ▸ argmaxFin_mem _ A hAne)
            rw [hemp]; exact MeasurableSet.empty
        by_cases ht0A : t₀ ∈ A
        · exact hm1.inter (ih (eraseNbhd d A t₀).card (hcard ▸ eraseNbhd_card_lt M.hd ht0A) (eraseNbhd d A t₀) rfl L')
        · have hemp : {ε : Fin n → ℝ | argmaxFin (scoreMap M.U M.hdn (observedSignal M ε)) A hAne = t₀} = ∅ := by
            ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            intro h; exact ht0A (h ▸ argmaxFin_mem _ A hAne)
          rw [hemp, Set.empty_inter]; exact MeasurableSet.empty
    · have hset : {ε : Fin n → ℝ | greedyPeaksAux d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) A = L} =
          {ε : Fin n → ℝ | ([] : List (Fin (n - d + 1))) = L} := by
        ext ε; simp only [Set.mem_setOf_eq]; rw [greedyPeaksAux, dif_neg hAne]
      rw [hset]; exact MeasurableSet.const _

lemma measurableSet_greedyPeaksList_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (L : List (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n → ℝ | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} :=
  measurableSet_greedyPeaksAux_eq M Finset.univ L

/-- Literal Bonferroni detection set: greedy peaks with calibrated `p(S^Y(t)) ≤ α / M_n`. -/
noncomputable def bonferroniDetect {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : Finset (Fin (n - d + 1)) :=
  let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  L.toFinset.filter (fun t =>
    nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y t) ≤ M.α / (blockCount n d : ℝ))

/-- Literal Benjamini–Hochberg cutoff `k̂ = max {k ∈ {1, ..., q} | p(S^Y(t_k)) ≤ k α / M_n}` (or `0`). -/
noncomputable def bhCutoff {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : ℕ :=
  let L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  let S := (Finset.Icc 1 L.length).filter fun k =>
    if h : 1 ≤ k ∧ k ≤ L.length then
      nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y (L[k - 1]'(by omega))) ≤
        (k : ℝ) * M.α / (blockCount n d : ℝ)
    else False
  if hS : S.Nonempty then S.max' hS else 0

/-- Literal Benjamini–Hochberg detection set `{t_1, ..., t_{k̂}}`. -/
noncomputable def bhDetect {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) : Finset (Fin (n - d + 1)) :=
  ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).take (bhCutoff M mode y)).toFinset

/-- Total discovery count `R = |D̂|`. -/
def detR {m : ℕ} (D : Finset (Fin m)) : ℕ := D.card

/-- False discovery count `V = |D̂ \ T*|`. -/
def detV {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (D : Finset (Fin (n - d + 1))) : ℕ :=
  (D \ trueSet M).card

/-- Exact finite-sample Bonferroni Family-Wise Error Rate `FWER = Pr(V ≥ 1)`. -/
noncomputable def bonferroniFWER {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}).toReal

/-- Exact finite-sample Bonferroni simultaneous exact support-recovery power `Pr(T* ⊆ D̂_Bon)`. -/
noncomputable def bonferroniPower {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)}).toReal

/-- Exact finite-sample BH simultaneous exact support-recovery power `Pr(T* ⊆ D̂_BH)`. -/
noncomputable def bhPower {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (noiseProb n M.σ {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}).toReal

/-- Exact finite-sample BH False Discovery Rate `FDR = E[V / max(R, 1)]`. -/
noncomputable def bhFDR {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal ((detV M (bhDetect M mode (observedSignal M ε)) : ℝ) /
      (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ))).toReal

/-- Exact finite-sample BH marginal False Discovery Rate `mFDR = E[V] / E[max(R, 1)]`. -/
noncomputable def bhMFDR {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal /
  (nnIntegral (noiseProb n M.σ) fun ε =>
    ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal

lemma bonferroniDetect_eq_filter_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
    bonferroniDetect M mode y =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).toFinset.filter
        (fun t => nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤ scoreMap M.U M.hdn y t) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  unfold bonferroniDetect
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  exact (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (l2NormSq_nonneg _)).symm

lemma bhCutoff_le_length {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    bhCutoff M mode y ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length := by
  unfold bhCutoff
  dsimp only
  split_ifs with hS
  · have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
    exact (Finset.mem_Icc.mp hmem.1).2
  · exact Nat.zero_le _

lemma bhCutoff_le_blockCount {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    bhCutoff M mode y ≤ blockCount n d :=
  (bhCutoff_le_length M mode y).trans (greedyPeaksList_length_le_blockCount M.hd M.hdn _)

lemma bhCutoff_ge_of_mem {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkl : k ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length)
    (hp : nullPValue mode M.U M.hr M.hd M.σ
      (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[k - 1]'(by omega))) ≤
      (k : ℝ) * M.α / (blockCount n d : ℝ)) :
    k ≤ bhCutoff M mode y := by
  unfold bhCutoff
  dsimp only
  have hmem : k ∈ (Finset.Icc 1 (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length).filter fun k' =>
      if h : 1 ≤ k' ∧ k' ≤ (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).length then
        nullPValue mode M.U M.hr M.hd M.σ
          (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[k' - 1]'(by omega))) ≤
          (k' : ℝ) * M.α / (blockCount n d : ℝ)
      else False := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkl⟩, ?_⟩
    rw [dif_pos ⟨hk1, hkl⟩]; exact hp
  rw [dif_pos ⟨k, hmem⟩]
  exact Finset.le_max' _ k hmem

lemma bhCutoff_spec_pos {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) (hpos : 1 ≤ bhCutoff M mode y) :
    nullPValue mode M.U M.hr M.hd M.σ
      (scoreMap M.U M.hdn y ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y))[bhCutoff M mode y - 1]'(by
        have := bhCutoff_le_length M mode y; omega))) ≤
      (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) := by
  set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn y)
  set S := (Finset.Icc 1 L.length).filter fun k =>
    if h : 1 ≤ k ∧ k ≤ L.length then
      nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn y (L[k - 1]'(by omega))) ≤
        (k : ℝ) * M.α / (blockCount n d : ℝ)
    else False
  have hmem : bhCutoff M mode y ∈ S := by
    have hdef : bhCutoff M mode y = if hS : S.Nonempty then S.max' hS else 0 := rfl
    by_cases hS : S.Nonempty
    · rw [hdef, dif_pos hS]; exact Finset.max'_mem S hS
    · rw [hdef, dif_neg hS] at hpos; omega
  have hfilt := Finset.mem_filter.mp hmem
  have hbounds := Finset.mem_Icc.mp hfilt.1
  have hcond := hfilt.2
  rw [dif_pos hbounds] at hcond
  exact hcond

lemma bhDetect_card {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) :
    detR (bhDetect M mode y) = bhCutoff M mode y := by
  unfold detR bhDetect
  have hnd : ((greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).take (bhCutoff M mode y)).Nodup :=
    (greedyPeaksList_nodup d M.hd _).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take_of_le (bhCutoff_le_length M mode y)]

lemma detV_le_detR {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (D : Finset (Fin (n - d + 1))) :
    detV M D ≤ detR D :=
  Finset.card_le_card Finset.sdiff_subset

lemma bhDetect_eq_filter_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (y : Fin n → ℝ) (hpos : 1 ≤ bhCutoff M mode y) :
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hk_pos : (0 : ℝ) < (bhCutoff M mode y : ℝ) := by exact_mod_cast (by omega : 0 < bhCutoff M mode y)
    have hq0 : 0 < (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hk_pos M.hα0) hMn_pos
    have hq1 : (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hle : (bhCutoff M mode y : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast bhCutoff_le_blockCount M mode y
      nlinarith [M.hα1]
    bhDetect M mode y =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn y)).toFinset.filter
        (fun t => nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤ scoreMap M.U M.hdn y t) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hk_pos : (0 : ℝ) < (bhCutoff M mode y : ℝ) := by exact_mod_cast (by omega : 0 < bhCutoff M mode y)
  have hq0 : 0 < (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hk_pos M.hα0) hMn_pos
  have hq1 : (bhCutoff M mode y : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hle : (bhCutoff M mode y : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast bhCutoff_le_blockCount M mode y
    nlinarith [M.hα1]
  unfold bhDetect
  exact bh_take_eq_filter_ge d M.hd (scoreMap M.U M.hdn y) (nullPValue mode M.U M.hr M.hd M.σ)
    (fun {x y'} hx hlt => nullPValue_strictAntiOn mode M.U M.hU M.hr M.hd M.hσ hx (hx.trans hlt.le) hlt)
    (fun t => l2NormSq_nonneg _) (blockCount_pos M.hd M.hdn) M.hα0
    (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
    hpos (bhCutoff_le_length M mode y)
    (nullPValue_nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
    (bhCutoff_spec_pos M mode y hpos)
    (fun k hk1 hkl hpk => bhCutoff_ge_of_mem M mode y hk1 hkl hpk)

/-- Measurability of `{ε | bonferroniDetect M mode (observedSignal M ε) = D}`. -/
lemma measurableSet_bonferroniDetect_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (D : Finset (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n → ℝ | bonferroniDetect M mode (observedSignal M ε) = D} := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast blockCount_pos M.hd M.hdn))
  let uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have hu_eq : ∀ ε : Fin n → ℝ, bonferroniDetect M mode (observedSignal M ε) =
      (greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε))).toFinset.filter
        (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) := fun ε =>
    bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)
  have hsplit : {ε : Fin n → ℝ | bonferroniDetect M mode (observedSignal M ε) = D} =
      ⋃ L : List (Fin (n - d + 1)),
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        {ε | L.toFinset.filter (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) = D} := by
    ext ε; simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, hu_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L, hL, hD⟩ => by rwa [hL]⟩
  rw [hsplit]
  refine MeasurableSet.iUnion fun L => (measurableSet_greedyPeaksList_eq M L).inter ?_
  have heq : {ε : Fin n → ℝ | L.toFinset.filter (fun t => uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t) = D} =
      ⋂ t : Fin (n - d + 1),
        if t ∈ D then ({ε | t ∈ L.toFinset} ∩ {ε | uB ≤ scoreMap M.U M.hdn (observedSignal M ε) t})
        else ({ε | t ∉ L.toFinset} ∪ {ε | scoreMap M.U M.hdn (observedSignal M ε) t < uB}) := by
    ext ε
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
    refine forall_congr' fun t => ?_
    by_cases htD : t ∈ D
    · simp only [htD, ↓reduceIte, iff_true, Set.mem_inter_iff, Set.mem_setOf_eq]
    · simp only [htD, ↓reduceIte, iff_false, not_and, not_le, Set.mem_union, Set.mem_setOf_eq]
      exact imp_iff_not_or
  rw [heq]
  refine MeasurableSet.iInter fun t => ?_
  split_ifs
  · exact (MeasurableSet.const _).inter ((measurable_scoreMap_obs M t) (measurableSet_Ici_real uB))
  · exact (MeasurableSet.const _).union ((measurable_scoreMap_obs M t) (measurableSet_Iio_real uB))

/-- Measurability of `{ε | bhCutoff M mode (observedSignal M ε) = k}`. -/
lemma measurableSet_bhCutoff_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (k : ℕ) :
    MeasurableSet {ε : Fin n → ℝ | bhCutoff M mode (observedSignal M ε) = k} := by
  have hu : {ε : Fin n → ℝ | bhCutoff M mode (observedSignal M ε) = k} =
      ⋃ L : List (Fin (n - d + 1)),
        if k ≤ L.length then
          {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
            {ε | bhCutoff M mode (observedSignal M ε) = k}
        else ∅ := by
    ext ε
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hk
      refine ⟨greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)), ?_⟩
      rw [if_pos (hk ▸ bhCutoff_le_length M mode _)]
      exact ⟨rfl, hk⟩
    · rintro ⟨L, h⟩
      split_ifs at h with hle
      · exact h.2
      · exact h.elim
  rw [hu]
  refine MeasurableSet.iUnion fun L => ?_
  split_ifs with hle
  · let P_ok : ℕ → Set (Fin n → ℝ) := fun j =>
      if h : 1 ≤ j ∧ j ≤ L.length then
        {ε | nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn (observedSignal M ε) (L[j - 1]'(by omega))) ≤
          (j : ℝ) * M.α / (blockCount n d : ℝ)}
      else ∅
    have hPok_m : ∀ j, MeasurableSet (P_ok j) := fun j => by
      dsimp only [P_ok]
      split_ifs with hj
      · exact ((measurable_of_continuous_borel (nullPValue_continuous mode M.U M.hU M.hr M.hd M.hσ)).comp
          (measurable_scoreMap_obs M (L[j - 1]'(by omega)))) (measurableSet_Iic_real _)
      · exact MeasurableSet.empty
    have heq : ({ε : Fin n → ℝ | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        {ε | bhCutoff M mode (observedSignal M ε) = k}) =
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        ((if k = 0 then Set.univ else P_ok k) ∩
          ⋂ j ∈ Finset.Icc (k + 1) L.length, (P_ok j)ᶜ) := by
      ext ε
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Icc, Set.mem_compl_iff]
      refine and_congr_right fun hL => ?_
      set S := (Finset.Icc 1 L.length).filter fun k0 =>
        if h : 1 ≤ k0 ∧ k0 ≤ L.length then
          nullPValue mode M.U M.hr M.hd M.σ (scoreMap M.U M.hdn (observedSignal M ε) (L[k0 - 1]'(by omega))) ≤
            (k0 : ℝ) * M.α / (blockCount n d : ℝ)
        else False
      have hmem_S : ∀ j, 1 ≤ j → j ≤ L.length → (j ∈ S ↔ ε ∈ P_ok j) := by
        intro j hj1 hjl
        dsimp only [S, P_ok]
        rw [Finset.mem_filter, Finset.mem_Icc, dif_pos ⟨hj1, hjl⟩, dif_pos ⟨hj1, hjl⟩]
        simp [hj1, hjl]
      have hcut_eq : bhCutoff M mode (observedSignal M ε) = if hS : S.Nonempty then S.max' hS else 0 := by
        unfold bhCutoff; simp only [hL]; rfl
      rw [hcut_eq]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Set.mem_univ, true_and, zero_add]
        constructor
        · intro h j ⟨hj1, hjl⟩ hjP
          by_cases hS : S.Nonempty
          · rw [dif_pos hS] at h
            have hge1 : 1 ≤ S.max' hS := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem S hS)).1).1
            omega
          · exact hS ⟨j, (hmem_S j hj1 hjl).mpr hjP⟩
        · intro hall
          have hS : ¬S.Nonempty := by
            rintro ⟨j, hj⟩
            have hjb := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
            exact hall j ⟨hjb.1, hjb.2⟩ ((hmem_S j hjb.1 hjb.2).mp hj)
          rw [dif_neg hS]
      · simp only [if_neg hk0]
        have hk1 : 1 ≤ k := by omega
        constructor
        · intro h
          by_cases hS : S.Nonempty
          · rw [dif_pos hS] at h
            refine ⟨(hmem_S k hk1 hle).mp (h ▸ Finset.max'_mem S hS), fun j ⟨hj1, hjl⟩ hjP => ?_⟩
            have hle' := Finset.le_max' S j ((hmem_S j (by omega) hjl).mpr hjP)
            omega
          · rw [dif_neg hS] at h; omega
        · rintro ⟨hkP, hgt⟩
          have hkS : k ∈ S := (hmem_S k hk1 hle).mpr hkP
          rw [dif_pos ⟨k, hkS⟩]
          apply le_antisymm
          · by_contra hmore; push_neg at hmore
            have hm := Finset.max'_mem S ⟨k, hkS⟩
            have hmb := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            exact hgt (S.max' ⟨k, hkS⟩) ⟨hmore, hmb.2⟩ ((hmem_S _ hmb.1 hmb.2).mp hm)
          · exact Finset.le_max' S k hkS
    rw [heq]
    have hm_k : MeasurableSet (if k = 0 then Set.univ else P_ok k) := by
      split_ifs; exact MeasurableSet.univ; exact hPok_m k
    exact (measurableSet_greedyPeaksList_eq M L).inter (hm_k.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hPok_m j).compl))
  · exact MeasurableSet.empty

/-- Measurability of `{ε | bhDetect M mode (observedSignal M ε) = D}`. -/
lemma measurableSet_bhDetect_eq {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (D : Finset (Fin (n - d + 1))) :
    MeasurableSet {ε : Fin n → ℝ | bhDetect M mode (observedSignal M ε) = D} := by
  have hsplit : {ε : Fin n → ℝ | bhDetect M mode (observedSignal M ε) = D} =
      ⋃ L : List (Fin (n - d + 1)),
        {ε | greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)) = L} ∩
        ⋃ k ∈ Finset.range (L.length + 1),
          {ε | bhCutoff M mode (observedSignal M ε) = k} ∩ {ε | (L.take k).toFinset = D} := by
    ext ε
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
    constructor
    · intro h
      refine ⟨greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)), rfl,
        bhCutoff M mode (observedSignal M ε), Nat.lt_succ_of_le (bhCutoff_le_length M mode _), rfl, h⟩
    · rintro ⟨L, hL, k, _, hk, hD⟩
      unfold bhDetect; rwa [hL, hk]
  rw [hsplit]
  exact MeasurableSet.iUnion fun L => (measurableSet_greedyPeaksList_eq M L).inter
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (measurableSet_bhCutoff_eq M mode k).inter (MeasurableSet.const _))

/-- Any function of a finite-valued measurable detector is measurable! -/
lemma measurable_of_finset_detector {n m : ℕ} {D_fn : (Fin n → ℝ) → Finset (Fin m)}
    (hD : ∀ D : Finset (Fin m), MeasurableSet {ε | D_fn ε = D}) (g : Finset (Fin m) → ℝ) :
    Measurable (fun ε => g (D_fn ε)) := by
  intro E hE
  have hpre : (fun ε => g (D_fn ε)) ⁻¹' E = ⋃ D ∈ (Finset.univ.filter fun D : Finset (Fin m) => g D ∈ E),
      {ε | D_fn ε = D} := by
    ext ε
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨D_fn ε, h, rfl⟩, fun ⟨D, hDE, hEq⟩ => by rwa [hEq]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun _ => hD D

lemma measurableSet_of_finset_detector_pred {n m : ℕ} {D_fn : (Fin n → ℝ) → Finset (Fin m)}
    (hD : ∀ D : Finset (Fin m), MeasurableSet {ε | D_fn ε = D}) (P : Finset (Fin m) → Prop) :
    MeasurableSet {ε | P (D_fn ε)} := by
  have heq : {ε | P (D_fn ε)} = ⋃ D ∈ (Finset.univ.filter fun D : Finset (Fin m) => P D),
      {ε | D_fn ε = D} := by
    ext ε
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨D_fn ε, h, rfl⟩, fun ⟨D, hPD, hEq⟩ => by rwa [hEq]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun D => MeasurableSet.iUnion fun _ => hD D

lemma measurable_nullBlockMax {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (j : Fin (blockCount n d)) :
    Measurable (fun ε : Fin n → ℝ => nullBlockMax U hd hdn j ε) := by
  have hcont : Continuous (fun ε : Fin n → ℝ => nullBlockMax U hd hdn j ε) := by
    unfold nullBlockMax
    refine continuous_finset_sup' (blockSet n d j) (blockSet_nonempty hd hdn j) _ fun t _ => ?_
    unfold scoreMap l2NormSq projectedVec windowExtract
    refine continuous_finset_sum Finset.univ fun l _ => Continuous.pow ?_ 2
    change Continuous (fun ε : Fin n → ℝ => ∑ k : Fin d, U k l * ε ⟨t.1 + k.1, by omega⟩)
    exact continuous_finset_sum Finset.univ fun k _ =>
      continuous_const.mul (continuous_apply (⟨t.1 + k.1, by omega⟩ : Fin n))
  exact measurable_of_continuous_fin_real hcont

/-- Explicit finite-sample Bonferroni FWER slack `δ_n^{FWER}` (Theorem 1(1)). -/
noncomputable def deltaFWER {n d r K : ℕ} (M : LinearSubspaceModel n d r K) : ℝ :=
  if 1 ≤ K ∧ 0 < singleShiftIncoherence M.U then barDeltaLoc M else 0

/-- Explicit finite-sample Bonferroni support-recovery error bound `β_n^{Bon}` (Theorem 1(2)). -/
noncomputable def betaBon {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) : ℝ :=
  if 1 ≤ K then
    min 1 (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μ_min) / M.σ))
  else 0

/-- Theorem 1(1): Explicit finite-sample Bonferroni FWER control for both Mode A and Mode B. -/
theorem bonferroni_fwer_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    bonferroniFWER M mode ≤ M.α + deltaFWER M := by
  have hMn_pos_nat : 0 < blockCount n d := blockCount_pos M.hd M.hdn
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast hMn_pos_nat
  have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
  have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
    (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast hMn_pos_nat))
  set uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have huB_p : nullPValue mode M.U M.hr M.hd M.σ uB = M.α / (blockCount n d : ℝ) :=
    nullPValue_nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have hV_eq : ∀ ε : Fin n → ℝ, detV M (bonferroniDetect M mode (observedSignal M ε)) =
      falseDiscAtThresh M ε uB := by
    intro ε
    unfold detV falseDiscAtThresh
    rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
    congr 1; ext t
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  set E_fwer : Set (Fin n → ℝ) := {ε | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}
  set E_blk : Set (Fin n → ℝ) := ⋃ j ∈ (Finset.univ : Finset (Fin (blockCount n d))),
      {ε | uB ≤ nullBlockMax M.U M.hd M.hdn j ε}
  have hm_fwer : MeasurableSet E_fwer :=
    measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D => 1 ≤ detV M D)
  have hm_blk_j : ∀ j : Fin (blockCount n d), MeasurableSet {ε : Fin n → ℝ | uB ≤ nullBlockMax M.U M.hd M.hdn j ε} :=
    fun j => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uB)
  have hm_blk : MeasurableSet E_blk :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm_blk_j j
  have hblk_ub : noiseProb n M.σ E_blk ≤ ENNReal.ofReal M.α := by
    calc noiseProb n M.σ E_blk
        ≤ ∑ j : Fin (blockCount n d), noiseProb n M.σ {ε | uB ≤ nullBlockMax M.U M.hd M.hdn j ε} :=
          (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_blk_j j
      _ ≤ ∑ _j : Fin (blockCount n d), ENNReal.ofReal (nullPValue mode M.U M.hr M.hd M.σ uB) :=
          Finset.sum_le_sum fun j _ => noiseProb_nullBlockMax_ge_le mode M.U M.hU M.hr M.hd M.hdn M.hσ j uB
      _ = ENNReal.ofReal ((blockCount n d : ℝ) * (M.α / (blockCount n d : ℝ))) := by
          rw [huB_p, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal M.α := by congr 1; field_simp [ne_of_gt hMn_pos]
  by_cases hzero : K = 0 ∨ singleShiftIncoherence M.U = 0
  · -- Exact zero-slack case: `V(u_Bon) ≤ U_≥(u_Bon)` everywhere!
    have hdelta : deltaFWER M = 0 := by
      unfold deltaFWER
      rw [if_neg]; rintro ⟨hK, hγ⟩
      rcases hzero with rfl | hγ0
      · omega
      · linarith
    rw [hdelta, add_zero]
    have hsub : E_fwer ⊆ E_blk := by
      intro ε hε
      simp only [E_fwer, Set.mem_setOf_eq, hV_eq] at hε
      have hnull : ∀ t ∈ greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M ε)),
          t ∉ trueSet M → scoreMap M.U M.hdn (observedSignal M ε) t = scoreMap M.U M.hdn ε t := by
        intro t _ htnot
        simp only [scoreMap, observedSignal, projectedVec_add,
          projectedVec_cleanSignal_zero_of_no_leakage M hzero htnot, zero_add]
      have hle := falseDiscAtThresh_le_blockExceedCount M hnull uB
      have hpos : 0 < blockExceedCount M.U M.hd M.hdn ε uB := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hj
      exact Set.mem_biUnion (Finset.mem_univ j) hj.2
    have hprob := ((noiseProb n M.σ).mono hm_fwer hm_blk hsub).trans hblk_ub
    unfold bonferroniFWER
    calc (noiseProb n M.σ E_fwer).toReal
        ≤ (ENNReal.ofReal M.α).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      _ = M.α := ENNReal.toReal_ofReal M.hα0.le
  · -- General case `K ≥ 1 ∧ γ₁(U) > 0`: `{V(u_Bon) ≥ 1} ⊆ E_blk ∪ locFailureEvent M`
    have hcond : 1 ≤ K ∧ 0 < singleShiftIncoherence M.U := by
      push_neg at hzero
      exact ⟨by omega, lt_of_le_of_ne (singleShiftIncoherence_nonneg M.U) (Ne.symm hzero.2)⟩
    have hdelta : deltaFWER M = barDeltaLoc M := by unfold deltaFWER; rw [if_pos hcond]
    rw [hdelta]
    have hsub : E_fwer ⊆ E_blk ∪ locFailureEvent M := by
      intro ε hε
      by_cases hloc : ε ∈ locFailureEvent M
      · exact Or.inr hloc
      · left
        simp only [E_fwer, Set.mem_setOf_eq, hV_eq] at hε
        have hnull := (locEvent_implies_greedy M hloc).2.1
        have hle := falseDiscAtThresh_le_blockExceedCount M hnull uB
        have hpos : 0 < blockExceedCount M.U M.hd M.hdn ε uB := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hj
        exact Set.mem_biUnion (Finset.mem_univ j) hj.2
    have hunion : noiseProb n M.σ (E_blk ∪ locFailureEvent M) ≤
        noiseProb n M.σ E_blk + noiseProb n M.σ (locFailureEvent M) := by
      have hsp : E_blk ∪ locFailureEvent M = E_blk ∪ (locFailureEvent M \ E_blk) := by
        ext x; by_cases hx : x ∈ E_blk <;> simp [hx]
      rw [hsp, (noiseProb n M.σ).union_disjoint hm_blk ((locFailureEvent_measurable M).diff hm_blk) disjoint_sdiff_self_right]
      gcongr; exact (noiseProb n M.σ).mono ((locFailureEvent_measurable M).diff hm_blk) (locFailureEvent_measurable M) Set.diff_subset
    have hprob : noiseProb n M.σ E_fwer ≤ ENNReal.ofReal (M.α + barDeltaLoc M) := by
      calc noiseProb n M.σ E_fwer
          ≤ noiseProb n M.σ (E_blk ∪ locFailureEvent M) :=
            (noiseProb n M.σ).mono hm_fwer (hm_blk.union (locFailureEvent_measurable M)) hsub
        _ ≤ noiseProb n M.σ E_blk + noiseProb n M.σ (locFailureEvent M) := hunion
        _ ≤ ENNReal.ofReal M.α + ENNReal.ofReal (barDeltaLoc M) :=
            add_le_add hblk_ub (noiseProb_locFailureEvent_le M)
        _ = ENNReal.ofReal (M.α + barDeltaLoc M) :=
            (ENNReal.ofReal_add M.hα0.le (barDeltaLoc_nonneg M)).symm
    unfold bonferroniFWER
    calc (noiseProb n M.σ E_fwer).toReal
        ≤ (ENNReal.ofReal (M.α + barDeltaLoc M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      _ = M.α + barDeltaLoc M := ENNReal.toReal_ofReal (add_nonneg M.hα0.le (barDeltaLoc_nonneg M))

/-- Theorem 1(1b): Exact zero-slack FWER `≤ α` whenever `K = 0` or `γ₁(U) = 0`. -/
theorem bonferroni_fwer_exact_zero_slack {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hzero : K = 0 ∨ singleShiftIncoherence M.U = 0) :
    bonferroniFWER M mode ≤ M.α := by
  have h := bonferroni_fwer_le M mode
  have hd : deltaFWER M = 0 := by
    unfold deltaFWER; rw [if_neg]; rintro ⟨hK, hγ⟩
    rcases hzero with rfl | hγ0
    · omega
    · linarith
  linarith

/-- Center score threshold failure bound: for any `u ≥ 0` with `√u ≤ R_ub`,
`P(∃ j, S^Y(τ_j) < u) ≤ K * Φ((R_ub - μ_min) / σ)`. -/
lemma noiseProb_center_threshold_fail_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    {u R_ub : ℝ} (_hu : 0 ≤ u) (hRub : Real.sqrt u ≤ R_ub) :
    noiseProb n M.σ (⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}) ≤
      ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((R_ub - M.μ_min) / M.σ)) := by
  have hm_j : ∀ j : Fin K, MeasurableSet {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} :=
    fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real u)
  have hbi : (⋃ j : Fin K, {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}) =
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} := by
    ext ε; simp
  rw [hbi]
  calc noiseProb n M.σ (⋃ j ∈ (Finset.univ : Finset (Fin K)), _)
      ≤ ∑ j : Fin K, noiseProb n M.σ {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} :=
        (noiseProb n M.σ).biUnion_finset_le Finset.univ _ fun j _ => hm_j j
    _ ≤ ∑ _j : Fin K, ENNReal.ofReal (stdNormalCDF ((R_ub - M.μ_min) / M.σ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsub : {ε : Fin n → ℝ | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u} ⊆
            (fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μ_min - R_ub) := by
          intro ε hε
          simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi] at hε ⊢
          have hz : projectedVec M.U M.hdn (M.τ j) (observedSignal M ε) =
              M.a j + projectedVec M.U M.hdn (M.τ j) ε := by
            rw [observedSignal, projectedVec_add, projectedVec_cleanSignal_center]
          have hcs := dotProduct_le_l2Norm_mul (unitDir M j)
            (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε))
          rw [l2Norm_unitDir, one_mul] at hcs
          have hdot : dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε)) =
              l2Norm (M.a j) + dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε) := by
            rw [hz, dotProduct_add]
            congr 1
            rw [unitDir, smul_dotProduct, ← l2NormSq_eq_dotProduct, ← l2Norm_sq, smul_eq_mul]
            have hpos : 0 < l2Norm (M.a j) := lt_of_lt_of_le M.hμ_min (M.ha j)
            field_simp [ne_of_gt hpos]
          have hlt_norm : l2Norm (projectedVec M.U M.hdn (M.τ j) (observedSignal M ε)) < Real.sqrt u := by
            rw [l2Norm]; exact Real.sqrt_lt_sqrt (l2NormSq_nonneg _) hε
          have haj := M.ha j
          linarith
        have hm_rhs : MeasurableSet ((fun ε : Fin n → ℝ =>
            -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μ_min - R_ub)) :=
          (measurable_neg_real (measurable_finset_sum_real Finset.univ _ fun l _ =>
            measurable_const_mul_real (unitDir M j l)
              ((measurable_pi_apply l).comp (measurable_projectedVec M.U M.hdn (M.τ j)))))
            (measurableSet_Ioi_real _)
        calc noiseProb n M.σ {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < u}
            ≤ noiseProb n M.σ ((fun ε => -dotProduct (unitDir M j) (projectedVec M.U M.hdn (M.τ j) ε)) ⁻¹' Set.Ioi (M.μ_min - R_ub)) :=
              (noiseProb n M.σ).mono (hm_j j) hm_rhs hsub
          _ = normalProb M.σ (Set.Ioi (M.μ_min - R_ub)) :=
              noiseProb_neg_center_dot_law M j (measurableSet_Ioi_real _)
          _ = stdNormalProb (Set.Iic ((R_ub - M.μ_min) / M.σ)) := by
              rw [normalProb_Ioi M.hσ]; congr 2; ring
          _ = ENNReal.ofReal (stdNormalCDF ((R_ub - M.μ_min) / M.σ)) := by
              rw [stdNormalCDF, ENNReal.ofReal_toReal
                (ne_top_of_le_ne_top ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real _)))]
    _ = ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((R_ub - M.μ_min) / M.σ)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg K),
          ENNReal.ofReal_natCast]

/-- Theorem 1(2): Explicit finite-sample Bonferroni simultaneous exact support-recovery power. -/
theorem bonferroni_power_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) :
    1 - betaBon M mode ≤ bonferroniPower M mode := by
  by_cases hK : 1 ≤ K
  · have hMn_pos_nat : 0 < blockCount n d := blockCount_pos M.hd M.hdn
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast hMn_pos_nat
    have hq0 : 0 < M.α / (blockCount n d : ℝ) := div_pos M.hα0 hMn_pos
    have hq1 : M.α / (blockCount n d : ℝ) ≤ 1 :=
      (div_le_one hMn_pos).mpr (M.hα1.le.trans (by exact_mod_cast hMn_pos_nat))
    set uB : ℝ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    have huB_nn : 0 ≤ uB := nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)}
    set E_thr : Set (Fin n → ℝ) := ⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < uB}
    have hm_pow : MeasurableSet E_pow :=
      measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D => trueSet M ⊆ D)
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uB)
    have hsub : E_powᶜ ⊆ locFailureEvent M ∪ E_thr := by
      intro ε hε
      by_cases hloc : ε ∈ locFailureEvent M
      · exact Or.inl hloc
      · right
        by_contra hnot
        apply hε
        change trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)
        rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
        have hTsub := (locEvent_implies_greedy M hloc).1
        intro t ht
        refine Finset.mem_filter.mpr ⟨hTsub ht, ?_⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        by_contra hlt; push_neg at hlt
        exact hnot (Set.mem_iUnion.mpr ⟨j, hlt⟩)
    have hunion : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤
        noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := by
      have hsp : locFailureEvent M ∪ E_thr = locFailureEvent M ∪ (E_thr \ locFailureEvent M) := by
        ext x; by_cases hx : x ∈ locFailureEvent M <;> simp [hx]
      rw [hsp, (noiseProb n M.σ).union_disjoint (locFailureEvent_measurable M)
        (hm_thr.diff (locFailureEvent_measurable M)) disjoint_sdiff_self_right]
      gcongr; exact (noiseProb n M.σ).mono (hm_thr.diff (locFailureEvent_measurable M)) hm_thr Set.diff_subset
    have hfail_le : noiseProb n M.σ E_powᶜ ≤ ENNReal.ofReal (betaBon M mode) := by
      unfold betaBon; rw [if_pos hK]
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_pow.compl) ?_
      calc noiseProb n M.σ E_powᶜ
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) :=
            (noiseProb n M.σ).mono hm_pow.compl ((locFailureEvent_measurable M).union hm_thr) hsub
        _ ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := hunion
        _ ≤ ENNReal.ofReal (barDeltaLoc M) +
            ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μ_min) / M.σ)) :=
            add_le_add (noiseProb_locFailureEvent_le M)
              (noiseProb_center_threshold_fail_le M huB_nn (sqrt_nullThreshold_bon_le M mode))
        _ = ENNReal.ofReal (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBon M mode - M.μ_min) / M.σ)) :=
            (ENNReal.ofReal_add (barDeltaLoc_nonneg M)
              (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
    have hcompl : noiseProb n M.σ E_pow + noiseProb n M.σ E_powᶜ = 1 := by
      rw [← (noiseProb n M.σ).union_disjoint hm_pow hm_pow.compl disjoint_compl_right,
        Set.union_compl_self, (noiseProb n M.σ).univ]
    have hnt1 : noiseProb n M.σ E_pow ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow)
    have hnt2 : noiseProb n M.σ E_powᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow.compl)
    have hsum_r : (noiseProb n M.σ E_pow).toReal + (noiseProb n M.σ E_powᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add hnt1 hnt2, hcompl]; simp
    have hbeta_nn : 0 ≤ betaBon M mode := by
      unfold betaBon; rw [if_pos hK]
      exact le_min zero_le_one (add_nonneg (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _)))
    have hfail_r : (noiseProb n M.σ E_powᶜ).toReal ≤ betaBon M mode := by
      calc (noiseProb n M.σ E_powᶜ).toReal
          ≤ (ENNReal.ofReal (betaBon M mode)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail_le
        _ = betaBon M mode := ENNReal.toReal_ofReal hbeta_nn
    unfold bonferroniPower
    change 1 - betaBon M mode ≤ (noiseProb n M.σ E_pow).toReal
    linarith
  · have hK0 : K = 0 := by omega
    subst hK0
    unfold betaBon bonferroniPower
    rw [if_neg (by omega), sub_zero]
    have huniv : {ε : Fin n → ℝ | trueSet M ⊆ bonferroniDetect M mode (observedSignal M ε)} = Set.univ := by
      ext ε; simp [trueSet]
    rw [huniv, (noiseProb n M.σ).univ]; simp

/-! ## Section 9: Lemma 5(1), Lemma 6A, Theorem 2 (BH Power, FDR, mFDR), and Master Theorem -/

lemma logReal_pos {x : ℝ} (hx : 1 < x) : 0 < logReal x := by
  by_contra hle; push_neg at hle
  have h1 : expReal (logReal x) ≤ expReal 0 := expReal_mono hle
  rw [expReal_logReal (lt_trans zero_lt_one hx), expReal_zero] at h1
  linarith

lemma nnIntegral_congr_probMeas {α : Type*} [MeasurableSpace α] {μ ν : ProbMeas α}
    (h : ∀ E : Set α, MeasurableSet E → μ E = ν E) {f : α → ℝ≥0∞} (hf : IsNNMeas f) :
    nnIntegral μ f = nnIntegral ν f := by
  unfold nnIntegral probExpect dyadicL
  refine iSup_congr fun K => congrArg (((2 ^ K : ℕ) : ℝ≥0∞) * ·) (iSup_congr fun n =>
    congrArg (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  exact h _ ((isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2).2.1 _)

lemma nnIntegral_ofReal_ite_one {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {s : Set α} (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    nnIntegral μ (fun x => ENNReal.ofReal (if x ∈ s then (1 : ℝ) else 0)) = μ s := by
  have heq : (fun x => ENNReal.ofReal (if x ∈ s then (1 : ℝ) else 0)) =
      fun x => @ite ℝ≥0∞ (x ∈ s) (Classical.propDecidable _) 1 0 := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  exact nnIntegral_indicator_one μ hs

/-- Coordinate-mixing map combining coordinates in `S` from `p.1` and outside `S` from `p.2`. -/
def mixCoords {n : ℕ} (S : Finset (Fin n)) (p : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  fun k => if k ∈ S then p.1 k else p.2 k

lemma measurable_mixCoords {n : ℕ} (S : Finset (Fin n)) :
    Measurable (mixCoords S) := by
  refine measurable_pi_iff.mpr fun k => ?_
  dsimp only [mixCoords]
  split_ifs
  · exact (measurable_pi_apply k).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

/-- Mixing independent copies of `noiseProb n σ` across complementary coordinate sets `S` and `Sᶜ`
preserves `noiseProb n σ`. -/
lemma noiseProb_mix_law (n : ℕ) (σ : ℝ) (S : Finset (Fin n)) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) :
    (prodProb (noiseProb n σ) (noiseProb n σ)).map (mixCoords S) (measurable_mixCoords S) E =
      noiseProb n σ E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨A, rfl⟩
  change prodProb (noiseProb n σ) (noiseProb n σ) (mixCoords S ⁻¹' (Set.univ.pi fun k => (A k).1)) =
    noiseProb n σ (Set.univ.pi fun k => (A k).1)
  have hpre : mixCoords S ⁻¹' (Set.univ.pi fun k => (A k).1) =
      (Set.univ.pi fun k : Fin n => if k ∈ S then (A k).1 else Set.univ) ×ˢ
      (Set.univ.pi fun k : Fin n => if k ∈ S then Set.univ else (A k).1) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mixCoords]
    constructor
    · intro h
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have hk := h k; split_ifs at hk ⊢; exact hk; trivial
      · have hk := h k; split_ifs at hk ⊢; trivial; exact hk
    · rintro ⟨hx, hy⟩ k
      split_ifs with hk
      · have := hx k; rwa [if_pos hk] at this
      · have := hy k; rwa [if_neg hk] at this
  have hm1 : MeasurableSet (Set.univ.pi fun k : Fin n => if k ∈ S then (A k).1 else Set.univ) :=
    MeasurableSet.univ_pi fun k => by split_ifs; exact (A k).2; exact MeasurableSet.univ
  have hm2 : MeasurableSet (Set.univ.pi fun k : Fin n => if k ∈ S then Set.univ else (A k).1) :=
    MeasurableSet.univ_pi fun k => by split_ifs; exact MeasurableSet.univ; exact (A k).2
  rw [hpre, prodProb_prod (noiseProb n σ) (noiseProb n σ) hm1 hm2,
    noiseProb, finPiProb_univ_pi _ _ (fun k => by split_ifs; exact (A k).2; exact MeasurableSet.univ),
    finPiProb_univ_pi _ _ (fun k => by split_ifs; exact MeasurableSet.univ; exact (A k).2),
    finPiProb_univ_pi _ _ (fun k => (A k).2), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [(normalProb σ).univ, mul_one]
  · rw [(normalProb σ).univ, one_mul]

/-- Two-factor independence under `noiseProb n σ` for functions depending on complementary coordinates. -/
lemma nnIntegral_noiseProb_mul_disjoint {n : ℕ} (σ : ℝ) (S : Finset (Fin n))
    {f g : (Fin n → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_dep : ∀ x y, (∀ k ∈ S, x k = y k) → f x = f y)
    (hg_dep : ∀ x y, (∀ k, k ∉ S → x k = y k) → g x = g y) :
    nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f ε * g ε)) =
      nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f ε)) *
      nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (g ε)) := by
  have hm_fg : IsNNMeas (fun ε => ENNReal.ofReal (f ε * g ε)) :=
    IsNNMeas.of_ofReal (measurable_mul_real hf hg)
  rw [← nnIntegral_congr_probMeas (fun E hE => noiseProb_mix_law n σ S hE) hm_fg, nnIntegral_map]
  have hrew : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ENNReal.ofReal (f (mixCoords S p) * g (mixCoords S p))) =
      fun p => ENNReal.ofReal (f p.1 * g p.2) := by
    ext ⟨x, y⟩
    have hf1 : f (mixCoords S (x, y)) = f x := hf_dep _ _ fun k hk => by simp [mixCoords, hk]
    have hg1 : g (mixCoords S (x, y)) = g y := hg_dep _ _ fun k hk => by simp [mixCoords, hk]
    rw [hf1, hg1]
  rw [hrew]
  exact nnIntegral_prod_mul_ofReal_unbounded (noiseProb n σ) (noiseProb n σ) hf hg hf_nn hg_nn

/-- Finite-family independence under `noiseProb n σ` for functions depending on pairwise disjoint coordinate blocks. -/
lemma nnIntegral_noiseProb_finset_prod_disjoint {n : ℕ} {ι : Type*} (σ : ℝ) (I : Finset ι)
    (W : ι → Finset (Fin n)) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (W a) (W b))
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ I, Measurable (f i))
    (hf_nn : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hf_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → f i x = f i y) :
    nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (∏ i ∈ I, f i ε)) =
      ∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [nnIntegral_const_ofReal _ zero_le_one, ENNReal.ofReal_one]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable (fun ε => ∏ i ∈ s, f i ε) :=
      measurable_finset_prod_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa_nn : ∀ x, 0 ≤ f a x := hf_nn a (Finset.mem_insert_self a s)
    have hfs_nn : ∀ x, 0 ≤ ∏ i ∈ s, f i x := fun x =>
      Finset.prod_nonneg fun i hi => hf_nn i (Finset.mem_insert_of_mem hi) x
    have hfa_dep : ∀ x y, (∀ k ∈ W a, x k = y k) → f a x = f a y :=
      hf_dep a (Finset.mem_insert_self a s)
    have hfs_dep : ∀ x y, (∀ k, k ∉ W a → x k = y k) → (∏ i ∈ s, f i x) = ∏ i ∈ s, f i y := by
      intro x y hxy
      refine Finset.prod_congr rfl fun i hi => hf_dep i (Finset.mem_insert_of_mem hi) x y fun k hk => ?_
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      have hd := hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne
      exact hxy k (Finset.disjoint_right.mp hd hk)
    rw [nnIntegral_noiseProb_mul_disjoint σ (W a) hfa hfs hfa_nn hfs_nn hfa_dep hfs_dep,
      ih (fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf_nn i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf_dep i (Finset.mem_insert_of_mem hi))]

/-! ### Lemma 5(1): 1-Dependence Odd/Even Block Parity Split -/

/-- Coordinate support `W_j = {i ∈ Fin n | j*d ≤ i < (j+2)*d - 1}` of block `j`. -/
def blockCoordSupport (n d : ℕ) (j : Fin (blockCount n d)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => j.1 * d ≤ i.1 ∧ i.1 < (j.1 + 2) * d - 1

lemma nullBlockMax_depends_on_support {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hd : 1 ≤ d) (hdn : d ≤ n) (j : Fin (blockCount n d)) {ε₁ ε₂ : Fin n → ℝ}
    (h : ∀ i ∈ blockCoordSupport n d j, ε₁ i = ε₂ i) :
    nullBlockMax U hd hdn j ε₁ = nullBlockMax U hd hdn j ε₂ := by
  have hpt : ∀ t ∈ blockSet n d j, scoreMap U hdn ε₁ t = scoreMap U hdn ε₂ t := by
    intro t ht
    rw [mem_blockSet_iff] at ht
    have ht_lo : j.1 * d ≤ t.1 := by rw [← ht]; exact Nat.div_mul_le_self t.1 d
    have ht_hi : t.1 < (j.1 + 1) * d := by
      have := Nat.lt_mul_div_succ t.1 (by omega : 0 < d)
      rw [ht] at this; linarith
    unfold scoreMap projectedVec windowExtract
    refine congrArg l2NormSq (congrArg U.transpose.mulVec ?_)
    funext k
    apply h ⟨t.1 + k.1, by omega⟩
    simp only [blockCoordSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk := k.2
    have hmul : (j.1 + 2) * d = (j.1 + 1) * d + d := by ring
    omega
  unfold nullBlockMax
  exact le_antisymm
    (Finset.sup'_le _ _ fun t ht => by rw [hpt t ht]; exact Finset.le_sup' (fun t => scoreMap U hdn ε₂ t) ht)
    (Finset.sup'_le _ _ fun t ht => by rw [← hpt t ht]; exact Finset.le_sup' (fun t => scoreMap U hdn ε₁ t) ht)

/-- Even-indexed (0-based: `0, 2, 4, ...`, i.e., 1-based odd) block indices `O`. -/
def oddBlocks (n d : ℕ) : Finset (Fin (blockCount n d)) :=
  Finset.univ.filter fun j : Fin (blockCount n d) => j.1 % 2 = 0

/-- Odd-indexed (0-based: `1, 3, 5, ...`, i.e., 1-based even) block indices `E`. -/
def evenBlocks (n d : ℕ) : Finset (Fin (blockCount n d)) :=
  Finset.univ.filter fun j : Fin (blockCount n d) => j.1 % 2 = 1

lemma oddBlocks_card (n d : ℕ) : (oddBlocks n d).card = (blockCount n d + 1) / 2 := by
  symm
  rw [← Fintype.card_fin ((blockCount n d + 1) / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin ((blockCount n d + 1) / 2)) _ => (⟨2 * k.1, by omega⟩ : Fin (blockCount n d))) ?_ ?_ ?_
  · intro k _; simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro j hj
    simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

lemma evenBlocks_card (n d : ℕ) : (evenBlocks n d).card = blockCount n d / 2 := by
  symm
  rw [← Fintype.card_fin (blockCount n d / 2), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin (blockCount n d / 2)) _ => (⟨2 * k.1 + 1, by omega⟩ : Fin (blockCount n d))) ?_ ?_ ?_
  · intro k _; simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro k₁ _ k₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
  · intro j hj
    simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

lemma blockCoordSupport_disjoint_of_parity {n d : ℕ} {j₁ j₂ : Fin (blockCount n d)}
    (hpar : j₁.1 % 2 = j₂.1 % 2) (hne : j₁ ≠ j₂) :
    Disjoint (blockCoordSupport n d j₁) (blockCoordSupport n d j₂) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [blockCoordSupport, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hstep : j₁.1 + 2 ≤ j₂.1 := by omega
    have hmul : (j₁.1 + 2) * d ≤ j₂.1 * d := Nat.mul_le_mul_right d hstep
    omega
  · have hstep : j₂.1 + 2 ≤ j₁.1 := by omega
    have hmul : (j₂.1 + 2) * d ≤ j₁.1 * d := Nat.mul_le_mul_right d hstep
    omega

lemma blockExceedCount_eq_odd_add_even {n d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    (hd : 1 ≤ d) (hdn : d ≤ n) (ε : Fin n → ℝ) (u : ℝ) :
    blockExceedCount U hd hdn ε u =
      ((oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)).card +
      ((evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)).card := by
  unfold blockExceedCount
  have hu : Finset.univ.filter (fun j : Fin (blockCount n d) => u ≤ nullBlockMax U hd hdn j ε) =
      (oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε) ∪
      (evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, oddBlocks, evenBlocks]
    rcases Nat.mod_two_eq_zero_or_one j.1 with h | h <;> simp [h]
  have hd_oe : Disjoint ((oddBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε))
      ((evenBlocks n d).filter (fun j => u ≤ nullBlockMax U hd hdn j ε)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, oddBlocks, evenBlocks, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hu, Finset.card_union_of_disjoint hd_oe]

/-! ### Lemma 6A: Non-Identical Bernoulli MGF Chernoff & Geometric Peeling -/

/-- Kullback–Leibler divergence function `h(x) = x ln x - x + 1`. -/
noncomputable def klH (x : ℝ) : ℝ :=
  x * logReal x - x + 1

/-- Lemma 6A(1): Non-identical Bernoulli MGF Chernoff bound for disjoint-block indicators. -/
lemma chernoff_bernoulli_disjoint {n : ℕ} {ι : Type*} (σ : ℝ) (I : Finset ι)
    (W : ι → Finset (Fin n)) (hdisj : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (W a) (W b))
    (A : ι → Set (Fin n → ℝ)) (hAm : ∀ i ∈ I, MeasurableSet (A i))
    (hA_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → (x ∈ A i ↔ y ∈ A i))
    {q lam : ℝ} (hq0 : 0 ≤ q) (hlam0 : 0 < lam)
    (hprob : ∀ i ∈ I, noiseProb n σ (A i) ≤ ENNReal.ofReal q) :
    noiseProb n σ {ε : Fin n → ℝ | (1 + lam) * (I.card : ℝ) * q ≤ ((I.filter (fun i => ε ∈ A i)).card : ℝ)} ≤
      ENNReal.ofReal (expReal (-((I.card : ℝ) * q * klH (1 + lam)))) := by
  set θ : ℝ := logReal (1 + lam)
  have h1lam : 0 < 1 + lam := by linarith
  have hθ_pos : 0 < θ := logReal_pos (by linarith)
  have hexpθ : expReal θ = 1 + lam := expReal_logReal h1lam
  let f : ι → (Fin n → ℝ) → ℝ := fun i ε => if ε ∈ A i then expReal θ else 1
  have hf_meas : ∀ i ∈ I, Measurable (f i) := by
    intro i hi
    have hrew : f i = fun ε => 1 + (expReal θ - 1) * (if ε ∈ A i then (1 : ℝ) else 0) := by
      ext ε; dsimp only [f]; split_ifs <;> ring
    rw [hrew]
    exact measurable_add_real measurable_const
      (measurable_const_mul_real _ (measurable_ite_real (hAm i hi) measurable_const))
  have hf_nn : ∀ i ∈ I, ∀ ε, 0 ≤ f i ε := fun i _ ε => by
    dsimp only [f]; split_ifs; exact (expReal_pos _).le; exact zero_le_one
  have hf_dep : ∀ i ∈ I, ∀ x y, (∀ k ∈ W i, x k = y k) → f i x = f i y := by
    intro i hi x y hxy
    dsimp only [f]
    by_cases hx : x ∈ A i
    · rw [if_pos hx, if_pos ((hA_dep i hi x y hxy).mp hx)]
    · rw [if_neg hx, if_neg (fun hy => hx ((hA_dep i hi x y hxy).mpr hy))]
  -- Product equals `expReal (θ * card)`
  have hprod_eq : ∀ ε : Fin n → ℝ, (∏ i ∈ I, f i ε) =
      expReal (θ * ((I.filter (fun i => ε ∈ A i)).card : ℝ)) := by
    intro ε
    have hfi : ∀ i ∈ I, f i ε = expReal (if ε ∈ A i then θ else 0) := fun i _ => by
      dsimp only [f]; split_ifs; rfl; exact expReal_zero.symm
    rw [Finset.prod_congr rfl hfi]
    have hpe : ∀ (J : Finset ι) (g : ι → ℝ), (∏ i ∈ J, expReal (g i)) = expReal (∑ i ∈ J, g i) := by
      intro J g
      classical
      induction J using Finset.induction_on with
      | empty => simp [expReal_zero]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, expReal_add]
    rw [hpe]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound each MGF factor `E[f i] ≤ expReal (lam * q)`
  have hmgf_i : ∀ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε)) ≤
      ENNReal.ofReal (expReal (lam * q)) := by
    intro i hi
    have hrew : (fun ε => ENNReal.ofReal (f i ε)) =
        fun ε => ENNReal.ofReal ((1 : ℝ) + lam * (if ε ∈ A i then (1 : ℝ) else 0)) := by
      ext ε; dsimp only [f]; congr 1; split_ifs <;> linarith [hexpθ]
    have h1m : Measurable (fun ε => if ε ∈ A i then (1 : ℝ) else 0) :=
      measurable_ite_real (hAm i hi) measurable_const
    have hlam_m : Measurable (fun ε => lam * (if ε ∈ A i then (1 : ℝ) else 0)) :=
      measurable_const_mul_real lam h1m
    have hind : nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (if ε ∈ A i then (1 : ℝ) else 0)) =
        noiseProb n σ (A i) := nnIntegral_ofReal_ite_one (noiseProb n σ) (hAm i hi)
    rw [hrew, nnIntegral_add_ofReal (noiseProb n σ) measurable_const hlam_m (M := max 1 lam)
      (le_max_of_le_left zero_le_one) (fun _ => zero_le_one)
      (fun ε => by split_ifs <;> linarith) (fun _ => le_max_left _ _)
      (fun ε => by split_ifs <;> linarith [le_max_left (1 : ℝ) lam, le_max_right (1 : ℝ) lam]),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_const_mul_ofReal (noiseProb n σ) hlam0.le h1m zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      hind]
    calc ENNReal.ofReal 1 + ENNReal.ofReal lam * noiseProb n σ (A i)
        ≤ ENNReal.ofReal 1 + ENNReal.ofReal lam * ENNReal.ofReal q :=
          add_le_add_right (mul_le_mul_right (hprob i hi) _) _
      _ = ENNReal.ofReal (1 + lam * q) := by
          rw [← ENNReal.ofReal_mul hlam0.le, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hlam0.le hq0)]
      _ ≤ ENNReal.ofReal (expReal (lam * q)) := ENNReal.ofReal_le_ofReal (one_add_le_expReal _)
  -- Markov on `∏ i ∈ I, f i`
  have hprod_meas : Measurable (fun ε => ∏ i ∈ I, f i ε) :=
    measurable_finset_prod_real I f hf_meas
  have hset_eq : {ε : Fin n → ℝ | (1 + lam) * (I.card : ℝ) * q ≤ ((I.filter (fun i => ε ∈ A i)).card : ℝ)} =
      {ε : Fin n → ℝ | expReal (θ * ((1 + lam) * (I.card : ℝ) * q)) ≤ ∏ i ∈ I, f i ε} := by
    ext ε
    simp only [Set.mem_setOf_eq, hprod_eq]
    constructor
    · intro h; exact expReal_mono (mul_le_mul_of_nonneg_left h hθ_pos.le)
    · intro h
      have h1 : θ * ((1 + lam) * (I.card : ℝ) * q) ≤ θ * ((I.filter (fun i => ε ∈ A i)).card : ℝ) := by
        by_contra hlt; push_neg at hlt
        exact not_lt_of_ge h (expReal_strictMono hlt)
      exact le_of_mul_le_mul_left h1 hθ_pos
  rw [hset_eq]
  have hmarkov := mul_prob_le_nnIntegral_ofReal (noiseProb n σ) hprod_meas
    (fun ε => Finset.prod_nonneg fun i hi => hf_nn i hi ε)
    (c := expReal (θ * ((1 + lam) * (I.card : ℝ) * q))) (expReal_pos _).le
  rw [nnIntegral_noiseProb_finset_prod_disjoint σ I W hdisj f hf_meas hf_nn hf_dep] at hmarkov
  have hprod_ub : (∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε))) ≤
      ENNReal.ofReal (expReal ((I.card : ℝ) * lam * q)) := by
    calc ∏ i ∈ I, nnIntegral (noiseProb n σ) (fun ε => ENNReal.ofReal (f i ε))
        ≤ ∏ _i ∈ I, ENNReal.ofReal (expReal (lam * q)) := Finset.prod_le_prod' fun i hi => hmgf_i i hi
      _ = ENNReal.ofReal ((expReal (lam * q)) ^ I.card) := by
          rw [Finset.prod_const, ENNReal.ofReal_pow (expReal_pos _).le]
      _ = ENNReal.ofReal (expReal ((I.card : ℝ) * lam * q)) := by
          congr 1
          have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
            intro m a; induction m with
            | zero => simp [expReal_zero]
            | succ m ihm => rw [pow_succ, ihm, ← expReal_add]; congr 1; push_cast; ring
          rw [hnp]; congr 1; ring
  have hle_mgf := hmarkov.trans hprod_ub
  have hmul := mul_le_mul_right hle_mgf (ENNReal.ofReal (expReal (-(θ * ((1 + lam) * (I.card : ℝ) * q)))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (expReal_pos _).le, ← expReal_add, neg_add_cancel,
    expReal_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (expReal_pos _).le, ← expReal_add] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal (expReal_mono ?_))
  have hident : -(θ * ((1 + lam) * (I.card : ℝ) * q)) + (I.card : ℝ) * lam * q =
      -((I.card : ℝ) * q * klH (1 + lam)) := by
    unfold klH; dsimp only [θ]; ring
  linarith

/-- Explicit geometric peeling parameter `L = ⌈ln(M_n / K) / ln(√(1 + ε))⌉` (Lemma 6A(2)). -/
noncomputable def peelSteps {n d r K : ℕ} (_M : LinearSubspaceModel n d r K) (ε : ℝ) : ℕ :=
  Nat.ceil (logReal ((blockCount n d : ℝ) / (K : ℝ)) / logReal (Real.sqrt (1 + ε)))

/-- Explicit geometric peeling endpoint `b_ℓ = min(α, (K α / M_n) (√(1 + ε))^{ℓ + 1})`. -/
noncomputable def peelRight {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) (ℓ : ℕ) : ℝ :=
  min M.α (((K : ℝ) * M.α / (blockCount n d : ℝ)) * (Real.sqrt (1 + ε)) ^ (ℓ + 1))

/-- Explicit geometric peeling uniform-control failure bound `p_peel(ε)` (Lemma 6A(2)). -/
noncomputable def pPeel {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) : ℝ :=
  min 1 (∑ ℓ ∈ Finset.range (peelSteps M ε),
    (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) +
     expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)))))

lemma pPeel_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) : 0 ≤ pPeel M ε :=
  le_min zero_le_one (Finset.sum_nonneg fun _ _ => add_nonneg (expReal_pos _).le (expReal_pos _).le)

lemma peelRight_pos {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) : 0 < peelRight M ε ℓ := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hsr_pos : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr (by linarith)
  exact lt_min M.hα0 (mul_pos (div_pos (mul_pos hK_pos M.hα0) hMn_pos) (pow_pos hsr_pos _))

lemma peelRight_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (ε : ℝ) (ℓ : ℕ) :
    peelRight M ε ℓ ≤ 1 :=
  (min_le_left _ _).trans M.hα1.le

/-- Peeling failure event `E_peelᶜ` on the geometric grid `ℓ = 0, ..., L - 1`. -/
def bhPeelFailEvent {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (mode : CalibrationMode)
    (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) : Set (Fin n → ℝ) :=
  ⋃ ℓ ∈ Finset.range (peelSteps M ε),
    let uℓ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
    {w | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
      (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)} ∪
    {w | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
      (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}

lemma measurableSet_filter_card_ge {n : ℕ} {ι : Type*} (I : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hAm : ∀ i ∈ I, MeasurableSet (A i)) (c : ℝ) :
    MeasurableSet {w : Fin n → ℝ | c ≤ ((I.filter (fun i => w ∈ A i)).card : ℝ)} := by
  have heq : {w : Fin n → ℝ | c ≤ ((I.filter (fun i => w ∈ A i)).card : ℝ)} =
      ⋃ J ∈ (I.powerset.filter fun J : Finset ι => c ≤ (J.card : ℝ)),
        (⋂ i ∈ J, A i) ∩ (⋂ i ∈ I \ J, (A i)ᶜ) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff, Set.mem_compl_iff]
    constructor
    · intro hc
      refine ⟨I.filter (fun i => w ∈ A i), ⟨Finset.filter_subset _ _, hc⟩,
        fun i hi => (Finset.mem_filter.mp hi).2, fun i ⟨hiI, hinot⟩ => fun hmem =>
          hinot (Finset.mem_filter.mpr ⟨hiI, hmem⟩)⟩
    · rintro ⟨J, ⟨hJI, hc⟩, hin, hout⟩
      have hJeq : I.filter (fun i => w ∈ A i) = J := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hiI, hwi⟩ => by by_contra hnot; exact hout i ⟨hiI, hnot⟩ hwi,
               fun hiJ => ⟨hJI hiJ, hin i hiJ⟩⟩
      rwa [hJeq]
  rw [heq]
  have hfinU : ∀ (S : Finset (Finset ι)) (f : Finset ι → Set (Fin n → ℝ)),
      (∀ a ∈ S, MeasurableSet (f a)) → MeasurableSet (⋃ a ∈ S, f a) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have hrew : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
        ext w; simp
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).union (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hfinI : ∀ (S : Finset ι) (f : ι → Set (Fin n → ℝ)),
      (∀ a ∈ S, MeasurableSet (f a)) → MeasurableSet (⋂ a ∈ S, f a) := by
    intro S f hf
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have hrew : (⋂ x ∈ insert a s, f x) = f a ∩ ⋂ x ∈ s, f x := by
        ext w; simp
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).inter (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  refine hfinU _ _ fun J hJ => ?_
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  exact (hfinI J A fun i hi => hAm i (hJI hi)).inter
    (hfinI (I \ J) (fun i => (A i)ᶜ) fun i hi => (hAm i (Finset.mem_sdiff.mp hi).1).compl)

lemma bhPeelFailEvent_measurable {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (bhPeelFailEvent M mode hK hε) := by
  unfold bhPeelFailEvent
  refine MeasurableSet.iUnion fun ℓ => MeasurableSet.iUnion fun _ => ?_
  dsimp only
  refine (measurableSet_filter_card_ge (oddBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _).union
    (measurableSet_filter_card_ge (evenBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _)

/-- Lemma 6A(2a): Probability bound `P(E_peelᶜ) ≤ p_peel(ε)`. -/
lemma noiseProb_bhPeelFailEvent_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    noiseProb n M.σ (bhPeelFailEvent M mode hK hε) ≤ ENNReal.ofReal (pPeel M ε) := by
  have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  unfold pPeel
  rw [hofmin]
  refine le_min ((noiseProb n M.σ).le_one (bhPeelFailEvent_measurable M mode hK hε)) ?_
  set lam : ℝ := Real.sqrt (1 + ε) - 1
  have hlam0 : 0 < lam := by
    have h1 : (1 : ℝ) < Real.sqrt (1 + ε) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + ε) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp only [lam]; linarith
  have h1lam : 1 + lam = Real.sqrt (1 + ε) := by dsimp only [lam]; ring
  have hterm_m : ∀ ℓ : ℕ, MeasurableSet (
      let uℓ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
      {w : Fin n → ℝ | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)} ∪
      {w : Fin n → ℝ | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}) := fun ℓ =>
    (measurableSet_filter_card_ge (oddBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _).union
    (measurableSet_filter_card_ge (evenBlocks n d) _ (fun j _ =>
      (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _)
  calc noiseProb n M.σ (bhPeelFailEvent M mode hK hε)
      ≤ ∑ ℓ ∈ Finset.range (peelSteps M ε), noiseProb n M.σ _ :=
        (noiseProb n M.σ).biUnion_finset_le (Finset.range (peelSteps M ε)) _ fun ℓ _ => hterm_m ℓ
    _ ≤ ∑ ℓ ∈ Finset.range (peelSteps M ε),
          ENNReal.ofReal (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) +
            expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)))) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        set uℓ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
        set E_o : Set (Fin n → ℝ) := {w | Real.sqrt (1 + ε) * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
          (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}
        set E_e : Set (Fin n → ℝ) := {w | Real.sqrt (1 + ε) * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
          (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)}
        have hmo : MeasurableSet E_o := measurableSet_filter_card_ge (oddBlocks n d) _
          (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _
        have hme : MeasurableSet E_e := measurableSet_filter_card_ge (evenBlocks n d) _
          (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real _)) _
        have hu2 : noiseProb n M.σ (E_o ∪ E_e) ≤ noiseProb n M.σ E_o + noiseProb n M.σ E_e := by
          have hsp : E_o ∪ E_e = E_o ∪ (E_e \ E_o) := by ext x; by_cases hx : x ∈ E_o <;> simp [hx]
          rw [hsp, (noiseProb n M.σ).union_disjoint hmo (hme.diff hmo) disjoint_sdiff_self_right]
          gcongr; exact (noiseProb n M.σ).mono (hme.diff hmo) hme Set.diff_subset
        have hdom_j : ∀ j : Fin (blockCount n d),
            noiseProb n M.σ {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w} ≤ ENNReal.ofReal (peelRight M ε ℓ) := fun j => by
          have h := noiseProb_nullBlockMax_ge_le mode M.U M.hU M.hr M.hd M.hdn M.hσ j uℓ
          rwa [nullPValue_nullThreshold] at h
        have hodd_ub : noiseProb n M.σ E_o ≤
            ENNReal.ofReal (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)))) := by
          have hch := chernoff_bernoulli_disjoint M.σ (oddBlocks n d) (blockCoordSupport n d)
            (fun a ha b hb hne => blockCoordSupport_disjoint_of_parity
              (by simp only [oddBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega) hne)
            (fun j => {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w})
            (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uℓ))
            (fun j _ x y hxy => by simp only [Set.mem_setOf_eq, nullBlockMax_depends_on_support M.U M.hd M.hdn j hxy])
            (peelRight_pos M hK hε ℓ).le hlam0 (fun j _ => hdom_j j)
          rw [h1lam, oddBlocks_card] at hch
          have heq_exp : -((((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) =
              -(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)) := by ring
          simpa only [E_o, oddBlocks_card, heq_exp] using hch
        have heven_ub : noiseProb n M.σ E_e ≤
            ENNReal.ofReal (expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)))) := by
          have hch := chernoff_bernoulli_disjoint M.σ (evenBlocks n d) (blockCoordSupport n d)
            (fun a ha b hb hne => blockCoordSupport_disjoint_of_parity
              (by simp only [evenBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega) hne)
            (fun j => {w | uℓ ≤ nullBlockMax M.U M.hd M.hdn j w})
            (fun j _ => (measurable_nullBlockMax M.U M.hd M.hdn j) (measurableSet_Ici_real uℓ))
            (fun j _ x y hxy => by simp only [Set.mem_setOf_eq, nullBlockMax_depends_on_support M.U M.hd M.hdn j hxy])
            (peelRight_pos M hK hε ℓ).le hlam0 (fun j _ => hdom_j j)
          rw [h1lam, evenBlocks_card] at hch
          have heq_exp : -(((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) =
              -((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε)) := by ring
          simpa only [E_e, evenBlocks_card, heq_exp] using hch
        rw [ENNReal.ofReal_add (expReal_pos _).le (expReal_pos _).le]
        exact hu2.trans (add_le_add hodd_ub heven_ub)
    _ = ENNReal.ofReal (∑ ℓ ∈ Finset.range (peelSteps M ε),
          (expReal (-(((blockCount n d + 1) / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))) +
           expReal (-((blockCount n d / 2 : ℕ) : ℝ) * peelRight M ε ℓ * klH (Real.sqrt (1 + ε))))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => add_nonneg (expReal_pos _).le (expReal_pos _).le).symm

/-- Lemma 6A(2b): Deterministic uniform exceedance bound on `(bhPeelFailEvent)ᶜ` for every `t ∈ [K α / M_n, α]`. -/
lemma peel_uniform_bound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (hKlt : K < blockCount n d)
    {ε : ℝ} (hε : 0 < ε) {w : Fin n → ℝ} (hw : w ∉ bhPeelFailEvent M mode hK hε)
    {t : ℝ} (ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ t) (ht_hi : t ≤ M.α)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((blockExceedCount M.U M.hd M.hdn w
      (nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1) : ℕ) : ℝ) <
      (1 + ε) * (blockCount n d : ℝ) * t := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set t₀ : ℝ := (K : ℝ) * M.α / (blockCount n d : ℝ)
  have ht0_pos : 0 < t₀ := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  set ρ : ℝ := Real.sqrt (1 + ε)
  have hρ_gt1 : 1 < ρ :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + ε) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hρ_sq : ρ ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hlogρ_pos : 0 < logReal ρ := logReal_pos hρ_gt1
  have hMnK_gt1 : (1 : ℝ) < (blockCount n d : ℝ) / (K : ℝ) :=
    (one_lt_div hK_pos).mpr (by exact_mod_cast hKlt)
  have hlogMnK_pos : 0 < logReal ((blockCount n d : ℝ) / (K : ℝ)) := logReal_pos hMnK_gt1
  set L : ℕ := peelSteps M ε
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (div_pos hlogMnK_pos hlogρ_pos)
  -- Verify `M.α ≤ t₀ * ρ ^ L`
  have hcover_top : M.α ≤ t₀ * ρ ^ L := by
    have hceil : logReal ((blockCount n d : ℝ) / (K : ℝ)) / logReal ρ ≤ (L : ℝ) := Nat.le_ceil _
    have hlog_le : logReal ((blockCount n d : ℝ) / (K : ℝ)) ≤ (L : ℝ) * logReal ρ :=
      (div_le_iff₀ hlogρ_pos).mp hceil
    have hpow_exp : ρ ^ L = expReal ((L : ℝ) * logReal ρ) := by
      have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
        intro m a; induction m with
        | zero => simp [expReal_zero]
        | succ m ihm => rw [pow_succ, ihm, ← expReal_add]; congr 1; push_cast; ring
      rw [← hnp L (logReal ρ), expReal_logReal (lt_trans zero_lt_one hρ_gt1)]
    have hratio : (blockCount n d : ℝ) / (K : ℝ) ≤ ρ ^ L := by
      rw [hpow_exp, ← expReal_logReal (div_pos hMn_pos hK_pos)]
      exact expReal_mono hlog_le
    have hmul := mul_le_mul_of_nonneg_left hratio ht0_pos.le
    have hleft : t₀ * ((blockCount n d : ℝ) / (K : ℝ)) = M.α := by
      dsimp only [t₀]; field_simp [ne_of_gt hMn_pos, ne_of_gt hK_pos]
    linarith
  -- Find `ℓ < L` with `t₀ * ρ^ℓ ≤ t ≤ t₀ * ρ^(ℓ + 1)` by 5-line induction on `m`
  have hex_shell : ∀ m : ℕ, 1 ≤ m → t ≤ t₀ * ρ ^ m →
      ∃ ℓ : ℕ, ℓ < m ∧ t₀ * ρ ^ ℓ ≤ t ∧ t ≤ t₀ * ρ ^ (ℓ + 1) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ htm
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨0, by omega, by simpa using ht_lo, htm⟩
      · rcases le_or_gt t (t₀ * ρ ^ m) with hle | hgt
        · obtain ⟨ℓ, hℓm, h1, h2⟩ := ih (by omega) hle
          exact ⟨ℓ, by omega, h1, h2⟩
        · exact ⟨m, by omega, hgt.le, htm⟩
  obtain ⟨ℓ, hℓL, hlo, hhi⟩ := hex_shell L hL_pos (ht_hi.trans hcover_top)
  have ht_le_b : t ≤ peelRight M ε ℓ := le_min ht_hi hhi
  have hb_le_ρt : peelRight M ε ℓ ≤ ρ * t := by
    calc peelRight M ε ℓ ≤ t₀ * ρ ^ (ℓ + 1) := min_le_right _ _
      _ = ρ * (t₀ * ρ ^ ℓ) := by rw [pow_succ]; ring
      _ ≤ ρ * t := mul_le_mul_of_nonneg_left hlo (by linarith)
  set uℓ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ)
  set ut := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
  have hu_le : uℓ ≤ ut :=
    nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
      (peelRight_pos M hK hε ℓ) (peelRight_le_one M ε ℓ) ht_le_b
  have hnot_ℓ : ¬(ρ * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) ∨
      ρ * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ ≤
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ)) := by
    intro hbad
    apply hw
    exact Set.mem_biUnion (Finset.mem_range.mpr hℓL) hbad
  push_neg at hnot_ℓ
  have hmono_exceed : blockExceedCount M.U M.hd M.hdn w ut ≤ blockExceedCount M.U M.hd M.hdn w uℓ := by
    unfold blockExceedCount
    exact Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hu_le.trans hj
  have hsum_card : ((oddBlocks n d).card : ℝ) + ((evenBlocks n d).card : ℝ) = (blockCount n d : ℝ) := by
    rw [oddBlocks_card, evenBlocks_card]
    have hnat : (blockCount n d + 1) / 2 + blockCount n d / 2 = blockCount n d := by omega
    exact_mod_cast hnat
  calc ((blockExceedCount M.U M.hd M.hdn w ut : ℕ) : ℝ)
      ≤ ((blockExceedCount M.U M.hd M.hdn w uℓ : ℕ) : ℝ) := by exact_mod_cast hmono_exceed
    _ = (((oddBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) +
        (((evenBlocks n d).filter (fun j => uℓ ≤ nullBlockMax M.U M.hd M.hdn j w)).card : ℝ) := by
        rw [blockExceedCount_eq_odd_add_even]; push_cast; rfl
    _ < ρ * ((oddBlocks n d).card : ℝ) * peelRight M ε ℓ +
        ρ * ((evenBlocks n d).card : ℝ) * peelRight M ε ℓ := add_lt_add hnot_ℓ.1 hnot_ℓ.2
    _ = ρ * (blockCount n d : ℝ) * peelRight M ε ℓ := by
        rw [← hsum_card]; ring
    _ ≤ ρ * (blockCount n d : ℝ) * (ρ * t) :=
        mul_le_mul_of_nonneg_left hb_le_ρt (mul_nonneg (by linarith) hMn_pos.le)
    _ = (1 + ε) * (blockCount n d : ℝ) * t := by
        have : ρ * (blockCount n d : ℝ) * (ρ * t) = ρ ^ 2 * (blockCount n d : ℝ) * t := by ring
        rw [this, hρ_sq]

/-! ### Theorem 2: Explicit Finite-Sample BH Power, FDR, and mFDR (Modes A & B) -/

/-- Explicit finite-sample BH support-recovery error bound `β_n^{BH}` (Theorem 2(1)). -/
noncomputable def betaBH {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : ℝ :=
  min 1 (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ))

lemma betaBH_nonneg {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : 0 ≤ betaBH M mode hK :=
  le_min zero_le_one (add_nonneg (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _)))

lemma betaBH_le_one {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) : betaBH M mode hK ≤ 1 :=
  min_le_left _ _

/-- Explicit finite-sample BH FDR upper bound (Theorem 2(2–3)). -/
noncomputable def bhFDRUpperBound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (ε : ℝ) : ℝ :=
  if K = blockCount n d then barDeltaLoc M
  else (1 + ε) * M.α + max (1 - (1 + ε) * M.α) 0 * min 1 (betaBH M mode hK + pPeel M ε)

/-- Explicit finite-sample BH mFDR upper bound (Theorem 2(2–3)). -/
noncomputable def bhMFDRUpperBound {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) (ε : ℝ) : ℝ :=
  if K = blockCount n d then
    (blockCount n d : ℝ) * barDeltaLoc M / (1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK))
  else
    (1 + ε) * M.α +
      max (1 - (1 + ε) * M.α) 0 * (blockCount n d : ℝ) * min 1 (betaBH M mode hK + pPeel M ε) /
        (1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK))

/-- Core deterministic event for BH support recovery (`E₁ ∩ E_BH`). -/
lemma bh_good_event_implies {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {w : Fin n → ℝ}
    (hloc : w ∉ locFailureEvent M)
    (hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ))
    (hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1)
    (hthr : ∀ j : Fin K, nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 ≤
      scoreMap M.U M.hdn (observedSignal M w) (M.τ j)) :
    trueSet M ⊆ bhDetect M mode (observedSignal M w) ∧
    K ≤ bhCutoff M mode (observedSignal M w) := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  set s := scoreMap M.U M.hdn (observedSignal M w)
  set L := greedyPeaksList d M.hd s
  have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
  have hLlen : K ≤ L.length := by
    have hc1 := Finset.card_le_card hTsub
    rw [trueSet_card M, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd s)] at hc1
    exact hc1
  -- Show `uK ≤ s (L[K - 1])` by cardinality pigeonhole (works in BOTH non-degenerate and degenerate cases!)
  have hsK_ge : uK ≤ s (L[K - 1]'(by omega)) := by
    by_contra hlt; push_neg at hlt
    have hsub_take : trueSet M ⊆ (L.take (K - 1)).toFinset := by
      intro t ht
      have htL : t ∈ L := List.mem_toFinset.mp (hTsub ht)
      obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp htL
      have hilt : i < K - 1 := by
        by_contra hge; push_neg at hge
        have hanti := greedyPeaksList_antitone d M.hd s (by omega : K - 1 < L.length) hiL hge
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
        have hge_uK : uK ≤ s (L[i]) := hj ▸ hthr j
        linarith
      have hi_take : i < (L.take (K - 1)).length := by rw [List.length_take_of_le (by omega)]; exact hilt
      rw [List.mem_toFinset, ← List.getElem_take (h := hi_take)]
      exact List.getElem_mem hi_take
    have hcard := Finset.card_le_card hsub_take
    have htake_card : ((L.take (K - 1)).toFinset).card ≤ K - 1 := by
      rw [List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd s).take,
        List.length_take_of_le (le_trans (Nat.sub_le K 1) hLlen)]
    rw [trueSet_card M] at hcard
    omega
  have hpK : nullPValue mode M.U M.hr M.hd M.σ (s (L[K - 1]'(by omega))) ≤
      (K : ℝ) * M.α / (blockCount n d : ℝ) :=
    (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (l2NormSq_nonneg _)).mp hsK_ge
  have hk_ge_K : K ≤ bhCutoff M mode (observedSignal M w) :=
    bhCutoff_ge_of_mem M mode (observedSignal M w) hK hLlen hpK
  refine ⟨?_, hk_ge_K⟩
  have hpos_cut : 1 ≤ bhCutoff M mode (observedSignal M w) := le_trans hK hk_ge_K
  rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hpos_cut]
  intro t ht
  refine Finset.mem_filter.mpr ⟨hTsub ht, ?_⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  have hk_pos : (0 : ℝ) < (bhCutoff M mode (observedSignal M w) : ℝ) := by exact_mod_cast (by omega : 0 < bhCutoff M mode (observedSignal M w))
  have hq0' : 0 < (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hk_pos M.hα0) hMn_pos
  have hq1' : (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hle : (bhCutoff M mode (observedSignal M w) : ℝ) ≤ (blockCount n d : ℝ) := by
      exact_mod_cast bhCutoff_le_blockCount M mode (observedSignal M w)
    nlinarith [M.hα1]
  have hq_le : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ (bhCutoff M mode (observedSignal M w) : ℝ) * M.α / (blockCount n d : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_ge_K) M.hα0.le) hMn_pos.le
  exact (nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 hq0' hq1' hq_le).trans (hthr j)

/-- Theorem 2(1): Explicit finite-sample BH simultaneous exact support-recovery power (`1 ≤ K`). -/
theorem bh_power_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    1 - betaBH M mode hK ≤ bhPower M mode := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
  have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
    rw [div_le_one hMn_pos]
    have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
    nlinarith [M.hα1]
  set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  have huK_nn : 0 ≤ uK := nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}
  set E_thr : Set (Fin n → ℝ) := ⋃ j : Fin K, {ε | scoreMap M.U M.hdn (observedSignal M ε) (M.τ j) < uK}
  have hm_pow : MeasurableSet E_pow :=
    measurableSet_of_finset_detector_pred (measurableSet_bhDetect_eq M mode) (fun D => trueSet M ⊆ D)
  have hm_thr : MeasurableSet E_thr :=
    MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
  have hsub : E_powᶜ ⊆ locFailureEvent M ∪ E_thr := by
    intro w hw
    by_cases hloc : w ∈ locFailureEvent M
    · exact Or.inl hloc
    · right
      by_contra hnot
      apply hw
      refine (bh_good_event_implies M mode hK hloc hq0 hq1 fun j => ?_).1
      by_contra hlt; push_neg at hlt
      exact hnot (Set.mem_iUnion.mpr ⟨j, hlt⟩)
  have hunion : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤
      noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := by
    have hsp : locFailureEvent M ∪ E_thr = locFailureEvent M ∪ (E_thr \ locFailureEvent M) := by
      ext x; by_cases hx : x ∈ locFailureEvent M <;> simp [hx]
    rw [hsp, (noiseProb n M.σ).union_disjoint (locFailureEvent_measurable M)
      (hm_thr.diff (locFailureEvent_measurable M)) disjoint_sdiff_self_right]
    gcongr; exact (noiseProb n M.σ).mono (hm_thr.diff (locFailureEvent_measurable M)) hm_thr Set.diff_subset
  have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
    rcases le_total 1 x with h | h
    · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
    · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
  have hfail_le : noiseProb n M.σ E_powᶜ ≤ ENNReal.ofReal (betaBH M mode hK) := by
    unfold betaBH; rw [hofmin]
    refine le_min ((noiseProb n M.σ).le_one hm_pow.compl) ?_
    calc noiseProb n M.σ E_powᶜ
        ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) :=
          (noiseProb n M.σ).mono hm_pow.compl ((locFailureEvent_measurable M).union hm_thr) hsub
      _ ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr := hunion
      _ ≤ ENNReal.ofReal (barDeltaLoc M) +
          ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
          add_le_add (noiseProb_locFailureEvent_le M)
            (noiseProb_center_threshold_fail_le M huK_nn (sqrt_nullThreshold_bh_le M mode hK))
      _ = ENNReal.ofReal (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
          (ENNReal.ofReal_add (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
  have hcompl : noiseProb n M.σ E_pow + noiseProb n M.σ E_powᶜ = 1 := by
    rw [← (noiseProb n M.σ).union_disjoint hm_pow hm_pow.compl disjoint_compl_right,
      Set.union_compl_self, (noiseProb n M.σ).univ]
  have hnt1 : noiseProb n M.σ E_pow ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow)
  have hnt2 : noiseProb n M.σ E_powᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow.compl)
  have hsum_r : (noiseProb n M.σ E_pow).toReal + (noiseProb n M.σ E_powᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add hnt1 hnt2, hcompl]; simp
  have hfail_r : (noiseProb n M.σ E_powᶜ).toReal ≤ betaBH M mode hK := by
    calc (noiseProb n M.σ E_powᶜ).toReal
        ≤ (ENNReal.ofReal (betaBH M mode hK)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail_le
      _ = betaBH M mode hK := ENNReal.toReal_ofReal (betaBH_nonneg M mode hK)
  unfold bhPower
  change 1 - betaBH M mode hK ≤ (noiseProb n M.σ E_pow).toReal
  linarith

/-- Lower bound on `E[max(R_BH, 1)] ≥ 1 + (K - 1)(1 - β_n^{BH}) ≥ 1`. -/
lemma bh_denom_ge {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) :
    1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK) ≤
      (nnIntegral (noiseProb n M.σ) fun ε =>
        ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal := by
  set E_pow : Set (Fin n → ℝ) := {ε | trueSet M ⊆ bhDetect M mode (observedSignal M ε)}
  have hm_pow : MeasurableSet E_pow :=
    measurableSet_of_finset_detector_pred (measurableSet_bhDetect_eq M mode) (fun D => trueSet M ⊆ D)
  have hm_R : Measurable (fun ε : Fin n → ℝ => (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (max (detR D) 1 : ℝ))
  have hm_ind : Measurable (fun ε : Fin n → ℝ => if ε ∈ E_pow then (1 : ℝ) else 0) :=
    measurable_ite_real hm_pow measurable_const
  have hK1_nn : 0 ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hm_lhs : Measurable (fun ε : Fin n → ℝ => 1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0)) :=
    measurable_add_real measurable_const (measurable_const_mul_real _ hm_ind)
  have hpt : ∀ ε : Fin n → ℝ,
      1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0) ≤
        (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
    intro ε
    by_cases h : ε ∈ E_pow
    · rw [if_pos h]
      have hcard : K ≤ detR (bhDetect M mode (observedSignal M ε)) :=
        calc K = (trueSet M).card := (trueSet_card M).symm
          _ ≤ detR (bhDetect M mode (observedSignal M ε)) := Finset.card_le_card h
      have hR : (K : ℝ) ≤ (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
        exact_mod_cast le_trans hcard (le_max_left _ _)
      linarith
    · rw [if_neg h]
      have h1 : (1 : ℝ) ≤ (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) := by
        exact_mod_cast le_max_right (detR (bhDetect M mode (observedSignal M ε))) 1
      linarith
  have hR_le : ∀ ε : Fin n → ℝ, (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) ≤ (blockCount n d : ℝ) := by
    intro ε
    have h1 : detR (bhDetect M mode (observedSignal M ε)) ≤ blockCount n d := by
      rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _
    have h2 : 1 ≤ blockCount n d := blockCount_pos M.hd M.hdn
    exact_mod_cast max_le h1 h2
  have hR_nt : nnIntegral (noiseProb n M.σ) (fun ε =>
      ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)) ≠ ⊤ := by
    have hle := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).1
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).2
      (fun ε => ENNReal.ofReal_le_ofReal (hR_le ε))
    rw [nnIntegral_const_ofReal _ (Nat.cast_nonneg _)] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hlhs_int : nnIntegral (noiseProb n M.σ)
      (fun ε => ENNReal.ofReal (1 + ((K : ℝ) - 1) * (if ε ∈ E_pow then (1 : ℝ) else 0))) =
      ENNReal.ofReal (1 + ((K : ℝ) - 1) * bhPower M mode) := by
    have hind : nnIntegral (noiseProb n M.σ) (fun ε => ENNReal.ofReal (if ε ∈ E_pow then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_pow := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_pow
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) measurable_const (measurable_const_mul_real _ hm_ind)
        (M := max 1 ((K : ℝ) - 1)) (le_max_of_le_left zero_le_one) (fun _ => zero_le_one)
        (fun ε => by split_ifs <;> linarith) (fun _ => le_max_left _ _)
        (fun ε => by split_ifs <;> linarith [le_max_left (1 : ℝ) ((K : ℝ) - 1), le_max_right (1 : ℝ) ((K : ℝ) - 1)]),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hK1_nn hm_ind zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      hind]
    have hnt_p : noiseProb n M.σ E_pow ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb n M.σ).le_one hm_pow)
    rw [← ENNReal.ofReal_toReal hnt_p, ← ENNReal.ofReal_mul hK1_nn,
      ← ENNReal.ofReal_add zero_le_one (mul_nonneg hK1_nn ENNReal.toReal_nonneg)]
    rfl
  have hmono := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_lhs).1 (IsNNMeas.of_ofReal hm_lhs).2
    (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2 (fun ε => ENNReal.ofReal_le_ofReal (hpt ε))
  rw [hlhs_int] at hmono
  have htr := ENNReal.toReal_mono hR_nt hmono
  have hpow_nn : 0 ≤ bhPower M mode := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (add_nonneg zero_le_one (mul_nonneg hK1_nn hpow_nn))] at htr
  have hpow := bh_power_ge M mode hK
  nlinarith

/-- Theorem 2(2–3a): Explicit finite-sample BH FDR control (`1 ≤ K`, Modes A & B). -/
theorem bh_fdr_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    bhFDR M mode ≤ bhFDRUpperBound M mode hK ε := by
  have hm_fdp : Measurable (fun w : Fin n → ℝ =>
      (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
      (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode)
      (fun D => (detV M D : ℝ) / (max (detR D) 1 : ℝ))
  have hfdp_nn : ∀ w : Fin n → ℝ,
      0 ≤ (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
        (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) :=
    fun w => div_nonneg (Nat.cast_nonneg _) (le_max_of_le_right zero_le_one)
  have hfdp_le1 : ∀ w : Fin n → ℝ,
      (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
        (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤ 1 := by
    intro w
    have hden_pos : (0 : ℝ) < (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right _ 1))
    rw [div_le_one hden_pos]
    exact_mod_cast (detV_le_detR M _).trans (le_max_left _ 1)
  by_cases hKeq : K = blockCount n d
  · unfold bhFDRUpperBound; rw [if_pos hKeq]
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤
        if w ∈ locFailureEvent M then (1 : ℝ) else 0 := by
      intro w
      by_cases hloc : w ∈ locFailureEvent M
      · rw [if_pos hloc]; exact hfdp_le1 w
      · rw [if_neg hloc]
        -- On `w ∉ locFailureEvent M`, `trueSet M ⊆ L.toFinset` and `L.toFinset.card ≤ M_n = K = (trueSet M).card`
        set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M w))
        have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
        have hLcard : L.toFinset.card ≤ (trueSet M).card := by
          rw [trueSet_card M, hKeq, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd _)]
          exact greedyPeaksList_length_le_blockCount M.hd M.hdn _
        have hLeq : L.toFinset = trueSet M := Finset.eq_of_subset_of_card_le hTsub hLcard |>.symm
        have hDsub : bhDetect M mode (observedSignal M w) ⊆ trueSet M := by
          rw [← hLeq]; intro t ht
          unfold bhDetect at ht; rw [List.mem_toFinset] at ht ⊢
          exact List.mem_of_mem_take ht
        have hV0 : detV M (bhDetect M mode (observedSignal M w)) = 0 := by
          unfold detV; rw [Finset.sdiff_eq_empty_iff_subset.mpr hDsub, Finset.card_empty]
        simp [hV0]
    have hind_m : Measurable (fun w => if w ∈ locFailureEvent M then (1 : ℝ) else 0) :=
      measurable_ite_real (locFailureEvent_measurable M) measurable_const
    have hind_int : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
        noiseProb n M.σ (locFailureEvent M) := by
      have heq : (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
          fun w => if w ∈ locFailureEvent M then (1 : ℝ≥0∞) else 0 := by
        ext w; by_cases hx : w ∈ locFailureEvent M <;> simp [hx]
      rw [heq, nnIntegral_indicator_one (noiseProb n M.σ) (locFailureEvent_measurable M)]
    have hmono := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_fdp).1 (IsNNMeas.of_ofReal hm_fdp).2
      (IsNNMeas.of_ofReal hind_m).1 (IsNNMeas.of_ofReal hind_m).2 (fun w => ENNReal.ofReal_le_ofReal (hpt w))
    rw [hind_int] at hmono
    unfold bhFDR
    calc (nnIntegral (noiseProb n M.σ) _).toReal
        ≤ (ENNReal.ofReal (barDeltaLoc M)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans (noiseProb_locFailureEvent_le M))
      _ = barDeltaLoc M := ENNReal.toReal_ofReal (barDeltaLoc_nonneg M)
  · unfold bhFDRUpperBound; rw [if_neg hKeq]
    have hKlt : K < blockCount n d := lt_of_le_of_ne M.K_le_blockCount hKeq
    have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_thr : Set (Fin n → ℝ) := ⋃ j : Fin K, {w | scoreMap M.U M.hdn (observedSignal M w) (M.τ j) < uK}
    set E_fail : Set (Fin n → ℝ) := locFailureEvent M ∪ E_thr ∪ bhPeelFailEvent M mode hK hε
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
    have hm_fail : MeasurableSet E_fail :=
      ((locFailureEvent_measurable M).union hm_thr).union (bhPeelFailEvent_measurable M mode hK hε)
    -- Probability bound `P(E_fail) ≤ min 1 (betaBH + pPeel)`
    have hfail_prob : noiseProb n M.σ E_fail ≤ ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) := by
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_fail) ?_
      have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
          noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
        intro A B hA hB
        have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
        gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.diff_subset
      have h12 : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤ ENNReal.ofReal (betaBH M mode hK) := by
        unfold betaBH; rw [hofmin]
        refine le_min ((noiseProb n M.σ).le_one ((locFailureEvent_measurable M).union hm_thr)) ?_
        calc noiseProb n M.σ (locFailureEvent M ∪ E_thr)
            ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr :=
              hunion2 _ _ (locFailureEvent_measurable M) hm_thr
          _ ≤ ENNReal.ofReal (barDeltaLoc M) +
              ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
              add_le_add (noiseProb_locFailureEvent_le M)
                (noiseProb_center_threshold_fail_le M
                  (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
                  (sqrt_nullThreshold_bh_le M mode hK))
          _ = ENNReal.ofReal (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
              (ENNReal.ofReal_add (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
      calc noiseProb n M.σ E_fail
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) + noiseProb n M.σ (bhPeelFailEvent M mode hK hε) :=
            hunion2 _ _ ((locFailureEvent_measurable M).union hm_thr) (bhPeelFailEvent_measurable M mode hK hε)
        _ ≤ ENNReal.ofReal (betaBH M mode hK) + ENNReal.ofReal (pPeel M ε) :=
            add_le_add h12 (noiseProb_bhPeelFailEvent_le M mode hK hε)
        _ = ENNReal.ofReal (betaBH M mode hK + pPeel M ε) :=
            (ENNReal.ofReal_add (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)).symm
    -- Pointwise bound: `FDP ≤ θ + max (1 - θ) 0 * 1_{E_fail}`
    set θ : ℝ := (1 + ε) * M.α
    have hθ_nn : 0 ≤ θ := mul_nonneg (by linarith) M.hα0.le
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤
        θ + max (1 - θ) 0 * (if w ∈ E_fail then (1 : ℝ) else 0) := by
      intro w
      by_cases hf : w ∈ E_fail
      · rw [if_pos hf, mul_one]
        have h1 := hfdp_le1 w
        have h2 : 1 ≤ θ + max (1 - θ) 0 := by linarith [le_max_left (1 - θ) 0]
        linarith
      · rw [if_neg hf, mul_zero, add_zero]
        have hloc : w ∉ locFailureEvent M := fun h => hf (Or.inl (Or.inl h))
        have hthr_not : w ∉ E_thr := fun h => hf (Or.inl (Or.inr h))
        have hpeel : w ∉ bhPeelFailEvent M mode hK hε := fun h => hf (Or.inr h)
        have hgood := bh_good_event_implies M mode hK hloc hq0 hq1 fun j => by
          by_contra hlt; push_neg at hlt; exact hthr_not (Set.mem_iUnion.mpr ⟨j, hlt⟩)
        set R := bhCutoff M mode (observedSignal M w)
        have hR_ge_K : K ≤ R := hgood.2
        have hR_pos_nat : 1 ≤ R := le_trans hK hR_ge_K
        have hR_le_Mn : R ≤ blockCount n d := bhCutoff_le_blockCount M mode _
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR_ge_K) M.hα0.le) hMn_pos.le
        have ht_hi : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ M.α := by
          rw [div_le_iff₀ hMn_pos]
          have : (R : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast hR_le_Mn
          nlinarith [M.hα0]
        have ht0 : 0 < (R : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hR_pos M.hα0) hMn_pos
        have ht1 : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := ht_hi.trans M.hα1.le
        set uR := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
        have hV_eq : detV M (bhDetect M mode (observedSignal M w)) = falseDiscAtThresh M w uR := by
          unfold detV falseDiscAtThresh
          rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hR_pos_nat]
          congr 1; ext t; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
        have hV_le : detV M (bhDetect M mode (observedSignal M w)) ≤ blockExceedCount M.U M.hd M.hdn w uR := by
          rw [hV_eq]; exact falseDiscAtThresh_le_blockExceedCount M (locEvent_implies_greedy M hloc).2.1 uR
        have hpeel_lt := peel_uniform_bound M mode hK hKlt hε hpeel ht_lo ht_hi ht0 ht1
        have hV_lt : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) < θ * (R : ℝ) := by
          have h1 : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
              (blockExceedCount M.U M.hd M.hdn w uR : ℝ) := by exact_mod_cast hV_le
          have h2 : (1 + ε) * (blockCount n d : ℝ) * ((R : ℝ) * M.α / (blockCount n d : ℝ)) = θ * (R : ℝ) := by
            dsimp only [θ]; field_simp [ne_of_gt hMn_pos]
          linarith
        have hmax_eq : max (detR (bhDetect M mode (observedSignal M w)) : ℝ) 1 = (R : ℝ) := by
          rw [bhDetect_card]; exact max_eq_left (by exact_mod_cast hR_pos_nat)
        rw [hmax_eq]
        exact (div_le_iff₀ hR_pos).mpr hV_lt.le
    have hind_m : Measurable (fun w => if w ∈ E_fail then (1 : ℝ) else 0) :=
      measurable_ite_real hm_fail measurable_const
    have hrhs_m : Measurable (fun w => θ + max (1 - θ) 0 * (if w ∈ E_fail then (1 : ℝ) else 0)) :=
      measurable_add_real measurable_const (measurable_const_mul_real _ hind_m)
    have hind_int : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ E_fail then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_fail := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_fail
    have hmono := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_fdp).1 (IsNNMeas.of_ofReal hm_fdp).2
      (IsNNMeas.of_ofReal hrhs_m).1 (IsNNMeas.of_ofReal hrhs_m).2 (fun w => ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) measurable_const (measurable_const_mul_real _ hind_m)
        (M := max θ (max (1 - θ) 0)) (le_max_of_le_left hθ_nn) (fun _ => hθ_nn)
        (fun w => by split_ifs <;> linarith [le_max_right (1 - θ) 0]) (fun _ => le_max_left _ _)
        (fun w => by split_ifs <;> linarith [le_max_left θ (max (1 - θ) 0), le_max_right θ (max (1 - θ) 0)]),
      nnIntegral_const_ofReal _ hθ_nn,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) (le_max_right _ _) hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num),
      hind_int] at hmono
    have hbound_e : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal
        ((detV M (bhDetect M mode (observedSignal M w)) : ℝ) /
          (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ))) ≤
        ENNReal.ofReal (θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε)) := by
      refine hmono.trans ?_
      rw [ENNReal.ofReal_add hθ_nn (mul_nonneg (le_max_right _ _) (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))),
        ENNReal.ofReal_mul (le_max_right _ _)]
      exact add_le_add_right (mul_le_mul_right hfail_prob _) _
    unfold bhFDR
    calc (nnIntegral (noiseProb n M.σ) _).toReal
        ≤ (ENNReal.ofReal (θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_e
      _ = θ + max (1 - θ) 0 * min 1 (betaBH M mode hK + pPeel M ε) :=
          ENNReal.toReal_ofReal (add_nonneg hθ_nn (mul_nonneg (le_max_right _ _)
            (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))))

/-- Theorem 2(2–3b): Explicit finite-sample BH mFDR control (`1 ≤ K`, Modes A & B). -/
theorem bh_mfdr_le {n d r K : ℕ} (M : LinearSubspaceModel n d r K)
    (mode : CalibrationMode) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    bhMFDR M mode ≤ bhMFDRUpperBound M mode hK ε := by
  have hMn_pos : (0 : ℝ) < (blockCount n d : ℝ) := by exact_mod_cast blockCount_pos M.hd M.hdn
  have hm_V : Measurable (fun w : Fin n → ℝ => (detV M (bhDetect M mode (observedSignal M w)) : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (detV M D : ℝ))
  have hm_R : Measurable (fun w : Fin n → ℝ => (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) :=
    measurable_of_finset_detector (measurableSet_bhDetect_eq M mode) (fun D => (max (detR D) 1 : ℝ))
  have hV_le_Mn : ∀ w : Fin n → ℝ, (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤ (blockCount n d : ℝ) := by
    intro w
    have h1 : detV M (bhDetect M mode (observedSignal M w)) ≤ blockCount n d :=
      (detV_le_detR M _).trans (by rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _)
    exact_mod_cast h1
  have hR_le_Mn : ∀ w : Fin n → ℝ, (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤ (blockCount n d : ℝ) := by
    intro w
    have h1 : detR (bhDetect M mode (observedSignal M w)) ≤ blockCount n d := by
      rw [bhDetect_card]; exact bhCutoff_le_blockCount M mode _
    exact_mod_cast max_le h1 (blockCount_pos M.hd M.hdn)
  set EV : ℝ := (nnIntegral (noiseProb n M.σ) fun w => ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M w)) : ℝ)).toReal
  set ER : ℝ := (nnIntegral (noiseProb n M.σ) fun w => ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)).toReal
  have hER_nt : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) ≠ ⊤ := by
    have hle := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_R).1 (IsNNMeas.of_ofReal hm_R).2
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).1
      (IsNNMeas.of_ofReal (h := fun _ => (blockCount n d : ℝ)) measurable_const).2
      (fun w => ENNReal.ofReal_le_ofReal (hR_le_Mn w))
    rw [nnIntegral_const_ofReal _ hMn_pos.le] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  set D_lb : ℝ := 1 + ((K : ℝ) - 1) * (1 - betaBH M mode hK)
  have hD_ge1 : 1 ≤ D_lb := by
    have hK1 : 0 ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hb1 : 0 ≤ 1 - betaBH M mode hK := sub_nonneg.mpr (betaBH_le_one M mode hK)
    dsimp only [D_lb]; nlinarith
  have hD_pos : 0 < D_lb := lt_of_lt_of_le zero_lt_one hD_ge1
  have hER_ge : D_lb ≤ ER := bh_denom_ge M mode hK
  have hER_pos : 0 < ER := lt_of_lt_of_le hD_pos hER_ge
  change EV / ER ≤ bhMFDRUpperBound M mode hK ε
  by_cases hKeq : K = blockCount n d
  · unfold bhMFDRUpperBound; rw [if_pos hKeq]
    have hpt : ∀ w : Fin n → ℝ, (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
        (blockCount n d : ℝ) * (if w ∈ locFailureEvent M then (1 : ℝ) else 0) := by
      intro w
      by_cases hloc : w ∈ locFailureEvent M
      · rw [if_pos hloc, mul_one]; exact hV_le_Mn w
      · rw [if_neg hloc, mul_zero]
        set L := greedyPeaksList d M.hd (scoreMap M.U M.hdn (observedSignal M w))
        have hTsub : trueSet M ⊆ L.toFinset := (locEvent_implies_greedy M hloc).1
        have hLcard : L.toFinset.card ≤ (trueSet M).card := by
          rw [trueSet_card M, hKeq, List.toFinset_card_of_nodup (greedyPeaksList_nodup d M.hd _)]
          exact greedyPeaksList_length_le_blockCount M.hd M.hdn _
        have hLeq : L.toFinset = trueSet M := (Finset.eq_of_subset_of_card_le hTsub hLcard).symm
        have hDsub : bhDetect M mode (observedSignal M w) ⊆ trueSet M := by
          rw [← hLeq]; intro t ht
          unfold bhDetect at ht; rw [List.mem_toFinset] at ht ⊢
          exact List.mem_of_mem_take ht
        have hV0 : detV M (bhDetect M mode (observedSignal M w)) = 0 := by
          unfold detV; rw [Finset.sdiff_eq_empty_iff_subset.mpr hDsub, Finset.card_empty]
        simp [hV0]
    have hind_m : Measurable (fun w => if w ∈ locFailureEvent M then (1 : ℝ) else 0) :=
      measurable_ite_real (locFailureEvent_measurable M) measurable_const
    have hind_int : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
        noiseProb n M.σ (locFailureEvent M) := by
      have heq : (fun w => ENNReal.ofReal (if w ∈ locFailureEvent M then (1 : ℝ) else 0)) =
          fun w => if w ∈ locFailureEvent M then (1 : ℝ≥0∞) else 0 := by
        ext w; by_cases hx : w ∈ locFailureEvent M <;> simp [hx]
      rw [heq, nnIntegral_indicator_one (noiseProb n M.σ) (locFailureEvent_measurable M)]
    have hmono := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_V).1 (IsNNMeas.of_ofReal hm_V).2
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hind_m)).1
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hind_m)).2
      (fun w => ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_const_mul_ofReal (noiseProb n M.σ) hMn_pos.le hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num), hind_int] at hmono
    have hEV_le : EV ≤ (blockCount n d : ℝ) * barDeltaLoc M := by
      have he : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M w)) : ℝ)) ≤
          ENNReal.ofReal ((blockCount n d : ℝ) * barDeltaLoc M) := by
        rw [ENNReal.ofReal_mul hMn_pos.le]
        exact hmono.trans (mul_le_mul_right (noiseProb_locFailureEvent_le M) _)
      calc EV ≤ (ENNReal.ofReal ((blockCount n d : ℝ) * barDeltaLoc M)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top he
        _ = (blockCount n d : ℝ) * barDeltaLoc M := ENNReal.toReal_ofReal (mul_nonneg hMn_pos.le (barDeltaLoc_nonneg M))
    calc EV / ER ≤ ((blockCount n d : ℝ) * barDeltaLoc M) / ER := div_le_div_of_nonneg_right hEV_le hER_pos.le
      _ ≤ ((blockCount n d : ℝ) * barDeltaLoc M) / D_lb :=
          div_le_div_of_nonneg_left (mul_nonneg hMn_pos.le (barDeltaLoc_nonneg M)) hD_pos hER_ge
  · unfold bhMFDRUpperBound; rw [if_neg hKeq]
    have hKlt : K < blockCount n d := lt_of_le_of_ne M.K_le_blockCount hKeq
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hq0 : 0 < (K : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hK_pos M.hα0) hMn_pos
    have hq1 : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := by
      rw [div_le_one hMn_pos]
      have hKMn : (K : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast M.K_le_blockCount
      nlinarith [M.hα1]
    set uK := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
    set E_thr : Set (Fin n → ℝ) := ⋃ j : Fin K, {w | scoreMap M.U M.hdn (observedSignal M w) (M.τ j) < uK}
    set E_fail : Set (Fin n → ℝ) := locFailureEvent M ∪ E_thr ∪ bhPeelFailEvent M mode hK hε
    have hm_thr : MeasurableSet E_thr :=
      MeasurableSet.iUnion fun j => (measurable_scoreMap_obs M (M.τ j)) (measurableSet_Iio_real uK)
    have hm_fail : MeasurableSet E_fail :=
      ((locFailureEvent_measurable M).union hm_thr).union (bhPeelFailEvent_measurable M mode hK hε)
    have hfail_prob : noiseProb n M.σ E_fail ≤ ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) := by
      have hofmin : ∀ x : ℝ, ENNReal.ofReal (min 1 x) = min 1 (ENNReal.ofReal x) := fun x => by
        rcases le_total 1 x with h | h
        · rw [min_eq_left h, ENNReal.ofReal_one, min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
        · rw [min_eq_right h, min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h)]
      rw [hofmin]
      refine le_min ((noiseProb n M.σ).le_one hm_fail) ?_
      have hunion2 : ∀ A B : Set (Fin n → ℝ), MeasurableSet A → MeasurableSet B →
          noiseProb n M.σ (A ∪ B) ≤ noiseProb n M.σ A + noiseProb n M.σ B := by
        intro A B hA hB
        have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
        rw [hsp, (noiseProb n M.σ).union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
        gcongr; exact (noiseProb n M.σ).mono (hB.diff hA) hB Set.diff_subset
      have h12 : noiseProb n M.σ (locFailureEvent M ∪ E_thr) ≤ ENNReal.ofReal (betaBH M mode hK) := by
        unfold betaBH; rw [hofmin]
        refine le_min ((noiseProb n M.σ).le_one ((locFailureEvent_measurable M).union hm_thr)) ?_
        calc noiseProb n M.σ (locFailureEvent M ∪ E_thr)
            ≤ noiseProb n M.σ (locFailureEvent M) + noiseProb n M.σ E_thr :=
              hunion2 _ _ (locFailureEvent_measurable M) hm_thr
          _ ≤ ENNReal.ofReal (barDeltaLoc M) +
              ENNReal.ofReal ((K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
              add_le_add (noiseProb_locFailureEvent_le M)
                (noiseProb_center_threshold_fail_le M
                  (nullThreshold_nonneg mode M.U M.hU M.hr M.hd M.hσ hq0 hq1)
                  (sqrt_nullThreshold_bh_le M mode hK))
          _ = ENNReal.ofReal (barDeltaLoc M + (K : ℝ) * stdNormalCDF ((sqrtThresholdUBBH M mode hK - M.μ_min) / M.σ)) :=
              (ENNReal.ofReal_add (barDeltaLoc_nonneg M) (mul_nonneg (Nat.cast_nonneg K) (stdNormalCDF_nonneg _))).symm
      calc noiseProb n M.σ E_fail
          ≤ noiseProb n M.σ (locFailureEvent M ∪ E_thr) + noiseProb n M.σ (bhPeelFailEvent M mode hK hε) :=
            hunion2 _ _ ((locFailureEvent_measurable M).union hm_thr) (bhPeelFailEvent_measurable M mode hK hε)
        _ ≤ ENNReal.ofReal (betaBH M mode hK) + ENNReal.ofReal (pPeel M ε) :=
            add_le_add h12 (noiseProb_bhPeelFailEvent_le M mode hK hε)
        _ = ENNReal.ofReal (betaBH M mode hK + pPeel M ε) :=
            (ENNReal.ofReal_add (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)).symm
    set θ : ℝ := (1 + ε) * M.α
    have hθ_nn : 0 ≤ θ := mul_nonneg (by linarith) M.hα0.le
    set C_err : ℝ := max (1 - θ) 0 * (blockCount n d : ℝ)
    have hCerr_nn : 0 ≤ C_err := mul_nonneg (le_max_right _ _) hMn_pos.le
    have hpt : ∀ w : Fin n → ℝ,
        (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
        θ * (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) +
          C_err * (if w ∈ E_fail then (1 : ℝ) else 0) := by
      intro w
      by_cases hf : w ∈ E_fail
      · rw [if_pos hf, mul_one]
        have hVR : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
            (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) := by
          exact_mod_cast (detV_le_detR M _).trans (le_max_left _ 1)
        have hRle : (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) ≤ (blockCount n d : ℝ) := hR_le_Mn w
        have hRnn : 0 ≤ (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) := le_max_of_le_right zero_le_one
        dsimp only [C_err]
        rcases le_total 1 θ with hθ1 | hθ1
        · nlinarith [le_max_right (1 - θ) 0]
        · have hmax : max (1 - θ) 0 = 1 - θ := max_eq_left (by linarith)
          rw [hmax]; nlinarith
      · rw [if_neg hf, mul_zero, add_zero]
        have hloc : w ∉ locFailureEvent M := fun h => hf (Or.inl (Or.inl h))
        have hthr_not : w ∉ E_thr := fun h => hf (Or.inl (Or.inr h))
        have hpeel : w ∉ bhPeelFailEvent M mode hK hε := fun h => hf (Or.inr h)
        have hgood := bh_good_event_implies M mode hK hloc hq0 hq1 fun j => by
          by_contra hlt; push_neg at hlt; exact hthr_not (Set.mem_iUnion.mpr ⟨j, hlt⟩)
        set R := bhCutoff M mode (observedSignal M w)
        have hR_ge_K : K ≤ R := hgood.2
        have hR_pos_nat : 1 ≤ R := le_trans hK hR_ge_K
        have hR_le_Mn : R ≤ blockCount n d := bhCutoff_le_blockCount M mode _
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
        have ht_lo : (K : ℝ) * M.α / (blockCount n d : ℝ) ≤ (R : ℝ) * M.α / (blockCount n d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hR_ge_K) M.hα0.le) hMn_pos.le
        have ht_hi : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ M.α := by
          rw [div_le_iff₀ hMn_pos]
          have : (R : ℝ) ≤ (blockCount n d : ℝ) := by exact_mod_cast hR_le_Mn
          nlinarith [M.hα0]
        have ht0 : 0 < (R : ℝ) * M.α / (blockCount n d : ℝ) := div_pos (mul_pos hR_pos M.hα0) hMn_pos
        have ht1 : (R : ℝ) * M.α / (blockCount n d : ℝ) ≤ 1 := ht_hi.trans M.hα1.le
        set uR := nullThreshold mode M.U M.hU M.hr M.hd M.hσ ht0 ht1
        have hV_eq : detV M (bhDetect M mode (observedSignal M w)) = falseDiscAtThresh M w uR := by
          unfold detV falseDiscAtThresh
          rw [bhDetect_eq_filter_ge M mode (observedSignal M w) hR_pos_nat]
          congr 1; ext t; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
        have hV_le : detV M (bhDetect M mode (observedSignal M w)) ≤ blockExceedCount M.U M.hd M.hdn w uR := by
          rw [hV_eq]; exact falseDiscAtThresh_le_blockExceedCount M (locEvent_implies_greedy M hloc).2.1 uR
        have hpeel_lt := peel_uniform_bound M mode hK hKlt hε hpeel ht_lo ht_hi ht0 ht1
        have hmax_eq : max (detR (bhDetect M mode (observedSignal M w)) : ℝ) 1 = (R : ℝ) := by
          rw [bhDetect_card]; exact max_eq_left (by exact_mod_cast hR_pos_nat)
        rw [hmax_eq]
        have h1 : (detV M (bhDetect M mode (observedSignal M w)) : ℝ) ≤
            (blockExceedCount M.U M.hd M.hdn w uR : ℝ) := by exact_mod_cast hV_le
        have h2 : (1 + ε) * (blockCount n d : ℝ) * ((R : ℝ) * M.α / (blockCount n d : ℝ)) = θ * (R : ℝ) := by
          dsimp only [θ]; field_simp [ne_of_gt hMn_pos]
        linarith
    have hind_m : Measurable (fun w => if w ∈ E_fail then (1 : ℝ) else 0) :=
      measurable_ite_real hm_fail measurable_const
    have hrhs_m : Measurable (fun w => θ * (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ) +
        C_err * (if w ∈ E_fail then (1 : ℝ) else 0)) :=
      measurable_add_real (measurable_const_mul_real θ hm_R) (measurable_const_mul_real C_err hind_m)
    have hind_int : nnIntegral (noiseProb n M.σ) (fun w => ENNReal.ofReal (if w ∈ E_fail then (1 : ℝ) else 0)) =
        noiseProb n M.σ E_fail := nnIntegral_ofReal_ite_one (noiseProb n M.σ) hm_fail
    have hmono := nnIntegral_mono (noiseProb n M.σ) (IsNNMeas.of_ofReal hm_V).1 (IsNNMeas.of_ofReal hm_V).2
      (IsNNMeas.of_ofReal hrhs_m).1 (IsNNMeas.of_ofReal hrhs_m).2 (fun w => ENNReal.ofReal_le_ofReal (hpt w))
    rw [nnIntegral_add_ofReal (noiseProb n M.σ) (measurable_const_mul_real θ hm_R) (measurable_const_mul_real C_err hind_m)
        (M := max (θ * (blockCount n d : ℝ)) C_err) (le_max_of_le_left (mul_nonneg hθ_nn hMn_pos.le))
        (fun w => mul_nonneg hθ_nn (le_max_of_le_right zero_le_one))
        (fun w => by split_ifs <;> linarith)
        (fun w => (mul_le_mul_of_nonneg_left (hR_le_Mn w) hθ_nn).trans (le_max_left _ _))
        (fun w => by split_ifs <;> linarith [le_max_left (θ * (blockCount n d : ℝ)) C_err, le_max_right (θ * (blockCount n d : ℝ)) C_err, mul_nonneg hθ_nn hMn_pos.le]),
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hθ_nn hm_R hMn_pos.le (fun _ => le_max_of_le_right zero_le_one) hR_le_Mn,
      nnIntegral_const_mul_ofReal (noiseProb n M.σ) hCerr_nn hind_m zero_le_one
        (fun w => by split_ifs <;> norm_num) (fun w => by split_ifs <;> norm_num),
      hind_int] at hmono
    have hEV_le : EV ≤ θ * ER + C_err * min 1 (betaBH M mode hK + pPeel M ε) := by
      have hnt_rhs : ENNReal.ofReal θ * nnIntegral (noiseProb n M.σ)
            (fun w => ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M w))) 1 : ℝ)) +
          ENNReal.ofReal C_err * ENNReal.ofReal (min 1 (betaBH M mode hK + pPeel M ε)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hER_nt,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
      have hle_e := hmono.trans (add_le_add_right (mul_le_mul_right hfail_prob _) _)
      have htr := ENNReal.toReal_mono hnt_rhs hle_e
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hER_nt)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ_nn, ENNReal.toReal_ofReal hCerr_nn,
        ENNReal.toReal_ofReal (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))] at htr
      exact htr
    have hnum_nn : 0 ≤ C_err * min 1 (betaBH M mode hK + pPeel M ε) :=
      mul_nonneg hCerr_nn (le_min zero_le_one (add_nonneg (betaBH_nonneg M mode hK) (pPeel_nonneg M ε)))
    calc EV / ER
        ≤ (θ * ER + C_err * min 1 (betaBH M mode hK + pPeel M ε)) / ER :=
          div_le_div_of_nonneg_right hEV_le hER_pos.le
      _ = θ + C_err * min 1 (betaBH M mode hK + pPeel M ε) / ER := by
          rw [add_div, mul_div_cancel_right₀ θ (ne_of_gt hER_pos)]
      _ ≤ θ + C_err * min 1 (betaBH M mode hK + pPeel M ε) / D_lb :=
          add_le_add_right (div_le_div_of_nonneg_left hnum_nn hD_pos hER_ge) θ

/-! ## Section 10: Companion Sharpness & Structural Obstruction Theorems (Theorem 3) -/

/-- Exact operator norm of a `1 × 1` matrix: `opNorm A = |A 0 0|`. -/
lemma opNorm_fin1 (A : Matrix (Fin 1) (Fin 1) ℝ) : opNorm A = |A 0 0| := by
  have hl2_1 : ∀ v : Fin 1 → ℝ, l2Norm v = |v 0| := fun v => by
    unfold l2Norm l2NormSq
    rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  have hmul : ∀ v : Fin 1 → ℝ, (A.mulVec v) 0 = A 0 0 * v 0 := fun v => by
    simp [Matrix.mulVec, dotProduct]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_forall (abs_nonneg _) fun v hv => ?_
    rw [hl2_1] at hv ⊢
    rw [hmul, abs_mul]
    nlinarith [abs_nonneg (A 0 0)]
  · have hv1 : l2Norm (fun _ : Fin 1 => (1 : ℝ)) ≤ 1 := by rw [hl2_1]; simp
    have hmem := le_csSup (opNorm_bddAbove A) ⟨fun _ => 1, hv1, rfl⟩
    rw [hl2_1, hmul, mul_one] at hmem
    exact hmem

/-! ### Theorem 3(c)(1): Universal Subspace Dimension Obstruction (`2 r ≥ d + 2 → γ₁(U) = 1`) -/

/-- Theorem 3(c)(1): Whenever `1 ≤ r ≤ d` and `2 * r ≥ d + 2`, every `d × r` matrix `U` with
orthonormal columns (`Uᵀ U = I_r`) satisfies `singleShiftIncoherence U = 1` (and hence
`1 ≤ shiftIncoherence U s_min` for every `s_min`). -/
theorem dim_obstruction_singleShiftIncoherence {d r : ℕ}
    (_hr : 1 ≤ r) (hrd : r ≤ d) (hdim : d + 2 ≤ 2 * r)
    (U : Matrix (Fin d) (Fin r) ℝ) (hU : U.transpose * U = 1) :
    singleShiftIncoherence U = 1 := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : 0 < d := by omega
  let Φ : (Fin r → ℝ) × (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ :=
    { toFun := fun p => ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2, (U.mulVec p.1) ⟨0, hd0⟩)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · ext i
          change ((shiftMatrix d 1).mulVec (U.mulVec (p.1 + q.1)) - U.mulVec (p.2 + q.2)) i =
            ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2) i +
            ((shiftMatrix d 1).mulVec (U.mulVec q.1) - U.mulVec q.2) i
          simp only [Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]; ring
        · change (U.mulVec (p.1 + q.1)) ⟨0, hd0⟩ = (U.mulVec p.1) ⟨0, hd0⟩ + (U.mulVec q.1) ⟨0, hd0⟩
          simp only [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · ext i
          change ((shiftMatrix d 1).mulVec (U.mulVec (c • p.1)) - U.mulVec (c • p.2)) i =
            c * ((shiftMatrix d 1).mulVec (U.mulVec p.1) - U.mulVec p.2) i
          simp only [Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        · change (U.mulVec (c • p.1)) ⟨0, hd0⟩ = c * (U.mulVec p.1) ⟨0, hd0⟩
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hdom : Module.finrank ℝ ((Fin r → ℝ) × (Fin r → ℝ)) = r + r := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
    have hcod : Module.finrank ℝ ((Fin d → ℝ) × ℝ) = d + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    rw [hdom, hcod] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push_neg at hnot_inj
  obtain ⟨p₁, p₂, hΦeq, hpne⟩ := hnot_inj
  set a : Fin r → ℝ := p₁.1 - p₂.1
  set b : Fin r → ℝ := p₁.2 - p₂.2
  have hab_ne : (a, b) ≠ (0, 0) := by
    intro h0; apply hpne
    ext i
    · have := congrFun (congrArg Prod.fst h0) i
      dsimp only [a] at this; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
    · have := congrFun (congrArg Prod.snd h0) i
      dsimp only [b] at this; simp only [Pi.sub_apply, Pi.zero_apply] at this; linarith
  have hΦ0 : Φ (a, b) = (0, 0) := by
    have : (a, b) = p₁ - p₂ := rfl
    rw [this, map_sub, hΦeq, sub_self]; rfl
  have hshift_eq : (shiftMatrix d 1).mulVec (U.mulVec a) = U.mulVec b :=
    sub_eq_zero.mp (congrArg Prod.fst hΦ0)
  have hv0 : (U.mulVec a) ⟨0, hd0⟩ = 0 := congrArg Prod.snd hΦ0
  -- Because `(U a)_0 = 0`, `‖T₁ (U a)‖₂² = ‖U a‖₂²`
  have hnorm_shift : l2NormSq ((shiftMatrix d 1).mulVec (U.mulVec a)) = l2NormSq (U.mulVec a) := by
    unfold l2NormSq
    have hlhs : ∑ i : Fin d, ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 + 1 < d),
          ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.1 + 1 < d)]
      have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 + 1 < d),
          ((shiftMatrix d 1).mulVec (U.mulVec a) i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.1 + 1 < d := (Finset.mem_filter.mp hi).2
        rw [shiftMatrix_mulVec, dif_neg hnot]; norm_num
      rw [htail, add_zero]
    have hrhs : ∑ j : Fin d, ((U.mulVec a) j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≠ 0), ((U.mulVec a) j) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 ≠ 0)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ j.1 ≠ 0), ((U.mulVec a) j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj0_val : j.1 = 0 := by have := (Finset.mem_filter.mp hj).2; omega
        have hj0 : j = ⟨0, hd0⟩ := Fin.ext hj0_val
        rw [hj0, hv0]; norm_num
      rw [hzero, add_zero]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun (i : Fin d) hi => (⟨i.1 + 1, (Finset.mem_filter.mp hi).2⟩ : Fin d)) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro j hj
      have hjne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - 1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp; omega)⟩
    · intro i hi
      rw [shiftMatrix_mulVec, dif_pos (Finset.mem_filter.mp hi).2]
  have ha_eq_b : l2NormSq b = l2NormSq a := by
    rw [← l2Norm_mulVec_orthonormal hU b, ← hshift_eq, hnorm_shift, l2Norm_mulVec_orthonormal hU a]
  have ha_pos : 0 < l2Norm a := by
    by_contra hle; push_neg at hle
    have ha0 : a = 0 := l2Norm_eq_zero.mp (le_antisymm hle (l2Norm_nonneg a))
    have hb0 : b = 0 := by
      rw [ha0, l2NormSq_zero] at ha_eq_b
      exact l2Norm_eq_zero.mp (by unfold l2Norm; rw [ha_eq_b, Real.sqrt_zero])
    exact hab_ne (Prod.ext ha0 hb0)
  set a' : Fin r → ℝ := (l2Norm a)⁻¹ • a
  set b' : Fin r → ℝ := (l2Norm a)⁻¹ • b
  have ha'_norm : l2Norm a' = 1 := by
    dsimp only [a']; rw [l2Norm_smul, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_cancel₀ (ne_of_gt ha_pos)]
  have hb'_norm : l2Norm b' = 1 := by
    have hnb : l2Norm b = l2Norm a := by unfold l2Norm; rw [ha_eq_b]
    dsimp only [b']; rw [l2Norm_smul, abs_of_pos (inv_pos.mpr ha_pos), hnb, inv_mul_cancel₀ (ne_of_gt ha_pos)]
  have hact : (U.transpose * shiftMatrix d 1 * U).mulVec a' = b' := by
    calc (U.transpose * shiftMatrix d 1 * U).mulVec a'
        = U.transpose.mulVec ((shiftMatrix d 1).mulVec (U.mulVec ((l2Norm a)⁻¹ • a))) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc, a']
      _ = (l2Norm a)⁻¹ • U.transpose.mulVec ((shiftMatrix d 1).mulVec (U.mulVec a)) := by
          simp only [Matrix.mulVec_smul]
      _ = (l2Norm a)⁻¹ • U.transpose.mulVec (U.mulVec b) := by rw [hshift_eq]
      _ = (l2Norm a)⁻¹ • ((U.transpose * U).mulVec b) := by rw [Matrix.mulVec_mulVec]
      _ = b' := by rw [hU, Matrix.one_mulVec]
  have hge1 : 1 ≤ opNorm (U.transpose * shiftMatrix d 1 * U) := by
    have hmem := le_csSup (opNorm_bddAbove (U.transpose * shiftMatrix d 1 * U)) ⟨a', ha'_norm.le, rfl⟩
    rwa [hact, hb'_norm] at hmem
  have hle1 : singleShiftIncoherence U ≤ 1 := by
    unfold singleShiftIncoherence
    split_ifs with hne
    · exact Finset.sup'_le _ _ fun s _ => opNorm_shift_le_one hU s
    · exact zero_le_one
  exact le_antisymm hle1 (hge1.trans (opNorm_le_singleShiftIncoherence U le_rfl (by omega)))

/-! ### Theorem 3(b)(1): Exact BH mFDR `= (α + α²)/(1 + α²) > α` at `d = 1, r = 1, K = 0, n = 2` -/

/-- Exact `d = 1, r = 1, K = 0, n = 2` model witnessing strict BH mFDR exceedance `> α` for all `α ∈ (0, 1)`. -/
def counterexampleModelK0 (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1) :
    LinearSubspaceModel 2 1 1 0 where
  hr := le_rfl
  hrd := le_rfl
  hdn := by omega
  σ := σ
  hσ := hσ
  α := α
  hα0 := hα0
  hα1 := hα1
  U := fun _ _ => 1
  hU := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  s_min := 1
  hs_min := le_rfl
  τ := Fin.elim0
  hsep := fun j => Fin.elim0 j
  a := Fin.elim0
  μ_min := 1
  hμ_min := zero_lt_one
  ha := fun j => Fin.elim0 j
  hγ := by
    have h1 : singleShiftIncoherence (fun _ _ : Fin 1 => (1 : ℝ)) = 0 := by
      unfold singleShiftIncoherence; simp
    have h2 : twoShiftSet 1 1 = ∅ := by
      unfold twoShiftSet; simp
    unfold shiftIncoherence
    rw [h1, h2]; simp

private lemma finset_sup'_fin1 {β : Type*} [SemilatticeSup β]
    (H : (Finset.univ : Finset (Fin 1)).Nonempty) (f : Fin 1 → β) :
    Finset.univ.sup' H f = f 0 :=
  le_antisymm
    (Finset.sup'_le _ _ fun i _ => by rw [Fin.eq_zero i])
    (Finset.le_sup' f (Finset.mem_univ 0))

lemma blockMaxScore_d1_r1 (mode : CalibrationMode) (z : Fin (2 * 1 - 1) → ℝ) :
    blockMaxScore mode (fun _ _ : Fin 1 => (1 : ℝ)) le_rfl le_rfl z = (z ⟨0, by omega⟩) ^ 2 := by
  have hbp : blockProj (fun _ _ : Fin 1 => (1 : ℝ)) le_rfl 0 z 0 = z ⟨0, by omega⟩ := by
    unfold blockProj blockWindow
    simp [Matrix.mulVec, dotProduct]
  cases mode
  · unfold blockMaxScore blockScoreA
    rw [finset_sup'_fin1, l2NormSq, Fin.sum_univ_one, hbp]
  · unfold blockMaxScore blockScoreB
    rw [finset_sup'_fin1, finset_sup'_fin1, Nat.cast_one, one_mul, hbp]

lemma normalProb_sq_ge_nullThreshold_d1_r1 (mode : CalibrationMode) {σ : ℝ} (hσ : 0 < σ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let U : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    have hU : U.transpose * U = 1 := by ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
    normalProb σ {x : ℝ | nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1 ≤ x ^ 2} = ENNReal.ofReal q := by
  intro U hU
  set u := nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1
  have h1D : normalProb σ {x : ℝ | u ≤ x ^ 2} =
      noiseProb (2 * 1 - 1) σ {z | u ≤ blockMaxScore mode U le_rfl le_rfl z} := by
    have hset : {z : Fin (2 * 1 - 1) → ℝ | u ≤ blockMaxScore mode U le_rfl le_rfl z} =
        Set.univ.pi fun _ : Fin (2 * 1 - 1) => {x : ℝ | u ≤ x ^ 2} := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
      dsimp only [U]; rw [blockMaxScore_d1_r1]
      exact ⟨fun h i => by have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); exact hi ▸ h,
             fun h => h ⟨0, by omega⟩⟩
    have hm : MeasurableSet {x : ℝ | u ≤ x ^ 2} :=
      (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u)
    rw [hset, noiseProb, finPiProb_univ_pi _ _ (fun _ => hm), Fin.prod_univ_one]
  rw [h1D, noiseProb_blockMaxScore_ge_eq_gt mode U hU le_rfl le_rfl hσ u]
  have hm_gt : MeasurableSet {z : Fin (2 * 1 - 1) → ℝ | u < blockMaxScore mode U le_rfl le_rfl z} :=
    (measurable_of_continuous_fin_real (blockMaxScore_continuous mode U le_rfl le_rfl)) (measurableSet_Ioi_real u)
  have hnt : noiseProb (2 * 1 - 1) σ {z | u < blockMaxScore mode U le_rfl le_rfl z} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb (2 * 1 - 1) σ).le_one hm_gt)
  rw [← ENNReal.ofReal_toReal hnt]
  congr 1
  exact nullPValue_nullThreshold mode U hU le_rfl le_rfl hσ hq0 hq1

/-- Theorem 3(b)(1): For every `σ > 0`, every `α ∈ (0, 1)`, and both calibration modes A & B,
at `d = 1, r = 1, K = 0, n = 2` (where `γ₁(U) = γ(U, 1) = 0`), Benjamini–Hochberg satisfies
`bhMFDR M mode = (α + α²) / (1 + α²) > α`, proving zero-slack mFDR control is impossible. -/
theorem bh_mfdr_exact_counterexample_K0 (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1)
    (mode : CalibrationMode) :
    let M := counterexampleModelK0 σ α hσ hα0 hα1
    bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) ∧ α < bhMFDR M mode := by
  intro M
  have hMn2 : blockCount 2 1 = 2 := by unfold blockCount; norm_num
  have hq1_0 : 0 < α / 2 := by linarith
  have hq1_1 : α / 2 ≤ 1 := by linarith
  set u₁ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1
  set u₂ := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hα0 hα1.le
  have hu2_le_u1 : u₂ ≤ u₁ :=
    nullThreshold_anti mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1 hα0 hα1.le (by linarith)
  have hobs : ∀ ε : Fin 2 → ℝ, observedSignal M ε = ε := fun ε => by
    ext i; simp [observedSignal, cleanSignal]
  have hscore : ∀ (ε : Fin 2 → ℝ) (t : Fin (2 - 1 + 1)),
      scoreMap M.U M.hdn (observedSignal M ε) t = (ε t) ^ 2 := fun ε t => by
    rw [hobs]
    unfold scoreMap l2NormSq projectedVec windowExtract
    simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct]
    simp [M, counterexampleModelK0]
  have hL_len : ∀ ε : Fin 2 → ℝ,
      (greedyPeaksList 1 M.hd (scoreMap M.U M.hdn (observedSignal M ε))).length = 2 := by
    intro ε
    set s := scoreMap M.U M.hdn (observedSignal M ε)
    have hLfull : ∀ (A : Finset (Fin 2)), ∀ t ∈ A, t ∈ greedyPeaksAux 1 M.hd s A := by
      intro A
      induction hcard : A.card using Nat.strong_induction_on generalizing A with
      | h k ih =>
        intro t htA
        rw [greedyPeaksAux, dif_pos ⟨t, htA⟩]
        by_cases heq : t = argmaxFin s A ⟨t, htA⟩
        · exact List.mem_cons.mpr (Or.inl heq)
        · apply List.mem_cons_of_mem
          have htA' : t ∈ eraseNbhd 1 A (argmaxFin s A ⟨t, htA⟩) := by
            simp only [eraseNbhd, Finset.mem_filter]
            exact ⟨htA, by have hne : t.1 ≠ (argmaxFin s A ⟨t, htA⟩).1 := fun h => heq (Fin.ext h); omega⟩
          exact ih _ (hcard ▸ eraseNbhd_card_lt M.hd (argmaxFin_mem s A ⟨t, htA⟩)) _ rfl t htA'
    have huniv : (greedyPeaksList 1 M.hd s).toFinset = Finset.univ := by
      ext t; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hLfull Finset.univ t (Finset.mem_univ t)
    have hc := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup (greedyPeaksList_nodup 1 M.hd s), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  -- Define the 3 disjoint measurable events `E₂, E₁a, E₁b`
  set A₁ : Set ℝ := {x : ℝ | u₁ ≤ x ^ 2}
  set A₂ : Set ℝ := {x : ℝ | u₂ ≤ x ^ 2}
  set B₂ : Set ℝ := {x : ℝ | x ^ 2 < u₂}
  have hmA₁ : MeasurableSet A₁ := (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u₁)
  have hmA₂ : MeasurableSet A₂ := (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Ici_real u₂)
  have hmB₂ : MeasurableSet B₂ := (measurable_of_continuous_borel (continuous_id.pow 2)) (measurableSet_Iio_real u₂)
  set E₂ : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => A₂
  set E₁a : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 => if i = 0 then A₁ else B₂
  set E₁b : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 => if i = 0 then B₂ else A₁
  have hmE₂ : MeasurableSet E₂ := MeasurableSet.univ_pi fun _ => hmA₂
  have hmE₁a : MeasurableSet E₁a := MeasurableSet.univ_pi fun i => by split_ifs; exact hmA₁; exact hmB₂
  have hmE₁b : MeasurableSet E₁b := MeasurableSet.univ_pi fun i => by split_ifs; exact hmB₂; exact hmA₁
  -- Exact probabilities of `A₁, A₂, B₂` and `E₂, E₁a, E₁b`
  have hPA₁ : normalProb σ A₁ = ENNReal.ofReal (α / 2) :=
    normalProb_sq_ge_nullThreshold_d1_r1 mode hσ hq1_0 hq1_1
  have hPA₂ : normalProb σ A₂ = ENNReal.ofReal α :=
    normalProb_sq_ge_nullThreshold_d1_r1 mode hσ hα0 hα1.le
  have hPB₂ : normalProb σ B₂ = ENNReal.ofReal (1 - α) := by
    have hdisj : Disjoint A₂ B₂ := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp only [A₂, B₂, Set.mem_setOf_eq] at hx1 hx2; linarith
    have hunion : A₂ ∪ B₂ = Set.univ := by
      ext x; simp only [A₂, B₂, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact le_or_gt u₂ (x ^ 2)
    have hsum : normalProb σ A₂ + normalProb σ B₂ = 1 := by
      rw [← (normalProb σ).union_disjoint hmA₂ hmB₂ hdisj, hunion, (normalProb σ).univ]
    rw [hPA₂] at hsum
    have hntB : normalProb σ B₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((normalProb σ).le_one hmB₂)
    have htr : α + (normalProb σ B₂).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hntB, ENNReal.toReal_ofReal hα0.le] at h1
      simpa using h1
    rw [← ENNReal.ofReal_toReal hntB]; congr 1; linarith
  have hPE₂ : noiseProb 2 σ E₂ = ENNReal.ofReal (α ^ 2) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun _ => hmA₂), Fin.prod_univ_two, hPA₂,
      ← ENNReal.ofReal_mul hα0.le, sq]
  have hPE₁a : noiseProb 2 σ E₁a = ENNReal.ofReal ((α / 2) * (1 - α)) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => by split_ifs; exact hmA₁; exact hmB₂),
      Fin.prod_univ_two, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), hPA₁, hPB₂,
      ← ENNReal.ofReal_mul hq1_0.le]
  have hPE₁b : noiseProb 2 σ E₁b = ENNReal.ofReal ((1 - α) * (α / 2)) := by
    rw [noiseProb, finPiProb_univ_pi _ _ (fun i => by split_ifs; exact hmB₂; exact hmA₁),
      Fin.prod_univ_two, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), hPA₁, hPB₂,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - α)]
  -- Exact pointwise characterization of `bhCutoff M mode (observedSignal M ε)`
  have hcut_char : ∀ ε : Fin 2 → ℝ,
      (bhCutoff M mode (observedSignal M ε) = 2 ↔ ε ∈ E₂) ∧
      (bhCutoff M mode (observedSignal M ε) = 1 ↔ ε ∈ E₁a ∨ ε ∈ E₁b) ∧
      (bhCutoff M mode (observedSignal M ε) ≤ 2) := by
    intro ε
    set y := observedSignal M ε
    set s := scoreMap M.U M.hdn y
    set L := greedyPeaksList 1 M.hd s
    have hlen : L.length = 2 := hL_len ε
    have hnodup : L.Nodup := greedyPeaksList_nodup 1 M.hd s
    have h01_ne : L[0]'(by omega) ≠ L[1]'(by omega) := by
      intro h
      have hfin := List.nodup_iff_injective_getElem.mp hnodup (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hlen' : (greedyPeaksList 1 M.hd s).length = 2 := hlen
    have hanti : s (L[1]'(by omega)) ≤ s (L[0]'(by omega)) :=
      greedyPeaksList_antitone 1 M.hd s (by omega : 0 < (greedyPeaksList 1 M.hd s).length)
        (by omega : 1 < (greedyPeaksList 1 M.hd s).length) (by omega)
    have hpair : (L[0]'(by omega) = 0 ∧ L[1]'(by omega) = 1) ∨ (L[0]'(by omega) = 1 ∧ L[1]'(by omega) = 0) := by
      have h0lt : 0 < L.length := by omega
      have h1lt : 1 < L.length := by omega
      have h0 : (L[0]'h0lt).1 < 2 := (L[0]'h0lt).2
      have h1 : (L[1]'h1lt).1 < 2 := (L[1]'h1lt).2
      have hne : (L[0]'h0lt).1 ≠ (L[1]'h1lt).1 := fun h => h01_ne (Fin.ext h)
      have hcases : (L[0]'h0lt).1 = 0 ∨ (L[0]'h0lt).1 = 1 := by omega
      rcases hcases with ha | ha
      · left; exact ⟨Fin.ext (by change (L[0]'h0lt).1 = 0; omega), Fin.ext (by change (L[1]'h1lt).1 = 1; omega)⟩
      · right; exact ⟨Fin.ext (by change (L[0]'h0lt).1 = 1; omega), Fin.ext (by change (L[1]'h1lt).1 = 0; omega)⟩
    have hmax_s : s (L[0]'(by omega)) = max ((ε 0) ^ 2) ((ε 1) ^ 2) := by
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [s, y] at hanti ⊢; rw [h0, hscore]; rw [h0, h1, hscore, hscore] at hanti; exact (max_eq_left hanti).symm
      · dsimp only [s, y] at hanti ⊢; rw [h0, hscore]; rw [h0, h1, hscore, hscore] at hanti; exact (max_eq_right hanti).symm
    have hmin_s : s (L[1]'(by omega)) = min ((ε 0) ^ 2) ((ε 1) ^ 2) := by
      rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · dsimp only [s, y] at hanti ⊢; rw [h1, hscore]; rw [h0, h1, hscore, hscore] at hanti; exact (min_eq_right hanti).symm
      · dsimp only [s, y] at hanti ⊢; rw [h1, hscore]; rw [h0, h1, hscore, hscore] at hanti; exact (min_eq_left hanti).symm
    have hle2 : bhCutoff M mode y ≤ 2 := (bhCutoff_le_blockCount M mode y).trans (by rw [hMn2])
    have h2_iff : bhCutoff M mode y = 2 ↔ ε ∈ E₂ := by
      have hcond2 : nullPValue mode M.U M.hr M.hd M.σ (s (L[1]'(by omega))) ≤
          ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) ↔ ε ∈ E₂ := by
        have hqeq : ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) = α := by rw [hMn2]; change (2 : ℝ) * α / 2 = α; ring
        have hs1_nn : (0 : ℝ) ≤ s (L[1]'(by omega)) := l2NormSq_nonneg _
        rw [hqeq, ← nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hα0 hα1.le hs1_nn,
          hmin_s, le_min_iff]
        change (u₂ ≤ (ε 0) ^ 2 ∧ u₂ ≤ (ε 1) ^ 2) ↔ ∀ i : Fin 2, i ∈ Set.univ → u₂ ≤ (ε i) ^ 2
        exact ⟨fun ⟨h0, h1⟩ i _ => by fin_cases i; exact h0; exact h1,
               fun h => ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _)⟩⟩
      constructor
      · intro heq
        have hspec := bhCutoff_spec_pos M mode y (by omega : 1 ≤ bhCutoff M mode y)
        have hspec2 : nullPValue mode M.U M.hr M.hd M.σ (s (L[1]'(by omega))) ≤
            ((2 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) := by
          simpa [heq] using hspec
        exact hcond2.mp hspec2
      · intro hE₂
        exact le_antisymm hle2 (bhCutoff_ge_of_mem M mode y (by omega) (by rw [hL_len]) (hcond2.mpr hE₂))
    have h1_iff : bhCutoff M mode y = 1 ↔ ε ∈ E₁a ∨ ε ∈ E₁b := by
      have hcond1 : nullPValue mode M.U M.hr M.hd M.σ (s (L[0]'(by omega))) ≤
          ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) ↔ u₁ ≤ (ε 0) ^ 2 ∨ u₁ ≤ (ε 1) ^ 2 := by
        have hqeq : ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) = α / 2 := by
          rw [hMn2]; push_cast; change (1 : ℝ) * α / 2 = α / 2; ring
        have hs0_nn : (0 : ℝ) ≤ s (L[0]'(by omega)) := l2NormSq_nonneg _
        rw [hqeq, ← nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq1_0 hq1_1 hs0_nn,
          hmax_s, le_max_iff]
      constructor
      · intro heq
        have hnot2 : ε ∉ E₂ := fun h => by have := h2_iff.mpr h; omega
        have hspec := bhCutoff_spec_pos M mode y (by omega : 1 ≤ bhCutoff M mode y)
        have hspec1 : nullPValue mode M.U M.hr M.hd M.σ (s (L[0]'(by omega))) ≤
            ((1 : ℕ) : ℝ) * M.α / (blockCount 2 1 : ℝ) := by
          simpa [heq] using hspec
        have hmax := hcond1.mp hspec1
        have hlt2 : (ε 0) ^ 2 < u₂ ∨ (ε 1) ^ 2 < u₂ := by
          by_contra h; push_neg at h
          exact hnot2 (fun i _ => by fin_cases i; exact h.1; exact h.2)
        rcases hmax with h0 | h1
        · left; intro i _; fin_cases i
          · simp [A₁, h0]
          · change (ε 1) ^ 2 < u₂
            rcases hlt2 with ha | hb; linarith; exact hb
        · right; intro i _; fin_cases i
          · change (ε 0) ^ 2 < u₂
            rcases hlt2 with ha | hb; exact ha; linarith
          · simp [A₁, h1]
      · intro h1ab
        have hnot2 : bhCutoff M mode y ≠ 2 := by
          intro h2
          have hmem2 := h2_iff.mp h2
          rcases h1ab with ha | hb
          · have hlt : (ε 1) ^ 2 < u₂ := by simpa [B₂] using ha 1 (Set.mem_univ _)
            have hge : u₂ ≤ (ε 1) ^ 2 := by simpa [A₂] using hmem2 1 (Set.mem_univ _)
            linarith
          · have hlt : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
            have hge : u₂ ≤ (ε 0) ^ 2 := by simpa [A₂] using hmem2 0 (Set.mem_univ _)
            linarith
        have hge1 : 1 ≤ bhCutoff M mode y := by
          refine bhCutoff_ge_of_mem M mode y le_rfl (by rw [hL_len]; omega) (hcond1.mpr ?_)
          rcases h1ab with ha | hb
          · left; simpa [A₁] using ha 0 (Set.mem_univ _)
          · right; simpa [A₁] using hb 1 (Set.mem_univ _)
        omega
    exact ⟨h2_iff, h1_iff, hle2⟩
  -- Pointwise identities for `V = R` and `max(R, 1) = 1 + 1_{E₂}`
  have hV_eq_R : ∀ ε : Fin 2 → ℝ, detV M (bhDetect M mode (observedSignal M ε)) =
      bhCutoff M mode (observedSignal M ε) := fun ε => by
    rw [← bhDetect_card M mode (observedSignal M ε)]
    unfold detV detR
    have hT0 : trueSet M = ∅ := by ext t; simp [trueSet]
    rw [hT0, Finset.sdiff_empty]
  have hdisj_1a_1b : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₁a ∧ ε ∈ E₁b) := by
    intro ε ⟨ha, hb⟩
    have h1 : u₁ ≤ (ε 0) ^ 2 := by simpa [A₁] using ha 0 (Set.mem_univ _)
    have h2 : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
    linarith
  have hdisj_2_1a : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₂ ∧ ε ∈ E₁a) := by
    intro ε ⟨h2, ha⟩
    have h1 : u₂ ≤ (ε 1) ^ 2 := by simpa [A₂] using h2 1 (Set.mem_univ _)
    have hlt : (ε 1) ^ 2 < u₂ := by simpa [B₂] using ha 1 (Set.mem_univ _)
    linarith
  have hdisj_2_1b : ∀ ε : Fin 2 → ℝ, ¬ (ε ∈ E₂ ∧ ε ∈ E₁b) := by
    intro ε ⟨h2, hb⟩
    have h1 : u₂ ≤ (ε 0) ^ 2 := by simpa [A₂] using h2 0 (Set.mem_univ _)
    have hlt : (ε 0) ^ 2 < u₂ := by simpa [B₂] using hb 0 (Set.mem_univ _)
    linarith
  have hV_pt : ∀ ε : Fin 2 → ℝ,
      (detV M (bhDetect M mode (observedSignal M ε)) : ℝ) =
        2 * (if ε ∈ E₂ then (1 : ℝ) else 0) +
          ((if ε ∈ E₁a then (1 : ℝ) else 0) + (if ε ∈ E₁b then (1 : ℝ) else 0)) := by
    intro ε
    rw [hV_eq_R]
    obtain ⟨h2, h1, hle2⟩ := hcut_char ε
    rcases (by omega : bhCutoff M mode (observedSignal M ε) = 0 ∨
        bhCutoff M mode (observedSignal M ε) = 1 ∨ bhCutoff M mode (observedSignal M ε) = 2) with h0 | h1e | h2e
    · rw [h0]
      have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      have hn1 : ¬ (ε ∈ E₁a ∨ ε ∈ E₁b) := fun h => by have := h1.mpr h; omega
      push_neg at hn1; simp [hn2, hn1.1, hn1.2]
    · rw [h1e]
      have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      rcases h1.mp h1e with ha | hb
      · have hnb : ε ∉ E₁b := fun h => hdisj_1a_1b ε ⟨ha, h⟩
        simp [hn2, ha, hnb]
      · have hna : ε ∉ E₁a := fun h => hdisj_1a_1b ε ⟨h, hb⟩
        simp [hn2, hna, hb]
    · rw [h2e]
      have hm2 : ε ∈ E₂ := h2.mp h2e
      have hna : ε ∉ E₁a := fun h => hdisj_2_1a ε ⟨hm2, h⟩
      have hnb : ε ∉ E₁b := fun h => hdisj_2_1b ε ⟨hm2, h⟩
      simp [hm2, hna, hnb]
  have hR_pt : ∀ ε : Fin 2 → ℝ,
      (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ) =
        1 + (if ε ∈ E₂ then (1 : ℝ) else 0) := by
    intro ε
    rw [bhDetect_card]
    obtain ⟨h2, _, hle2⟩ := hcut_char ε
    rcases (by omega : bhCutoff M mode (observedSignal M ε) = 0 ∨
        bhCutoff M mode (observedSignal M ε) = 1 ∨ bhCutoff M mode (observedSignal M ε) = 2) with h0 | h1e | h2e
    · rw [h0]; have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      simp [hn2]
    · rw [h1e]; have hn2 : ε ∉ E₂ := fun h => by have := h2.mpr h; omega
      simp [hn2]
    · rw [h2e]; have hm2 : ε ∈ E₂ := h2.mp h2e
      simp [hm2]; norm_num
  -- Compute `E[V] = α + α²` and `E[max(R, 1)] = 1 + α²`
  have hm_i2 : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₂ then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₂ measurable_const
  have hm_i1a : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₁a then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₁a measurable_const
  have hm_i1b : Measurable (fun ε : Fin 2 → ℝ => if ε ∈ E₁b then (1 : ℝ) else 0) :=
    measurable_ite_real hmE₁b measurable_const
  have hEV : (nnIntegral (noiseProb 2 σ) fun ε =>
      ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal = α + α ^ 2 := by
    simp_rw [hV_pt]
    rw [nnIntegral_add_ofReal (noiseProb 2 σ) (measurable_const_mul_real 2 hm_i2)
        (measurable_add_real hm_i1a hm_i1b) (M := 2) (by norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal (noiseProb 2 σ) (by norm_num) hm_i2 zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_add_ofReal (noiseProb 2 σ) hm_i1a hm_i1b (M := 1) zero_le_one
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num)
        (fun ε => by split_ifs <;> norm_num) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₂,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₁a,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₁b,
      hPE₂, hPE₁a, hPE₁b,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg hq1_0.le (by linarith)) (mul_nonneg (by linarith) hq1_0.le),
      ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
      ENNReal.toReal_ofReal (by nlinarith)]
    ring
  have hER : (nnIntegral (noiseProb 2 σ) fun ε =>
      ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal = 1 + α ^ 2 := by
    simp_rw [hR_pt]
    rw [nnIntegral_add_ofReal (noiseProb 2 σ) measurable_const hm_i2 (M := 1) zero_le_one
        (fun _ => zero_le_one) (fun ε => by split_ifs <;> norm_num)
        (fun _ => le_rfl) (fun ε => by split_ifs <;> norm_num),
      nnIntegral_const_ofReal _ zero_le_one,
      nnIntegral_ofReal_ite_one (noiseProb 2 σ) hmE₂,
      hPE₂, ← ENNReal.ofReal_add zero_le_one (sq_nonneg α),
      ENNReal.toReal_ofReal (by nlinarith)]
  have hmfdr_eq : bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) := by
    unfold bhMFDR
    change (nnIntegral (noiseProb 2 σ) fun ε =>
        ENNReal.ofReal (detV M (bhDetect M mode (observedSignal M ε)) : ℝ)).toReal /
      (nnIntegral (noiseProb 2 σ) fun ε =>
        ENNReal.ofReal (max (detR (bhDetect M mode (observedSignal M ε))) 1 : ℝ)).toReal = _
    rw [hEV, hER]
  refine ⟨hmfdr_eq, ?_⟩
  rw [hmfdr_eq, lt_div_iff₀ (by nlinarith : 0 < 1 + α ^ 2)]
  nlinarith [sq_pos_of_pos hα0]

/-! ### Theorem 3(c)(2): Two-Object Bridge Obstruction (`γ₁ = 1/2 < 1` but `γ(U, 2) = 1`) -/

/-- The `d = 2, r = 1` constant-vector subspace `U = (1/√2, 1/√2)ᵀ`. -/
noncomputable def bridgeU : Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ _ => 1 / Real.sqrt 2

lemma bridgeU_orthonormal : bridgeU.transpose * bridgeU = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, bridgeU, Fin.sum_univ_two]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  nlinarith

lemma bridgeU_singleShiftIncoherence : singleShiftIncoherence bridgeU = 1 / 2 := by
  unfold singleShiftIncoherence
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [dif_pos ⟨1, by rw [hIco]; simp⟩]
  simp only [hIco, Finset.sup'_singleton, opNorm_fin1]
  have hval : (bridgeU.transpose * shiftMatrix 2 1 * bridgeU) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bridgeU, shiftMatrix, Fin.sum_univ_two]
    norm_num
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith
  rw [hval, abs_of_pos (by norm_num)]

lemma bridgeU_shiftIncoherence_two : shiftIncoherence bridgeU 2 = 1 := by
  unfold shiftIncoherence
  have htwo : twoShiftSet 2 2 = {(1, 1)} := by decide
  rw [bridgeU_singleShiftIncoherence, dif_pos ⟨(1, 1), by rw [htwo]; simp⟩]
  simp only [htwo, Finset.sup'_singleton, opNorm_fin1]
  have hval : (bridgeU.transpose * shiftMatrix 2 1 * bridgeU) 0 0 = 1 / 2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bridgeU, shiftMatrix, Fin.sum_univ_two]
    norm_num
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith
  rw [hval, abs_of_pos (by norm_num)]; norm_num

/-- Theorem 3(c)(2): At `d = 2, r = 1, U = (1/√2, 1/√2)ᵀ`, we have `singleShiftIncoherence U = 1/2 < 1`
yet `shiftIncoherence U 2 = 1`. With two objects of amplitude `μ > 0` at separation `s_min = d = 2`
(`τ₁ = 0, τ₂ = 2` inside `n = 4`), with probability at least `1/4 - 4 exp(-μ² / (16 σ²)) → 1/4`,
greedy peak extraction returns ONLY the single false bridge index `[1]` with score `> (μ / 2)²`,
simultaneously erasing BOTH true locations `{0, 2}` and producing a false positive for every threshold
`u ≤ (μ / 2)²`. -/
theorem two_object_bridge_obstruction {σ μ u : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (hu : u ≤ (μ / 2) ^ 2) :
    let x : Fin 4 → ℝ := fun _ => μ / Real.sqrt 2
    singleShiftIncoherence bridgeU = 1 / 2 ∧
    shiftIncoherence bridgeU 2 = 1 ∧
    ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤
      noiseProb 4 σ {ε : Fin 4 → ℝ |
        greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
        u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩} := by
  intro x
  refine ⟨bridgeU_singleShiftIncoherence, bridgeU_shiftIncoherence_two, ?_⟩
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Orthonormal `4 × 2` contrast matrix `Q` giving `((ε₂ - ε₀)/√2, (ε₁ - ε₃)/√2)`
  let Q : Matrix (Fin 4) (Fin 2) ℝ := fun i j =>
    match i.1, j.1 with
    | 0, 0 => -(1 / Real.sqrt 2)
    | 2, 0 => 1 / Real.sqrt 2
    | 1, 1 => 1 / Real.sqrt 2
    | 3, 1 => -(1 / Real.sqrt 2)
    | _, _ => 0
  have hQ : Q.transpose * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Q, Matrix.one_apply] <;>
      norm_num <;>
      (field_simp [ne_of_gt hsq2_pos]; try nlinarith)
  set A : Set (Fin 4 → ℝ) := {ε | ε 0 < ε 2 ∧ ε 3 < ε 1}
  set c_bd : ℝ := μ / (2 * Real.sqrt 2)
  have hc_pos : 0 < c_bd := div_pos hμ (mul_pos (by norm_num) hsq2_pos)
  set B : Set (Fin 4 → ℝ) := ⋂ k : Fin 4, {ε | |ε k| < c_bd}
  have hpreA : A = (fun ε => Q.transpose.mulVec ε) ⁻¹' Set.univ.pi (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) := by
    ext ε
    simp only [A, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    have hQ0 : -(1 / Real.sqrt 2) * ε 0 + 0 * ε 1 + 1 / Real.sqrt 2 * ε 2 + 0 * ε 3 = (ε 2 - ε 0) / Real.sqrt 2 := by ring
    have hQ1 : 0 * ε 0 + 1 / Real.sqrt 2 * ε 1 + 0 * ε 2 + -(1 / Real.sqrt 2) * ε 3 = (ε 1 - ε 3) / Real.sqrt 2 := by ring
    constructor
    · intro ⟨h02, h31⟩ j
      fin_cases j
      · change -(1 / Real.sqrt 2) * ε 0 + 0 * ε 1 + 1 / Real.sqrt 2 * ε 2 + 0 * ε 3 > 0
        rw [hQ0]; exact div_pos (by linarith) hsq2_pos
      · change 0 * ε 0 + 1 / Real.sqrt 2 * ε 1 + 0 * ε 2 + -(1 / Real.sqrt 2) * ε 3 > 0
        rw [hQ1]; exact div_pos (by linarith) hsq2_pos
    · intro h
      have h0 : 0 < (ε 2 - ε 0) / Real.sqrt 2 := by
        rw [← hQ0]; exact h 0
      have h1 : 0 < (ε 1 - ε 3) / Real.sqrt 2 := by
        rw [← hQ1]; exact h 1
      exact ⟨by linarith [(div_pos_iff_of_pos_right hsq2_pos).mp h0],
             by linarith [(div_pos_iff_of_pos_right hsq2_pos).mp h1]⟩
  have hmA : MeasurableSet A := by
    rw [hpreA]
    exact measurable_mulVec Q.transpose (MeasurableSet.univ_pi fun _ => measurableSet_Ioi_real 0)
  have hmB : MeasurableSet B := MeasurableSet.iInter fun k =>
    (measurable_of_continuous_fin_real (continuous_apply k).abs) (measurableSet_Iio_real c_bd)
  -- Exact probability `P(A) = 1/4`
  have hPA : noiseProb 4 σ A = ENNReal.ofReal (1 / 4) := by
    rw [hpreA, noiseProb_orthonormal_proj σ Q hQ (MeasurableSet.univ_pi fun _ => measurableSet_Ioi_real 0),
      noiseProb, finPiProb_univ_pi _ _ (fun _ => measurableSet_Ioi_real 0), Fin.prod_univ_two]
    have hhalf : normalProb σ (Set.Ioi (0 : ℝ)) = 2⁻¹ := by
      change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioi 0) = 2⁻¹
      have hpr : (fun z : ℝ => σ * z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
        ext z; simp only [Set.mem_preimage, Set.mem_Ioi]; exact mul_pos_iff_of_pos_left hσ
      rw [hpr, stdNormalProb_Ioi_eq_Ici 0, stdNormalProb_Ici_zero]
    rw [hhalf]
    have hof2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hof2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  -- Bound `P(Bᶜ) ≤ 4 exp(-μ² / (16 σ²))`
  have hPBc : noiseProb 4 σ Bᶜ ≤ ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) := by
    have hBc : Bᶜ = ⋃ k ∈ (Finset.univ : Finset (Fin 4)), {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} := by
      ext ε; simp only [B, Set.mem_compl_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_iUnion,
        Finset.mem_univ, exists_true_left, not_forall, not_lt]
    have hmk : ∀ k : Fin 4, MeasurableSet {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} := fun k =>
      (measurable_of_continuous_fin_real (continuous_apply k).abs) (measurableSet_Ici_real c_bd)
    rw [hBc]
    calc noiseProb 4 σ (⋃ k ∈ (Finset.univ : Finset (Fin 4)), {ε | c_bd ≤ |ε k|})
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)), noiseProb 4 σ {ε | c_bd ≤ |ε k|} :=
          (noiseProb 4 σ).biUnion_finset_le Finset.univ _ fun k _ => hmk k
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 4)), ENNReal.ofReal (expReal (-(c_bd ^ 2) / (2 * σ ^ 2))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpi : {ε : Fin 4 → ℝ | c_bd ≤ |ε k|} =
              Set.univ.pi fun j : Fin 4 => if j = k then {v : ℝ | c_bd ≤ |v|} else Set.univ := by
            ext ε; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
            exact ⟨fun h j => by split_ifs with hjk; exact hjk ▸ h; trivial,
                   fun h => by have := h k; simpa using this⟩
          have hma : MeasurableSet {v : ℝ | c_bd ≤ |v|} :=
            (measurable_of_continuous_borel continuous_abs) (measurableSet_Ici_real c_bd)
          rw [hpi, noiseProb, finPiProb_univ_pi _ _ (fun j => by split_ifs; exact hma; exact MeasurableSet.univ)]
          rw [Finset.prod_eq_single k (fun j _ hne => by rw [if_neg hne, (normalProb σ).univ])
            (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
          exact normalProb_abs_ge_le hσ hc_pos.le
      _ = ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) := by
          have hexp_eq : -(c_bd ^ 2) / (2 * σ ^ 2) = -μ ^ 2 / (16 * σ ^ 2) := by
            dsimp only [c_bd]; rw [div_pow, mul_pow, hsq2_sq]; field_simp [ne_of_gt hσ]; ring
          rw [hexp_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  -- Deterministic implication on `A ∩ B`
  set E_target : Set (Fin 4 → ℝ) := {ε : Fin 4 → ℝ |
    greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
    u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩}
  have hsub : A ∩ B ⊆ E_target := by
    intro ε ⟨⟨h02, h31⟩, hB⟩
    have hk : ∀ k : Fin 4, |ε k| < c_bd := fun k => Set.mem_iInter.mp hB k
    set s := scoreMap bridgeU (by omega) (x + ε)
    have hz : ∀ t : Fin 3,
        projectedVec bridgeU (by omega) t (x + ε) 0 =
          μ + (ε ⟨t.1, by omega⟩ + ε ⟨t.1 + 1, by omega⟩) / Real.sqrt 2 := by
      intro t
      unfold projectedVec windowExtract
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bridgeU, Pi.add_apply, x, Fin.sum_univ_two]
      have h0 : (⟨t.1 + (0 : Fin 2).1, by omega⟩ : Fin 4) = ⟨t.1, by omega⟩ := Fin.ext (by simp)
      have h1 : (⟨t.1 + (1 : Fin 2).1, by omega⟩ : Fin 4) = ⟨t.1 + 1, by omega⟩ := Fin.ext (by simp)
      rw [h0, h1]
      field_simp [ne_of_gt hsq2_pos]
      nlinarith
    have hs_eq : ∀ t : Fin 3, s t = (μ + (ε ⟨t.1, by omega⟩ + ε ⟨t.1 + 1, by omega⟩) / Real.sqrt 2) ^ 2 := fun t => by
      unfold s scoreMap l2NormSq; rw [Fin.sum_univ_one, hz t]
    have hbd_pair : ∀ i j : Fin 4, -(μ / 2) < (ε i + ε j) / Real.sqrt 2 := by
      intro i j
      have hi := (abs_lt.mp (hk i)).1; have hj := (abs_lt.mp (hk j)).1
      have hsum : -2 * c_bd < ε i + ε j := by linarith
      have hdiv : (-2 * c_bd) / Real.sqrt 2 < (ε i + ε j) / Real.sqrt 2 := div_lt_div_of_pos_right hsum hsq2_pos
      have hsimp : (-2 * c_bd) / Real.sqrt 2 = -(μ / 2) := by
        dsimp only [c_bd]; field_simp [ne_of_gt hsq2_pos]; nlinarith
      linarith
    have hz0_pos : 0 < μ + (ε 0 + ε 1) / Real.sqrt 2 := by linarith [hbd_pair 0 1]
    have hz1_ge : μ / 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by linarith [hbd_pair 1 2]
    have hz2_pos : 0 < μ + (ε 2 + ε 3) / Real.sqrt 2 := by linarith [hbd_pair 2 3]
    have hz1_gt0 : μ + (ε 0 + ε 1) / Real.sqrt 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by
      have : 0 < (ε 2 - ε 0) / Real.sqrt 2 := div_pos (by linarith) hsq2_pos
      have heq : (ε 1 + ε 2) / Real.sqrt 2 - (ε 0 + ε 1) / Real.sqrt 2 = (ε 2 - ε 0) / Real.sqrt 2 := by ring
      linarith
    have hz1_gt2 : μ + (ε 2 + ε 3) / Real.sqrt 2 < μ + (ε 1 + ε 2) / Real.sqrt 2 := by
      have : 0 < (ε 1 - ε 3) / Real.sqrt 2 := div_pos (by linarith) hsq2_pos
      have heq : (ε 1 + ε 2) / Real.sqrt 2 - (ε 2 + ε 3) / Real.sqrt 2 = (ε 1 - ε 3) / Real.sqrt 2 := by ring
      linarith
    have hs0_val : s ⟨0, by omega⟩ = (μ + (ε 0 + ε 1) / Real.sqrt 2) ^ 2 := hs_eq ⟨0, by omega⟩
    have hs1_val : s ⟨1, by omega⟩ = (μ + (ε 1 + ε 2) / Real.sqrt 2) ^ 2 := hs_eq ⟨1, by omega⟩
    have hs2_val : s ⟨2, by omega⟩ = (μ + (ε 2 + ε 3) / Real.sqrt 2) ^ 2 := hs_eq ⟨2, by omega⟩
    have hs1_gt : ∀ t : Fin 3, t ≠ ⟨1, by omega⟩ → s t < s ⟨1, by omega⟩ := by
      intro t ht
      fin_cases t
      · change s ⟨0, by omega⟩ < s ⟨1, by omega⟩; rw [hs0_val, hs1_val]; nlinarith
      · exact absurd rfl ht
      · change s ⟨2, by omega⟩ < s ⟨1, by omega⟩; rw [hs2_val, hs1_val]; nlinarith
    have harg : argmaxFin s Finset.univ ⟨⟨1, by omega⟩, Finset.mem_univ _⟩ = ⟨1, by omega⟩ := by
      by_contra hne
      have hge := argmaxFin_ge s Finset.univ ⟨⟨1, by omega⟩, Finset.mem_univ _⟩ (Finset.mem_univ ⟨1, by omega⟩)
      exact not_lt_of_ge hge (hs1_gt _ hne)
    have herase : eraseNbhd 2 (Finset.univ : Finset (Fin 3)) ⟨1, by omega⟩ = ∅ := by
      ext t; simp only [eraseNbhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases t <;> decide
    have hL : greedyPeaksList 2 (by omega) s = [⟨1, by omega⟩] := by
      unfold greedyPeaksList
      rw [greedyPeaksAux, dif_pos ⟨⟨1, by omega⟩, Finset.mem_univ _⟩]
      dsimp only
      rw [harg, herase, greedyPeaksAux, dif_neg Finset.not_nonempty_empty]
    refine ⟨hL, ?_⟩
    change u ≤ s ⟨1, by omega⟩
    rw [hs1_val]
    nlinarith
  -- Measurability of `E_target` via finite-set characterization + probability lower bound
  have hmE_target : MeasurableSet E_target := by
    have hsc_c : ∀ t : Fin 3, Continuous (fun ε : Fin 4 → ℝ => scoreMap bridgeU (by omega) (x + ε) t) := fun t => by
      unfold scoreMap l2NormSq projectedVec windowExtract
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      refine continuous_finset_sum _ fun l _ => (Continuous.pow ?_ 2)
      exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_const.add (continuous_apply _))
    have hsc_m : ∀ t : Fin 3, Measurable (fun ε : Fin 4 → ℝ => scoreMap bridgeU (by omega) (x + ε) t) :=
      fun t => measurable_of_continuous_fin_real (hsc_c t)
    have hL_meas : ∀ L0 : List (Fin 3), MeasurableSet {ε : Fin 4 → ℝ |
        greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = L0} := by
      have haux : ∀ (Aset : Finset (Fin 3)) (L : List (Fin 3)),
          MeasurableSet {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = L} := by
        intro Aset
        induction hcard : Aset.card using Nat.strong_induction_on generalizing Aset with
        | h k ih =>
          intro L
          by_cases hAne : Aset.Nonempty
          · cases L with
            | nil =>
              have hemp : {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = []} = ∅ := by
                ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                rw [greedyPeaksAux, dif_pos hAne]; simp
              rw [hemp]; exact MeasurableSet.empty
            | cons t₀ tail =>
              have hsplit : {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = t₀ :: tail} =
                  {ε | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} ∩
                  {ε | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) (eraseNbhd 2 Aset t₀) = tail} := by
                ext ε; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
                rw [greedyPeaksAux, dif_pos hAne]
                simp only [List.cons.injEq]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [h1] at h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [h1]⟩⟩
              rw [hsplit]
              by_cases ht₀A : t₀ ∈ Aset
              · refine MeasurableSet.inter ?_ (ih _ (hcard ▸ eraseNbhd_card_lt (by omega) ht₀A) _ rfl tail)
                have harg_eq : {ε : Fin 4 → ℝ | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} =
                    ⋂ s ∈ Aset,
                      {ε | scoreMap bridgeU (by omega) (x + ε) s ≤ scoreMap bridgeU (by omega) (x + ε) t₀} ∩
                      (if s.1 < t₀.1 then {ε | scoreMap bridgeU (by omega) (x + ε) s < scoreMap bridgeU (by omega) (x + ε) t₀} else Set.univ) := by
                  ext ε
                  simp only [Set.mem_setOf_eq, argmaxFin_eq_iff _ Aset hAne t₀, ht₀A, true_and, Set.mem_iInter, Set.mem_inter_iff]
                  constructor
                  · intro ⟨h1, h2⟩ s hs
                    refine ⟨h1 s hs, ?_⟩
                    split_ifs with hlt
                    · exact h2 s hs hlt
                    · trivial
                  · intro h
                    refine ⟨fun s hs => (h s hs).1, fun s hs hlt => ?_⟩
                    have h2 := (h s hs).2; rwa [if_pos hlt] at h2
                rw [harg_eq]
                refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_ ?_
                · have : {ε : Fin 4 → ℝ | scoreMap bridgeU (by omega) (x + ε) s ≤ scoreMap bridgeU (by omega) (x + ε) t₀} =
                      (fun ε => scoreMap bridgeU (by omega) (x + ε) t₀ + -(scoreMap bridgeU (by omega) (x + ε) s)) ⁻¹' Set.Ici 0 := by
                    ext ε; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]; constructor <;> intro h <;> linarith
                  rw [this]; exact (measurable_add_real (hsc_m t₀) (measurable_neg_real (hsc_m s))) (measurableSet_Ici_real 0)
                · split_ifs
                  · have : {ε : Fin 4 → ℝ | scoreMap bridgeU (by omega) (x + ε) s < scoreMap bridgeU (by omega) (x + ε) t₀} =
                        (fun ε => scoreMap bridgeU (by omega) (x + ε) t₀ + -(scoreMap bridgeU (by omega) (x + ε) s)) ⁻¹' Set.Ioi 0 := by
                      ext ε; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
                    rw [this]; exact (measurable_add_real (hsc_m t₀) (measurable_neg_real (hsc_m s))) (measurableSet_Ioi_real 0)
                  · exact MeasurableSet.univ
              · have hemp : {ε : Fin 4 → ℝ | argmaxFin (scoreMap bridgeU (by omega) (x + ε)) Aset hAne = t₀} = ∅ := by
                  ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                  intro heq; exact ht₀A (heq ▸ argmaxFin_mem _ Aset hAne)
                rw [hemp, Set.empty_inter]; exact MeasurableSet.empty
          · cases L with
            | nil =>
              have huniv : {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = []} = Set.univ := by
                ext ε; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; rw [greedyPeaksAux, dif_neg hAne]
              rw [huniv]; exact MeasurableSet.univ
            | cons t₀ tail =>
              have hemp : {ε : Fin 4 → ℝ | greedyPeaksAux 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) Aset = t₀ :: tail} = ∅ := by
                ext ε; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rw [greedyPeaksAux, dif_neg hAne]; simp
              rw [hemp]; exact MeasurableSet.empty
      exact haux Finset.univ
    exact (hL_meas [⟨1, by omega⟩]).inter ((hsc_m ⟨1, by omega⟩) (measurableSet_Ici_real u))
  have hAB_ge : ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤ noiseProb 4 σ (A ∩ B) := by
    have hsplit : A = (A ∩ B) ∪ (A \ B) := by ext ε; by_cases h : ε ∈ B <;> simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff, h, and_true, and_false, not_true_eq_false, not_false_eq_true, or_false, false_or]
    have hdisj : Disjoint (A ∩ B) (A \ B) := by
      rw [Set.disjoint_left]; intro ε h1 h2; exact h2.2 h1.2
    have hsum : noiseProb 4 σ (A ∩ B) + noiseProb 4 σ (A \ B) = ENNReal.ofReal (1 / 4) := by
      rw [← (noiseProb 4 σ).union_disjoint (hmA.inter hmB) (hmA.diff hmB) hdisj, ← hsplit, hPA]
    have hdiff_le : noiseProb 4 σ (A \ B) ≤ ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) :=
      ((noiseProb 4 σ).mono (hmA.diff hmB) hmB.compl (fun _ h => h.2)).trans hPBc
    have hnt1 : noiseProb 4 σ (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 4 σ).le_one (hmA.inter hmB))
    have hnt2 : noiseProb 4 σ (A \ B) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 4 σ).le_one (hmA.diff hmB))
    have htr_sum : (noiseProb 4 σ (A ∩ B)).toReal + (noiseProb 4 σ (A \ B)).toReal = 1 / 4 := by
      have := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add hnt1 hnt2, ENNReal.toReal_ofReal (by norm_num)] at this; exact this
    have htr_diff : (noiseProb 4 σ (A \ B)).toReal ≤ 4 * expReal (-μ ^ 2 / (16 * σ ^ 2)) := by
      calc (noiseProb 4 σ (A \ B)).toReal
          ≤ (ENNReal.ofReal (4 * expReal (-μ ^ 2 / (16 * σ ^ 2)))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_le
        _ = 4 * expReal (-μ ^ 2 / (16 * σ ^ 2)) :=
            ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (expReal_pos _).le)
    rw [← ENNReal.ofReal_toReal hnt1]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hAB_ge.trans ((noiseProb 4 σ).mono (hmA.inter hmB) hmE_target hsub)

/-! ### Theorem 3(a)(2): Concrete Pure-Rational Bonferroni FWER `> 0.05` Witness (Modes A & B) -/

/-- Helper: `expReal (-t) ≥ (1 - t / 8) ^ 8` whenever `0 ≤ t ≤ 8`. -/
lemma expReal_neg_ge_pow8 {t : ℝ} (ht : t ≤ 8) : (1 - t / 8) ^ 8 ≤ expReal (-t) := by
  have h1 : 1 - t / 8 ≤ expReal (-(t / 8)) := by
    have := one_add_le_expReal (-(t / 8)); linarith
  have hnn : 0 ≤ 1 - t / 8 := by linarith
  have hpow : (1 - t / 8) ^ 8 ≤ (expReal (-(t / 8))) ^ 8 := pow_le_pow_left₀ hnn h1 8
  have hexp8 : (expReal (-(t / 8))) ^ 8 = expReal (-t) := by
    have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
      intro m a; induction m with
      | zero => simp [expReal_zero]
      | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
    rw [hnp]; congr 1; ring
  rwa [hexp8] at hpow

/-- Helper: two-piece upper bound on `nnIntegral unif01` using `[0, 1/2)` and `[1/2, 1)`. -/
lemma nnIntegral_unif01_two_piece_le {f : ℝ → ℝ} (hf : Measurable f)
    (_hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), f u ≤ c₁)
    (h₂ : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) 1, f u ≤ c₂) :
    nnIntegral unif01 (fun u => ENNReal.ofReal (f u)) ≤ ENNReal.ofReal (c₁ / 2 + c₂ / 2) := by
  set S₁ : Set ℝ := Set.Ioo 0 (1 / 2)
  set S₂ : Set ℝ := Set.Ioo (1 / 2) 1
  set N : Set ℝ := ({0} : Set ℝ) ∪ {1 / 2} ∪ (Set.Ico (0 : ℝ) 1)ᶜ
  have hm1 : MeasurableSet S₁ := measurableSet_Ioo_real 0 (1 / 2)
  have hm2 : MeasurableSet S₂ := measurableSet_Ioo_real (1 / 2) 1
  have hmIco : MeasurableSet (Set.Ico (0 : ℝ) 1) :=
    (measurableSet_Ici_real (0 : ℝ)).inter (measurableSet_Iio_real (1 : ℝ))
  have hmN : MeasurableSet N :=
    ((measurableSet_singleton_real 0).union (measurableSet_singleton_real (1 / 2))).union hmIco.compl
  have hN0 : unif01 N = 0 := by
    have hu : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → unif01 (A ∪ B) ≤ unif01 A + unif01 B := by
      intro A B hA hB
      have hsp : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
      rw [hsp, unif01.union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right]
      gcongr; exact unif01.mono (hB.diff hA) hB Set.diff_subset
    have hle : unif01 N ≤ unif01 {0} + unif01 {1 / 2} + unif01 (Set.Ico (0 : ℝ) 1)ᶜ := by
      refine (hu _ _ ((measurableSet_singleton_real 0).union (measurableSet_singleton_real (1 / 2))) hmIco.compl).trans ?_
      gcongr
      exact hu _ _ (measurableSet_singleton_real 0) (measurableSet_singleton_real (1 / 2))
    rw [unif01_singleton 0, unif01_singleton (1 / 2), unif01_Ico01_compl] at hle
    exact le_antisymm (by simpa using hle) (zero_le _)
  have hpt : ∀ u : ℝ, f u ≤ c₁ * (if u ∈ S₁ then (1 : ℝ) else 0) +
      (c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0)) := by
    intro u
    by_cases h1 : u ∈ S₁
    · have h2 : u ∉ S₂ := fun h => by linarith [h1.2, h.1]
      rw [if_pos h1, if_neg h2, mul_one, mul_zero, zero_add]
      have hnn : 0 ≤ (if u ∈ N then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith [h₁ u h1]
    · by_cases h2 : u ∈ S₂
      · rw [if_neg h1, if_pos h2, mul_zero, mul_one, zero_add]
        have hnn : 0 ≤ (if u ∈ N then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith [h₂ u h2]
      · have hN : u ∈ N := by
          by_cases h01 : u ∈ Set.Ico (0 : ℝ) 1
          · rcases lt_trichotomy u (1 / 2) with hlt | heq | hgt
            · rcases eq_or_lt_of_le h01.1 with rfl | h0lt
              · exact Or.inl (Or.inl rfl)
              · exact absurd ⟨h0lt, hlt⟩ h1
            · exact Or.inl (Or.inr heq)
            · exact absurd ⟨hgt, h01.2⟩ h2
          · exact Or.inr h01
        rw [if_neg h1, if_neg h2, if_pos hN, mul_zero, mul_zero, zero_add, zero_add]
        exact hf1 u
  have hi1 : Measurable (fun u => if u ∈ S₁ then (1 : ℝ) else 0) := measurable_ite_real hm1 measurable_const
  have hi2 : Measurable (fun u => if u ∈ S₂ then (1 : ℝ) else 0) := measurable_ite_real hm2 measurable_const
  have hiN : Measurable (fun u => if u ∈ N then (1 : ℝ) else 0) := measurable_ite_real hmN measurable_const
  have hM2 : Measurable (fun u => c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0)) :=
    measurable_add_real (measurable_const_mul_real c₂ hi2) hiN
  have hMrhs : Measurable (fun u => c₁ * (if u ∈ S₁ then (1 : ℝ) else 0) +
      (c₂ * (if u ∈ S₂ then (1 : ℝ) else 0) + (if u ∈ N then (1 : ℝ) else 0))) :=
    measurable_add_real (measurable_const_mul_real c₁ hi1) hM2
  have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal hf).1 (IsNNMeas.of_ofReal hf).2
    (IsNNMeas.of_ofReal hMrhs).1 (IsNNMeas.of_ofReal hMrhs).2 (fun u => ENNReal.ofReal_le_ofReal (hpt u))
  have hM_val : 0 ≤ max c₁ (c₂ + 1) := le_max_of_le_left hc₁
  rw [nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₁ hi1) hM2 (M := max c₁ (c₂ + 1)) hM_val
      (fun u => by split_ifs <;> linarith [hc₁])
      (fun u => by split_ifs <;> linarith [hc₂])
      (fun u => by split_ifs <;> linarith [le_max_left c₁ (c₂ + 1), le_max_right c₁ (c₂ + 1), hc₁, hc₂])
      (fun u => by split_ifs <;> linarith [le_max_left c₁ (c₂ + 1), le_max_right c₁ (c₂ + 1), hc₁, hc₂]),
    nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₂ hi2) hiN (M := max c₂ 1) (le_max_of_le_left hc₂)
      (fun u => by split_ifs <;> linarith [hc₂]) (fun u => by split_ifs <;> norm_num)
      (fun u => by split_ifs <;> linarith [le_max_left c₂ 1, le_max_right c₂ 1, hc₂])
      (fun u => by split_ifs <;> linarith [le_max_left c₂ 1, le_max_right c₂ 1, hc₂]),
    nnIntegral_const_mul_ofReal unif01 hc₁ hi1 zero_le_one (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
    nnIntegral_const_mul_ofReal unif01 hc₂ hi2 zero_le_one (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
    nnIntegral_ofReal_ite_one unif01 hm1, nnIntegral_ofReal_ite_one unif01 hm2,
    nnIntegral_ofReal_ite_one unif01 hmN, hN0, add_zero,
    unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
    unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
    ← ENNReal.ofReal_add (mul_nonneg hc₁ (by norm_num)) (mul_nonneg hc₂ (by norm_num))] at hmono
  refine hmono.trans (ENNReal.ofReal_le_ofReal ?_); linarith

/-- Elementary zero-calculus upper bound `gaussZ < 16 / 5`. -/
lemma gaussZ_lt_16_div_5 : gaussZ < ENNReal.ofReal (16 / 5) := by
  -- From `stdNormalProb (Set.Ici 0) = 2⁻¹`, `gaussZ = 2 * ∫_{x ≥ 0} exp(-x²/2) dx`
  set F : ℝ → ℝ≥0∞ := fun x => if x ∈ Set.Ici (0 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0
  have hhalf_eq : gaussZ = 2 * leb1Int F := by
    have h1 := stdNormalProb_apply (Set.Ici (0 : ℝ))
    rw [stdNormalProb_Ici_zero] at h1
    have h2 : (2 : ℝ≥0∞) * gaussZ * 2⁻¹ = 2 * gaussZ * (gaussZ⁻¹ * leb1Int F) := by
      rw [← h1]
    have hL : (2 : ℝ≥0∞) * gaussZ * 2⁻¹ = gaussZ := by
      rw [mul_comm (2 : ℝ≥0∞) gaussZ, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hR : (2 : ℝ≥0∞) * gaussZ * (gaussZ⁻¹ * leb1Int F) = 2 * leb1Int F := by
      rw [mul_assoc, ← mul_assoc gaussZ, ENNReal.mul_inv_cancel gaussZ_ne_zero gaussZ_ne_top, one_mul]
    rw [← hL, ← hR]; exact h2
  -- Unfold `leb1Int` over `ℤ`: negative `k` contribute `0`
  have hneg_zero : ∀ k : ℤ, k < 0 → nnIntegral unif01 (fun u => F (u + (k : ℝ))) = 0 := by
    intro k hk
    set C : Set ℝ := (Set.Ico (0 : ℝ) 1)ᶜ
    have hmC : MeasurableSet C :=
      ((measurableSet_Ici_real (0 : ℝ)).inter (measurableSet_Iio_real (1 : ℝ))).compl
    have hle : ∀ u : ℝ, F (u + (k : ℝ)) ≤ ENNReal.ofReal (if u ∈ C then (1 : ℝ) else 0) := by
      intro u
      by_cases hu : u ∈ C
      · rw [if_pos hu, ENNReal.ofReal_one]
        dsimp only [F]; split_ifs
        · calc ENNReal.ofReal (gaussKernel (u + (k : ℝ)))
              ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by
                unfold gaussKernel; rw [← expReal_zero]; exact expReal_mono (by nlinarith [sq_nonneg (u + (k : ℝ))]))
            _ = 1 := ENNReal.ofReal_one
        · exact zero_le_one
      · have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := by by_contra hnot; exact hu hnot
        have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have hlt : u + (k : ℝ) < 0 := by linarith [hu01.2]
        have hnot : u + (k : ℝ) ∉ Set.Ici (0 : ℝ) := not_le.mpr hlt
        dsimp only [F]; rw [if_neg hnot]; exact zero_le _
    have hmF : IsNNMeas (fun u => F (u + (k : ℝ))) := by
      have hre : (fun u => F (u + (k : ℝ))) = fun u => ENNReal.ofReal (if (0 : ℝ) ≤ u + (k : ℝ) then gaussKernel (u + (k : ℝ)) else 0) := by
        ext u; dsimp only [F]; by_cases h : (0 : ℝ) ≤ u + (k : ℝ) <;> simp [h]
      rw [hre]
      refine IsNNMeas.of_ofReal (measurable_ite_real ?_ (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const))))
      exact (measurable_of_continuous_borel (continuous_id.add continuous_const)) (measurableSet_Ici_real 0)
    have hmI : IsNNMeas (fun u => ENNReal.ofReal (if u ∈ C then (1 : ℝ) else 0)) :=
      IsNNMeas.of_ofReal (measurable_ite_real hmC measurable_const)
    have h0 := nnIntegral_mono unif01 hmF.1 hmF.2 hmI.1 hmI.2 hle
    rw [nnIntegral_ofReal_ite_one unif01 hmC, unif01_Ico01_compl] at h0
    exact le_antisymm h0 (zero_le _)
  have htsum_nat : leb1Int F = ∑' m : ℕ, nnIntegral unif01 (fun u => F (u + (m : ℝ))) := by
    rw [leb1Int_def]
    set g : ℤ → ℝ≥0∞ := fun k => nnIntegral unif01 (fun u => F (u + (k : ℝ)))
    have hg_nat : ∀ m : ℕ, g (m : ℤ) = nnIntegral unif01 (fun u => F (u + (m : ℝ))) := fun m => by simp [g]
    change (∑' k : ℤ, g k) = ∑' m : ℕ, g (m : ℤ)
    refine le_antisymm ?_ ?_
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hfilt : ∑ k ∈ s, g k = ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), g k := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k)]
        have h0 : ∑ k ∈ s.filter (fun k : ℤ => ¬ 0 ≤ k), g k = 0 :=
          Finset.sum_eq_zero fun k hk => hneg_zero k (by have := (Finset.mem_filter.mp hk).2; omega)
        rw [h0, add_zero]
      rw [hfilt]
      have hbij : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), g k =
          ∑ m ∈ (s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat, g (m : ℤ) := by
        symm
        rw [Finset.sum_image fun a ha b hb hab => by
          have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2; omega]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 := (Finset.mem_filter.mp hk).2
        congr 1; omega
      rw [hbij]
      exact ENNReal.sum_le_tsum ((s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat)
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hbij : ∑ m ∈ s, g (m : ℤ) = ∑ k ∈ s.image Int.ofNat, g k := by
        rw [Finset.sum_image fun a _ b _ hab => Int.ofNat.inj hab]
        rfl
      rw [hbij]
      exact ENNReal.sum_le_tsum (s.image Int.ofNat)
  -- Reusable bound `nnIntegral F(u + m) ≤ nnIntegral gaussKernel(u + m)`
  have hF_le : ∀ m : ℕ, nnIntegral unif01 (fun u => F (u + (m : ℝ))) ≤
      nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (m : ℝ)))) := fun m => by
    have hre : (fun u => F (u + (m : ℝ))) = fun u => ENNReal.ofReal (if (0 : ℝ) ≤ u + (m : ℝ) then gaussKernel (u + (m : ℝ)) else 0) := by
      ext u; dsimp only [F]; by_cases h : (0 : ℝ) ≤ u + (m : ℝ) <;> simp [h]
    have hmL : IsNNMeas (fun u => F (u + (m : ℝ))) := by
      rw [hre]
      exact IsNNMeas.of_ofReal (measurable_ite_real
        ((measurable_of_continuous_borel (continuous_id.add continuous_const)) (measurableSet_Ici_real 0))
        (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const))))
    have hmR : IsNNMeas (fun u => ENNReal.ofReal (gaussKernel (u + (m : ℝ)))) :=
      IsNNMeas.of_ofReal (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
    exact nnIntegral_mono unif01 hmL.1 hmL.2 hmR.1 hmR.2 fun u => by dsimp only [F]; split_ifs; exact le_rfl; exact zero_le _
  have hgk_nn : ∀ x : ℝ, 0 ≤ gaussKernel x := fun x => (expReal_pos _).le
  have hgk_le1 : ∀ x : ℝ, gaussKernel x ≤ 1 := fun x => by
    unfold gaussKernel; rw [← expReal_zero]; exact expReal_mono (by nlinarith [sq_nonneg x])
  have hgk_inv : ∀ {x a : ℝ}, 0 ≤ a → a ≤ x → gaussKernel x ≤ (1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2)⁻¹ := by
    intro x a ha hax
    have hpos : 0 < 1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2 := by positivity
    have hexp_ge : 1 + a ^ 2 / 2 + (a ^ 2 / 2) ^ 2 / 2 ≤ expReal (x ^ 2 / 2) :=
      (expReal_ge_one_add_sq (by positivity)).trans (expReal_mono (by nlinarith))
    have hprod : expReal (-(x ^ 2 / 2)) * expReal (x ^ 2 / 2) = 1 := by
      rw [← expReal_add, neg_add_cancel, expReal_zero]
    have hinv_eq : (expReal (x ^ 2 / 2))⁻¹ = expReal (-(x ^ 2 / 2)) := by
      field_simp [ne_of_gt (expReal_pos _)]; linarith
    unfold gaussKernel
    rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, ← hinv_eq]
    exact inv_anti₀ hpos hexp_ge
  have hm0 : nnIntegral unif01 (fun u => F (u + ((0 : ℕ) : ℝ))) ≤ ENNReal.ofReal (1 / 2 + 64 / 145) := by
    refine (hF_le 0).trans ((nnIntegral_unif01_two_piece_le (f := fun u => gaussKernel (u + ((0 : ℕ) : ℝ)))
      (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) zero_le_one (by norm_num : (0 : ℝ) ≤ 128 / 145)
      (fun u _ => hgk_le1 _) (fun u hu => by
        have := hgk_inv (a := 1 / 2) (x := u + ((0 : ℕ) : ℝ)) (by norm_num) (by push_cast; linarith [hu.1])
        linarith [(by norm_num : (1 + (1 / 2 : ℝ) ^ 2 / 2 + ((1 / 2 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ = 128 / 145)])).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hm1 : nnIntegral unif01 (fun u => F (u + ((1 : ℕ) : ℝ))) ≤ ENNReal.ofReal (4 / 13 + 64 / 353) := by
    refine (hF_le 1).trans ((nnIntegral_unif01_two_piece_le (f := fun u => gaussKernel (u + ((1 : ℕ) : ℝ)))
      (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) (by norm_num : (0 : ℝ) ≤ 8 / 13) (by norm_num : (0 : ℝ) ≤ 128 / 353)
      (fun u hu => by
        have := hgk_inv (a := 1) (x := u + ((1 : ℕ) : ℝ)) zero_le_one (by push_cast; linarith [hu.1])
        linarith [(by norm_num : (1 + (1 : ℝ) ^ 2 / 2 + ((1 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ = 8 / 13)])
      (fun u hu => by
        have := hgk_inv (a := 3 / 2) (x := u + ((1 : ℕ) : ℝ)) (by norm_num) (by push_cast; linarith [hu.1])
        linarith [(by norm_num : (1 + (3 / 2 : ℝ) ^ 2 / 2 + ((3 / 2 : ℝ) ^ 2 / 2) ^ 2 / 2)⁻¹ = 128 / 353)])).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))
  have hexp_neg2 : expReal (-2) ≤ 1 / 7 := by
    have h2 : (7 : ℝ) < expReal 2 := by
      have he1 := expReal_one_gt_163_div_60
      have hsq : ((163 : ℝ) / 60) ^ 2 < (expReal 1) ^ 2 := by nlinarith
      have he2 : (expReal 1) ^ 2 = expReal 2 := by rw [sq, ← expReal_add]; norm_num
      linarith
    have hprod : expReal (-2) * expReal 2 = 1 := by rw [← expReal_add, neg_add_cancel, expReal_zero]
    nlinarith [expReal_pos (-2)]
  have hm_tail : ∀ j : ℕ, nnIntegral unif01 (fun u => F (u + ((j + 2 : ℕ) : ℝ))) ≤ ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1)) := by
    intro j
    have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, gaussKernel (u + ((j + 2 : ℕ) : ℝ)) ≤ (1 / 7 : ℝ) ^ (j + 1) := by
      intro u hu
      have hx : u + ((j + 2 : ℕ) : ℝ) ≥ (j : ℝ) + 2 := by push_cast; linarith [hu.1]
      have hsq : (u + ((j + 2 : ℕ) : ℝ)) ^ 2 / 2 ≥ 2 * ((j + 1 : ℕ) : ℝ) := by
        have h1 : (u + ((j + 2 : ℕ) : ℝ) - 2) ^ 2 ≥ 0 := sq_nonneg _
        push_cast at hx h1 ⊢; nlinarith
      have hpow : (expReal (-2)) ^ (j + 1) = expReal (-(2 * ((j + 1 : ℕ) : ℝ))) := by
        have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
          intro m a; induction m with
          | zero => simp [expReal_zero]
          | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
        rw [hnp]; congr 1; ring
      calc gaussKernel (u + ((j + 2 : ℕ) : ℝ))
          ≤ expReal (-(2 * ((j + 1 : ℕ) : ℝ))) := expReal_mono (by linarith)
        _ = (expReal (-2)) ^ (j + 1) := hpow.symm
        _ ≤ (1 / 7 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (expReal_pos _).le hexp_neg2 (j + 1)
    refine (hF_le (j + 2)).trans ((nnIntegral_unif01_two_piece_le (f := fun u => gaussKernel (u + ((j + 2 : ℕ) : ℝ)))
      (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const)))
      (fun u => hgk_nn _) (fun u => hgk_le1 _) (by positivity) (by positivity)
      (fun u hu => hpt u ⟨hu.1, hu.2.trans (by norm_num)⟩)
      (fun u hu => hpt u ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩)).trans
      (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)))
  have hgeom : (∑' j : ℕ, ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1))) = ENNReal.ofReal (1 / 6) := by
    have hrew : (fun j : ℕ => ENNReal.ofReal ((1 / 7 : ℝ) ^ (j + 1))) =
        fun j : ℕ => ENNReal.ofReal (1 / 7) * (ENNReal.ofReal (1 / 7)) ^ j := by
      ext j; rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 7) = ENNReal.ofReal (6 / 7) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hhalf_le : leb1Int F ≤ ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
    rw [htsum_nat, ennreal_tsum_eq_zero_add, ennreal_tsum_eq_zero_add]
    have htail_le : (∑' j : ℕ, nnIntegral unif01 (fun u => F (u + ((j + 1 + 1 : ℕ) : ℝ)))) ≤ ENNReal.ofReal (1 / 6) := by
      rw [← hgeom]; exact ENNReal.tsum_le_tsum fun j => hm_tail j
    calc nnIntegral unif01 (fun u => F (u + ((0 : ℕ) : ℝ))) +
          (nnIntegral unif01 (fun u => F (u + ((1 : ℕ) : ℝ))) +
            ∑' j : ℕ, nnIntegral unif01 (fun u => F (u + ((j + 1 + 1 : ℕ) : ℝ))))
        ≤ ENNReal.ofReal (1 / 2 + 64 / 145) + (ENNReal.ofReal (4 / 13 + 64 / 353) + ENNReal.ofReal (1 / 6)) :=
          add_le_add hm0 (add_le_add hm1 htail_le)
      _ = ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 1; ring
  rw [hhalf_eq]
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc (2 : ℝ≥0∞) * leb1Int F
      ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6) := by
        rw [h2eq]; gcongr
    _ = ENNReal.ofReal (2 * (1 / 2 + 64 / 145 + (4 / 13 + 64 / 353) + 1 / 6)) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
    _ < ENNReal.ofReal (16 / 5) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Elementary zero-calculus Gaussian tail lower bound `P(Z ≥ 5/6) > 1 / 10`. -/
lemma stdNormalProb_Ici_5_div_6_gt_one_tenth :
    ENNReal.ofReal (1 / 10) < stdNormalProb (Set.Ici (5 / 6 : ℝ)) := by
  rw [stdNormalProb_apply (Set.Ici (5 / 6 : ℝ))]
  set G : ℝ → ℝ≥0∞ := fun x => if x ∈ Set.Ici (5 / 6 : ℝ) then ENNReal.ofReal (gaussKernel x) else 0
  have hG_meas : ∀ (k : ℤ), IsNNMeas (fun u => G (u + (k : ℝ))) := fun k => by
    have hre : (fun u => G (u + (k : ℝ))) =
        fun u => ENNReal.ofReal (if (5 / 6 : ℝ) ≤ u + (k : ℝ) then gaussKernel (u + (k : ℝ)) else 0) := by
      ext u; dsimp only [G]; by_cases h : (5 / 6 : ℝ) ≤ u + (k : ℝ) <;> simp [h]
    rw [hre]
    exact IsNNMeas.of_ofReal (measurable_ite_real
      ((measurable_of_continuous_borel (continuous_id.add continuous_const)) (measurableSet_Ici_real (5 / 6)))
      (measurable_of_continuous_borel (gaussKernel_continuous.comp (continuous_id.add continuous_const))))
  -- Piece `k = 0`: `u ∈ (5/6, 1) → gaussKernel u ≥ (15/16)^8`
  have hk0 : ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8) ≤
      nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) := by
    set S₀ : Set ℝ := Set.Ioo (5 / 6) 1
    have hmS₀ : MeasurableSet S₀ := measurableSet_Ioo_real (5 / 6) 1
    have hi0 : Measurable (fun u => if u ∈ S₀ then (1 : ℝ) else 0) := measurable_ite_real hmS₀ measurable_const
    have hpt : ∀ u : ℝ, ENNReal.ofReal ((15 / 16 : ℝ) ^ 8 * (if u ∈ S₀ then (1 : ℝ) else 0)) ≤ G (u + ((0 : ℤ) : ℝ)) := by
      intro u
      by_cases hu : u ∈ S₀
      · have hge : u + ((0 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by simp only [Set.mem_Ici, Int.cast_zero, add_zero]; linarith [hu.1]
        rw [if_pos hu, mul_one]; dsimp only [G]; rw [if_pos hge]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (15 / 16 : ℝ) ^ 8 = (1 - (1 / 2 : ℝ) / 8) ^ 8 := by norm_num
          _ ≤ expReal (-(1 / 2 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
          _ ≤ gaussKernel (u + ((0 : ℤ) : ℝ)) := by
              unfold gaussKernel; exact expReal_mono (by simp; nlinarith [hu.1, hu.2])
      · rw [if_neg hu, mul_zero, ENNReal.ofReal_zero]; exact zero_le _
    have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal (measurable_const_mul_real _ hi0)).1
      (IsNNMeas.of_ofReal (measurable_const_mul_real _ hi0)).2 (hG_meas 0).1 (hG_meas 0).2 hpt
    rw [nnIntegral_const_mul_ofReal unif01 (by positivity) hi0 zero_le_one
        (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one unif01 hmS₀,
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)] at hmono
    exact (ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)).trans hmono
  -- Piece `k = 1`: split `(0, 1)` into `(0, 1/3), (1/3, 2/3), (2/3, 1)`
  have hk1 : ENNReal.ofReal ((1 / 3 : ℝ) * ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) ≤
      nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) := by
    set J₁ : Set ℝ := Set.Ioo 0 (1 / 3)
    set J₂ : Set ℝ := Set.Ioo (1 / 3) (2 / 3)
    set J₃ : Set ℝ := Set.Ioo (2 / 3) 1
    have hm1 : MeasurableSet J₁ := measurableSet_Ioo_real 0 (1 / 3)
    have hm2 : MeasurableSet J₂ := measurableSet_Ioo_real (1 / 3) (2 / 3)
    have hm3 : MeasurableSet J₃ := measurableSet_Ioo_real (2 / 3) 1
    have hi1 : Measurable (fun u => if u ∈ J₁ then (1 : ℝ) else 0) := measurable_ite_real hm1 measurable_const
    have hi2 : Measurable (fun u => if u ∈ J₂ then (1 : ℝ) else 0) := measurable_ite_real hm2 measurable_const
    have hi3 : Measurable (fun u => if u ∈ J₃ then (1 : ℝ) else 0) := measurable_ite_real hm3 measurable_const
    set c₁ : ℝ := (8 / 9 : ℝ) ^ 8
    set c₂ : ℝ := (119 / 144 : ℝ) ^ 8
    set c₃ : ℝ := (3 / 4 : ℝ) ^ 8
    have hc1 : 0 ≤ c₁ := by positivity
    have hc2 : 0 ≤ c₂ := by positivity
    have hc3 : 0 ≤ c₃ := by positivity
    have hpt : ∀ u : ℝ, ENNReal.ofReal (c₁ * (if u ∈ J₁ then (1 : ℝ) else 0) +
        (c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0))) ≤ G (u + ((1 : ℤ) : ℝ)) := by
      intro u
      by_cases h1 : u ∈ J₁
      · have h2 : u ∉ J₂ := fun h => by linarith [h1.2, h.1]
        have h3 : u ∉ J₃ := fun h => by linarith [h1.2, h.1]
        rw [if_pos h1, if_neg h2, if_neg h3, mul_one, mul_zero, mul_zero, add_zero, add_zero]
        have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by simp only [Set.mem_Ici, Int.cast_one]; linarith [h1.1]
        dsimp only [G]; rw [if_pos hge]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c₁ = (1 - (8 / 9 : ℝ) / 8) ^ 8 := by dsimp only [c₁]; norm_num
          _ ≤ expReal (-(8 / 9 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
          _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
              unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h1.1, h1.2])
      · by_cases h2 : u ∈ J₂
        · have h3 : u ∉ J₃ := fun h => by linarith [h2.2, h.1]
          rw [if_neg h1, if_pos h2, if_neg h3, mul_zero, mul_one, mul_zero, zero_add, add_zero]
          have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by simp only [Set.mem_Ici, Int.cast_one]; linarith [h2.1]
          dsimp only [G]; rw [if_pos hge]
          refine ENNReal.ofReal_le_ofReal ?_
          calc c₂ = (1 - (25 / 18 : ℝ) / 8) ^ 8 := by dsimp only [c₂]; norm_num
            _ ≤ expReal (-(25 / 18 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
            _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
                unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h2.1, h2.2])
        · by_cases h3 : u ∈ J₃
          · rw [if_neg h1, if_neg h2, if_pos h3, mul_zero, mul_zero, mul_one, zero_add, zero_add]
            have hge : u + ((1 : ℤ) : ℝ) ∈ Set.Ici (5 / 6 : ℝ) := by simp only [Set.mem_Ici, Int.cast_one]; linarith [h3.1]
            dsimp only [G]; rw [if_pos hge]
            refine ENNReal.ofReal_le_ofReal ?_
            calc c₃ = (1 - (2 : ℝ) / 8) ^ 8 := by dsimp only [c₃]; norm_num
              _ ≤ expReal (-(2 : ℝ)) := expReal_neg_ge_pow8 (by norm_num)
              _ ≤ gaussKernel (u + ((1 : ℤ) : ℝ)) := by
                  unfold gaussKernel; exact expReal_mono (by simp; nlinarith [h3.1, h3.2])
          · rw [if_neg h1, if_neg h2, if_neg h3]; simp
    have hm23 : Measurable (fun u => c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0)) :=
      measurable_add_real (measurable_const_mul_real c₂ hi2) (measurable_const_mul_real c₃ hi3)
    have hm123 : Measurable (fun u => c₁ * (if u ∈ J₁ then (1 : ℝ) else 0) +
        (c₂ * (if u ∈ J₂ then (1 : ℝ) else 0) + c₃ * (if u ∈ J₃ then (1 : ℝ) else 0))) :=
      measurable_add_real (measurable_const_mul_real c₁ hi1) hm23
    have hmono := nnIntegral_mono unif01 (IsNNMeas.of_ofReal hm123).1 (IsNNMeas.of_ofReal hm123).2
      (hG_meas 1).1 (hG_meas 1).2 hpt
    rw [nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₁ hi1) hm23 (M := c₁ + c₂ + c₃) (by linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith),
      nnIntegral_add_ofReal unif01 (measurable_const_mul_real c₂ hi2) (measurable_const_mul_real c₃ hi3)
        (M := c₂ + c₃) (by linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith)
        (fun u => by split_ifs <;> linarith) (fun u => by split_ifs <;> linarith),
      nnIntegral_const_mul_ofReal unif01 hc1 hi1 zero_le_one (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal unif01 hc2 hi2 zero_le_one (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_const_mul_ofReal unif01 hc3 hi3 zero_le_one (fun u => by split_ifs <;> norm_num) (fun u => by split_ifs <;> norm_num),
      nnIntegral_ofReal_ite_one unif01 hm1, nnIntegral_ofReal_ite_one unif01 hm2,
      nnIntegral_ofReal_ite_one unif01 hm3,
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      unif01_Ioo_of_subset (by norm_num) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc3,
      ← ENNReal.ofReal_add (mul_nonneg hc2 (by norm_num)) (mul_nonneg hc3 (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg hc1 (by norm_num)) (add_nonneg (mul_nonneg hc2 (by norm_num)) (mul_nonneg hc3 (by norm_num)))] at hmono
    exact (ENNReal.ofReal_le_ofReal (by dsimp only [c₁, c₂, c₃]; ring_nf; exact le_rfl)).trans hmono
  have hnum_gt : ENNReal.ofReal (33 / 100) < leb1Int G := by
    rw [leb1Int_def]
    have hsum2 : nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) +
        nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) ≤
        ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) := by
      have h : ∑ k ∈ ({0, 1} : Finset ℤ), nnIntegral unif01 (fun u => G (u + (k : ℝ))) ≤
          ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) :=
        ENNReal.sum_le_tsum ({0, 1} : Finset ℤ)
      simpa using h
    calc ENNReal.ofReal (33 / 100)
        < ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8 +
            (1 / 3 : ℝ) * ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by norm_num)
      _ = ENNReal.ofReal ((1 / 6 : ℝ) * (15 / 16 : ℝ) ^ 8) +
          ENNReal.ofReal ((1 / 3 : ℝ) * ((8 / 9 : ℝ) ^ 8 + (119 / 144 : ℝ) ^ 8 + (3 / 4 : ℝ) ^ 8)) :=
          ENNReal.ofReal_add (by positivity) (by positivity)
      _ ≤ nnIntegral unif01 (fun u => G (u + ((0 : ℤ) : ℝ))) +
          nnIntegral unif01 (fun u => G (u + ((1 : ℤ) : ℝ))) := add_le_add hk0 hk1
      _ ≤ ∑' k : ℤ, nnIntegral unif01 (fun u => G (u + (k : ℝ))) := hsum2
  -- Multiply `ENNReal.ofReal (1 / 10) * gaussZ < leb1Int G` by `gaussZ⁻¹`
  have hprod : ENNReal.ofReal (1 / 10) * gaussZ < leb1Int G := by
    calc ENNReal.ofReal (1 / 10) * gaussZ
        ≤ ENNReal.ofReal (1 / 10) * ENNReal.ofReal (16 / 5) := mul_le_mul_right gaussZ_lt_16_div_5.le _
      _ = ENNReal.ofReal (8 / 25) := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ < ENNReal.ofReal (33 / 100) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      _ < leb1Int G := hnum_gt
  have hmul : ENNReal.ofReal (1 / 10) * gaussZ * gaussZ⁻¹ < leb1Int G * gaussZ⁻¹ :=
    ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr gaussZ_ne_top) (ENNReal.inv_ne_top.mpr gaussZ_ne_zero) hprod
  rw [mul_assoc, ENNReal.mul_inv_cancel gaussZ_ne_zero gaussZ_ne_top, mul_one, mul_comm (leb1Int G)] at hmul
  exact hmul

/-- The concrete `d = 10, r = 1, n = 29, K = 1, σ = 1, α = 1/20` witness model (Theorem 3(a)(2)). -/
noncomputable def witnessU10 : Matrix (Fin 10) (Fin 1) ℝ :=
  fun _ _ => 1 / Real.sqrt 10

lemma witnessU10_orthonormal : witnessU10.transpose * witnessU10 = 1 := by
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, witnessU10, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [ne_of_gt hsp]; nlinarith

lemma witnessU10_shift_entry (s : ℕ) (hs : s ≤ 10) :
    (witnessU10.transpose * shiftMatrix 10 s * witnessU10) 0 0 = ((10 - s : ℕ) : ℝ) / 10 := by
  have hsp : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsum_inner : ∀ i : Fin 10,
      ((shiftMatrix 10 s).mulVec (fun _ : Fin 10 => (1 : ℝ) / Real.sqrt 10) i) =
        if i.1 + s < 10 then 1 / Real.sqrt 10 else 0 := fun i => by
    rw [shiftMatrix_mulVec]; split_ifs <;> rfl
  have heq : (witnessU10.transpose * shiftMatrix 10 s * witnessU10) 0 0 =
      ∑ i : Fin 10, (1 / Real.sqrt 10) * (if i.1 + s < 10 then 1 / Real.sqrt 10 else 0) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, witnessU10]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : (∑ l : Fin 10, shiftMatrix 10 s i l * (1 / Real.sqrt 10)) =
        (shiftMatrix 10 s).mulVec (fun _ => 1 / Real.sqrt 10) i := rfl
    rw [hinner, hsum_inner]
  rw [heq]
  have hcard : (Finset.univ.filter fun i : Fin 10 => i.1 + s < 10).card = 10 - s := by
    rw [← Fintype.card_fin (10 - s), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (k : Fin (10 - s)) _ => (⟨k.1, by omega⟩ : Fin 10)) ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := 10)) h)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 10 => i.1 + s < 10)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => ¬ i.1 + s < 10),
      (1 / Real.sqrt 10) * (if i.1 + s < 10 then 1 / Real.sqrt 10 else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.1 + s < 10),
      (1 / Real.sqrt 10) * (if i.1 + s < 10 then 1 / Real.sqrt 10 else 0) =
      ((10 - s : ℕ) : ℝ) * ((1 / Real.sqrt 10) * (1 / Real.sqrt 10)) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2],
      Finset.sum_const, hcard, nsmul_eq_mul]
  rw [h0, add_zero, h1]
  field_simp [ne_of_gt hsp]; nlinarith

lemma witnessU10_singleShiftIncoherence : singleShiftIncoherence witnessU10 = 9 / 10 := by
  unfold singleShiftIncoherence
  rw [dif_pos ⟨1, by decide⟩]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun s hs => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs10 : s < 10 := (Finset.mem_Ico.mp hs).2
    rw [opNorm_fin1, witnessU10_shift_entry s (by omega), abs_of_nonneg (by positivity)]
    have hle : ((10 - s : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : 10 - s ≤ 9)
    linarith
  · have hmem : (1 : ℕ) ∈ Finset.Ico 1 10 := by decide
    have hge := Finset.le_sup' (fun s => opNorm (witnessU10.transpose * shiftMatrix 10 s * witnessU10)) hmem
    rw [opNorm_fin1, witnessU10_shift_entry 1 (by omega)] at hge
    simpa [abs_of_pos] using hge

/-- Concrete `d = 10, r = 1, n = 29, K = 1, σ = 1, α = 1/20` witness model for Theorem 3(a)(2). -/
noncomputable def witnessModel005 : LinearSubspaceModel 29 10 1 1 where
  hr := le_rfl
  hrd := by omega
  hdn := by omega
  σ := 1
  hσ := zero_lt_one
  α := 1 / 20
  hα0 := by norm_num
  hα1 := by norm_num
  U := witnessU10
  hU := witnessU10_orthonormal
  s_min := 19
  hs_min := by omega
  τ := fun _ => ⟨0, by omega⟩
  hsep := fun j l hne => absurd (Subsingleton.elim j l) hne
  a := fun _ _ => 20 * Real.sqrt 12 / 19
  μ_min := 20 * Real.sqrt 12 / 19
  hμ_min := by positivity
  ha := fun _ => by
    unfold l2Norm l2NormSq
    rw [Fin.sum_univ_one, Real.sqrt_sq (by positivity)]
  hγ := by
    have htwo : twoShiftSet 10 19 = ∅ := by
      ext p; simp only [twoShiftSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.notMem_empty, iff_false]; omega
    unfold shiftIncoherence
    rw [witnessU10_singleShiftIncoherence, htwo]; simp; norm_num

/-- Theorem 3(a)(2): Concrete pure-rational witness at `α = 1/20 = 0.05` (`d = 10, r = 1, n = 29, K = 1, σ = 1`)
showing `bonferroniFWER witnessModel005 mode > 1 / 20 = witnessModel005.α` for BOTH Mode A and Mode B,
proving exact zero-slack Bonferroni FWER control (`δ_n = 0`) is impossible whenever `γ₁(U) > 0`. -/
theorem bonferroni_fwer_strict_exceedance_alpha_005 (mode : CalibrationMode) :
    witnessModel005.α < bonferroniFWER witnessModel005 mode := by
  set M := witnessModel005
  have hMn2 : blockCount 29 10 = 2 := by unfold blockCount; norm_num
  have hq0 : 0 < M.α / (blockCount 29 10 : ℝ) := by rw [hMn2]; change 0 < (1 / 20 : ℝ) / 2; norm_num
  have hq1 : M.α / (blockCount 29 10 : ℝ) ≤ 1 := by rw [hMn2]; change (1 / 20 : ℝ) / 2 ≤ 1; norm_num
  have hq_val : M.α / (blockCount 29 10 : ℝ) = 1 / 40 := by rw [hMn2]; change (1 / 20 : ℝ) / 2 = 1 / 40; norm_num
  set uB := nullThreshold mode M.U M.hU M.hr M.hd M.hσ hq0 hq1
  -- Step 1: Because `r = 1`, Mode A and Mode B coincide identically, so `uB < 12`
  have hmode_eq : ∀ u : ℝ, nullPValue mode M.U M.hr M.hd M.σ u = nullPValue .coordMax M.U M.hr M.hd M.σ u := by
    intro u; cases mode
    · unfold nullPValue blockMaxScore blockScoreA blockScoreB
      have hsc : ∀ z : Fin (2 * 10 - 1) → ℝ, ∀ t : Fin 10,
          l2NormSq (blockProj M.U M.hd t z) =
            ((1 : ℕ) : ℝ) * Finset.univ.sup' ⟨⟨0, M.hr⟩, Finset.mem_univ _⟩ (fun l : Fin 1 => (blockProj M.U M.hd t z l) ^ 2) := by
        intro z t
        rw [Nat.cast_one, one_mul, l2NormSq, Fin.sum_univ_one]
        refine le_antisymm
          (Finset.le_sup' (fun l : Fin 1 => (blockProj M.U M.hd t z l) ^ 2) (Finset.mem_univ _))
          (Finset.sup'_le _ _ fun l _ => by have hl : l = 0 := Fin.ext (by omega); rw [hl])
      simp_rw [hsc]
    · rfl
  have huB_lt12 : uB < 12 := by
    have hp12 : nullPValue mode M.U M.hr M.hd M.σ 12 < 1 / 40 := by
      rw [hmode_eq]
      have hB := nullPValue_modeB_le M.U M.hU M.hr M.hd M.hσ (u := 12) (by norm_num)
      have hexp6 : (400 : ℝ) < expReal 6 := by
        have he1 := expReal_one_gt_163_div_60
        have hpow : ((163 : ℝ) / 60) ^ 6 < (expReal 1) ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        have he6 : (expReal 1) ^ 6 = expReal 6 := by
          have hnp : ∀ (m : ℕ) (a : ℝ), (expReal a) ^ m = expReal ((m : ℝ) * a) := by
            intro m a; induction m with
            | zero => simp [expReal_zero]
            | succ m ih => rw [pow_succ, ih, ← expReal_add]; congr 1; push_cast; ring
          rw [hnp]; norm_num
        rw [he6] at hpow
        have hrat : (400 : ℝ) < ((163 : ℝ) / 60) ^ 6 := by norm_num
        linarith
      have hprod : expReal (-6) * expReal 6 = 1 := by rw [← expReal_add, neg_add_cancel, expReal_zero]
      have hexp_neg6 : expReal (-6) < 1 / 400 := by nlinarith [expReal_pos (-6)]
      have hσ1 : M.σ = 1 := rfl
      rw [hσ1] at hB ⊢
      have hsimp : -((12 : ℝ)) / (2 * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2) = -6 := by norm_num
      rw [hsimp] at hB
      push_cast at hB
      linarith
    have hu_le : uB ≤ 12 :=
      (nullThreshold_le_iff mode M.U M.hU M.hr M.hd M.hσ hq0 hq1 (by norm_num)).mpr (by linarith [hq_val])
    refine lt_of_le_of_ne hu_le fun heq => ?_
    have hp_eq : nullPValue mode M.U M.hr M.hd M.σ 12 = 1 / 40 := by
      rw [← heq, nullPValue_nullThreshold, hq_val]
    linarith
  -- Step 2: Orthonormal `29 × 2` frame `Q = [qP, qM]` for `(g₁ + g₀)/√(19/5)` and `(g₁ - g₀)/√(1/5)`
  let v₀ : Fin 29 → ℝ := fun i => if i.1 < 10 then 1 / Real.sqrt 10 else 0
  let v₁ : Fin 29 → ℝ := fun i => if 1 ≤ i.1 ∧ i.1 < 11 then 1 / Real.sqrt 10 else 0
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hv00 : dotProduct v₀ v₀ = 1 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29, v₀ i * v₀ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => i.1 < 10), (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.1 < 10)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.1 < 10), v₀ i * v₀ i = 0 :=
        Finset.sum_eq_zero fun i hi => by dsimp only [v₀]; rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp only [v₀]; rw [if_pos (Finset.mem_filter.mp hi).2, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => i.1 < 10)).card = 10 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  have hv11 : dotProduct v₁ v₁ = 1 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29, v₁ i * v₁ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 11), (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 11)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.1 ∧ i.1 < 11)), v₁ i * v₁ i = 0 :=
        Finset.sum_eq_zero fun i hi => by dsimp only [v₁]; rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi => by dsimp only [v₁]; rw [if_pos (Finset.mem_filter.mp hi).2, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 11)).card = 10 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  have hv01 : dotProduct v₀ v₁ = 9 / 10 := by
    unfold dotProduct
    have h0 : ∑ i : Fin 29, v₀ i * v₁ i = ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 10), (1 / Real.sqrt 10) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 10)]
      have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.1 ∧ i.1 < 10)), v₀ i * v₁ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot := (Finset.mem_filter.mp hi).2
          dsimp only [v₀, v₁]; split_ifs <;> first | omega | ring
      rw [ht, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        have hm := (Finset.mem_filter.mp hi).2
        dsimp only [v₀, v₁]; rw [if_pos hm.2, if_pos ⟨hm.1, by omega⟩, sq]
    have hc : (Finset.univ.filter (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 10)).card = 9 := by decide
    rw [h0, Finset.sum_const, hc, nsmul_eq_mul, div_pow, one_pow, hs10_sq]; norm_num
  set cP : ℝ := Real.sqrt (19 / 5)
  set cM : ℝ := Real.sqrt (1 / 5)
  have hcP_pos : 0 < cP := Real.sqrt_pos.mpr (by norm_num)
  have hcM_pos : 0 < cM := Real.sqrt_pos.mpr (by norm_num)
  have hcP_sq : cP ^ 2 = 19 / 5 := Real.sq_sqrt (by norm_num)
  have hcM_sq : cM ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  let Q : Matrix (Fin 29) (Fin 2) ℝ := fun i j =>
    if j = 0 then (v₁ i + v₀ i) / cP else (v₁ i - v₀ i) / cM
  have hQ : Q.transpose * Q = 1 := by
    ext j l
    have h0eq : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1ne : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
    fin_cases j <;> fin_cases l
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Q, h0eq, ↓reduceIte]
      have hrew : ∑ i : Fin 29, (v₁ i + v₀ i) / cP * ((v₁ i + v₀ i) / cP) =
          (dotProduct v₁ v₁ + 2 * dotProduct v₀ v₁ + dotProduct v₀ v₀) * (cP ^ 2)⁻¹ := by
        unfold dotProduct
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcP_pos]; ring
      rw [hrew, hv11, hv01, hv00, hcP_sq]; norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, h0eq, ↓reduceIte,
        Fin.mk_one, Fin.isValue, Fin.reduceEq]
      have hrew : ∑ i : Fin 29, (v₁ i + v₀ i) / cP * ((v₁ i - v₀ i) / cM) =
          (dotProduct v₁ v₁ - dotProduct v₀ v₀) * (cP * cM)⁻¹ := by
        unfold dotProduct
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcP_pos, ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv00]; norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, h0eq, ↓reduceIte,
        Fin.mk_one, Fin.isValue, Fin.reduceEq]
      have hrew : ∑ i : Fin 29, (v₁ i - v₀ i) / cM * ((v₁ i + v₀ i) / cP) =
          (dotProduct v₁ v₁ - dotProduct v₀ v₀) * (cP * cM)⁻¹ := by
        unfold dotProduct
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcP_pos, ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv00]; norm_num
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Q, h1ne, ↓reduceIte]
      have hrew : ∑ i : Fin 29, (v₁ i - v₀ i) / cM * ((v₁ i - v₀ i) / cM) =
          (dotProduct v₁ v₁ - 2 * dotProduct v₀ v₁ + dotProduct v₀ v₀) * (cM ^ 2)⁻¹ := by
        unfold dotProduct
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hcM_pos]; ring
      rw [hrew, hv11, hv01, hv00, hcM_sq]; norm_num
  -- Step 3: Event `E_wit = {ε | 0 ≤ (Qᵀ ε)_0 ∧ 5/6 ≤ (Qᵀ ε)_1}` implies `V_Bon ≥ 1`
  set E_wit : Set (Fin 29 → ℝ) := (fun ε => Q.transpose.mulVec ε) ⁻¹'
    Set.univ.pi (fun j : Fin 2 => if j = 0 then Set.Ici (0 : ℝ) else Set.Ici (5 / 6 : ℝ))
  have hm_wit : MeasurableSet E_wit := measurable_mulVec Q.transpose
    (MeasurableSet.univ_pi fun j => by split_ifs; exact measurableSet_Ici_real 0; exact measurableSet_Ici_real (5 / 6))
  have hsub_fwer : E_wit ⊆ {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} := by
    intro ε hε
    have huP : 0 ≤ (Q.transpose.mulVec ε) 0 := by simpa using hε 0 (Set.mem_univ _)
    have huM : (5 / 6 : ℝ) ≤ (Q.transpose.mulVec ε) 1 := by simpa using hε 1 (Set.mem_univ _)
    set μ : ℝ := 20 * Real.sqrt 12 / 19
    have hclean : cleanSignal M = fun i => μ * v₀ i := by
      ext i
      simp only [cleanSignal, Fin.sum_univ_one, windowInsert, M, witnessModel005, witnessU10,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one, v₀]
      dsimp only [μ]
      by_cases hi : i.1 < 10
      · rw [dif_pos ⟨Nat.zero_le _, by omega⟩, if_pos hi]; ring
      · rw [dif_neg (by omega), if_neg hi, mul_zero]
    have hz0 : projectedVec M.U M.hdn ⟨0, by omega⟩ (observedSignal M ε) 0 = μ + dotProduct v₀ ε := by
      unfold projectedVec windowExtract observedSignal
      rw [hclean]
      have hsplit : ∑ k : Fin 10, (1 / Real.sqrt 10) * (μ * v₀ ⟨0 + k.1, by omega⟩ + ε ⟨0 + k.1, by omega⟩) =
          μ * dotProduct v₀ v₀ + dotProduct v₀ ε := by
        have hr1 : dotProduct v₀ v₀ = ∑ k : Fin 10, (1 / Real.sqrt 10) * v₀ ⟨0 + k.1, by omega⟩ := by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.1 < 10)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.1 < 10), v₀ i * v₀ i = 0 :=
            Finset.sum_eq_zero fun i hi => by dsimp only [v₀]; rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨k.1, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := 29)) h)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp only [v₀]; simp [k.2]
        have hr2 : dotProduct v₀ ε = ∑ k : Fin 10, (1 / Real.sqrt 10) * ε ⟨0 + k.1, by omega⟩ := by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => i.1 < 10)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ i.1 < 10), v₀ i * ε i = 0 :=
            Finset.sum_eq_zero fun i hi => by dsimp only [v₀]; rw [if_neg (Finset.mem_filter.mp hi).2, zero_mul]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨k.1, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (congrArg (Fin.val (n := 29)) h)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro k _; dsimp only [v₀]; simp [k.2]
        rw [hr1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hv00, mul_one] at hsplit
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, witnessModel005, witnessU10, Pi.add_apply] using hsplit
    have hz1 : projectedVec M.U M.hdn ⟨1, by omega⟩ (observedSignal M ε) 0 = (9 / 10 : ℝ) * μ + dotProduct v₁ ε := by
      unfold projectedVec windowExtract observedSignal
      rw [hclean]
      have hsplit : ∑ k : Fin 10, (1 / Real.sqrt 10) * (μ * v₀ ⟨1 + k.1, by omega⟩ + ε ⟨1 + k.1, by omega⟩) =
          μ * dotProduct v₀ v₁ + dotProduct v₁ ε := by
        have hr1 : dotProduct v₀ v₁ = ∑ k : Fin 10, (1 / Real.sqrt 10) * v₀ ⟨1 + k.1, by omega⟩ := by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 11)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.1 ∧ i.1 < 11)), v₀ i * v₁ i = 0 :=
            Finset.sum_eq_zero fun i hi => by dsimp only [v₁]; rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨1 + k.1, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (by have := congrArg (Fin.val (n := 29)) h; dsimp at this; omega)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro k _; dsimp only [v₁]; rw [if_pos ⟨by omega, by omega⟩, mul_comm]
        have hr2 : dotProduct v₁ ε = ∑ k : Fin 10, (1 / Real.sqrt 10) * ε ⟨1 + k.1, by omega⟩ := by
          unfold dotProduct
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 29 => 1 ≤ i.1 ∧ i.1 < 11)]
          have ht : ∑ i ∈ Finset.univ.filter (fun i : Fin 29 => ¬ (1 ≤ i.1 ∧ i.1 < 11)), v₁ i * ε i = 0 :=
            Finset.sum_eq_zero fun i hi => by dsimp only [v₁]; rw [if_neg (Finset.mem_filter.mp hi).2, zero_mul]
          rw [ht, add_zero]
          symm
          refine Finset.sum_bij (fun (k : Fin 10) _ => (⟨1 + k.1, by omega⟩ : Fin 29)) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro k₁ _ k₂ _ h; dsimp only at h; exact Fin.ext (by have := congrArg (Fin.val (n := 29)) h; dsimp at this; omega)
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro k _; dsimp only [v₁]; rw [if_pos ⟨by omega, by omega⟩]
        rw [hr1, hr2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h1 : μ * dotProduct v₀ v₁ + dotProduct v₁ ε = (9 / 10 : ℝ) * μ + dotProduct v₁ ε := by rw [hv01]; ring
      rw [h1] at hsplit
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, witnessModel005, witnessU10, Pi.add_apply] using hsplit
    have hQ0 : (Q.transpose.mulVec ε) 0 = (dotProduct v₁ ε + dotProduct v₀ ε) / cP := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, ↓reduceIte]
      rw [div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hQ1 : (Q.transpose.mulVec ε) 1 = (dotProduct v₁ ε - dotProduct v₀ ε) / cM := by
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Q, h1ne0, ↓reduceIte]
      rw [div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    set y₀ : ℝ := projectedVec M.U M.hdn ⟨0, by omega⟩ (observedSignal M ε) 0
    set y₁ : ℝ := projectedVec M.U M.hdn ⟨1, by omega⟩ (observedSignal M ε) 0
    have hy_sum : 2 * Real.sqrt 12 ≤ y₁ + y₀ := by
      have hdot : 0 ≤ dotProduct v₁ ε + dotProduct v₀ ε := by
        rw [hQ0] at huP; exact (div_nonneg_iff.mp huP).resolve_right (fun h => not_lt_of_ge h.2 hcP_pos) |>.1
      have : y₁ + y₀ = 2 * Real.sqrt 12 + (dotProduct v₁ ε + dotProduct v₀ ε) := by
        rw [hz0, hz1]; dsimp only [μ]; ring
      linarith
    have hy_diff : 0 < y₁ - y₀ := by
      have hdot : (5 / 6 : ℝ) * cM ≤ dotProduct v₁ ε - dotProduct v₀ ε := by
        rw [hQ1] at huM; exact (le_div_iff₀ hcM_pos).mp huM
      have hcmp : (1 / 10 : ℝ) * μ < (5 / 6 : ℝ) * cM := by
        have hlhs_nn : 0 ≤ (1 / 10 : ℝ) * μ := by dsimp only [μ]; positivity
        have hrhs_nn : 0 ≤ (5 / 6 : ℝ) * cM := by positivity
        have hsq : ((1 / 10 : ℝ) * μ) ^ 2 < ((5 / 6 : ℝ) * cM) ^ 2 := by
          have hrhs_sq : ((5 / 6 : ℝ) * cM) ^ 2 = (5 / 6 : ℝ) ^ 2 * cM ^ 2 := mul_pow _ _ 2
          rw [hrhs_sq, hcM_sq]
          dsimp only [μ]
          have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
          have h1 : (1 / 10 * (20 * Real.sqrt 12 / 19)) ^ 2 = 4 * Real.sqrt 12 ^ 2 / 361 := by ring
          rw [h1, h12]; norm_num
        nlinarith
      have : y₁ - y₀ = -((1 / 10 : ℝ) * μ) + (dotProduct v₁ ε - dotProduct v₀ ε) := by
        rw [hz0, hz1]; ring
      linarith
    have hs1_gt_s0 : scoreMap M.U M.hdn (observedSignal M ε) ⟨0, by omega⟩ <
        scoreMap M.U M.hdn (observedSignal M ε) ⟨1, by omega⟩ := by
      unfold scoreMap l2NormSq; simp only [Fin.sum_univ_one]
      have hpos_sum : 0 < y₁ + y₀ := lt_of_lt_of_le (by positivity) hy_sum
      nlinarith
    have hs1_gt_uB : uB < scoreMap M.U M.hdn (observedSignal M ε) ⟨1, by omega⟩ := by
      unfold scoreMap l2NormSq; simp only [Fin.sum_univ_one]
      have hy1_gt : Real.sqrt 12 < y₁ := by linarith
      have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      have h12_lt : 12 < y₁ ^ 2 := by nlinarith [Real.sqrt_nonneg 12]
      linarith
    -- First greedy peak `t₁` satisfies `t₁ ≠ 0` and `uB ≤ scoreMap t₁`, hence `t₁ ∈ detV`
    set s := scoreMap M.U M.hdn (observedSignal M ε)
    have hAne : (Finset.univ : Finset (Fin (29 - 10 + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set t₁ := argmaxFin s Finset.univ hAne
    have ht₁_mem_L : t₁ ∈ (greedyPeaksList 10 M.hd s).toFinset := by
      rw [List.mem_toFinset]; unfold greedyPeaksList
      rw [greedyPeaksAux, dif_pos hAne]; exact List.mem_cons_self
    have ht₁_ge : s ⟨1, by omega⟩ ≤ s t₁ := argmaxFin_ge s Finset.univ hAne (Finset.mem_univ _)
    have ht₁_ne0 : t₁ ∉ trueSet M := by
      intro ht
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
      have hj0 : M.τ j = ⟨0, by omega⟩ := rfl
      rw [hj0] at hj; rw [← hj] at ht₁_ge; linarith
    have ht₁_det : t₁ ∈ bonferroniDetect M mode (observedSignal M ε) := by
      rw [bonferroniDetect_eq_filter_ge M mode (observedSignal M ε)]
      exact Finset.mem_filter.mpr ⟨ht₁_mem_L, le_of_lt (lt_of_lt_of_le hs1_gt_uB ht₁_ge)⟩
    have ht₁_v : t₁ ∈ bonferroniDetect M mode (observedSignal M ε) \ trueSet M :=
      Finset.mem_sdiff.mpr ⟨ht₁_det, ht₁_ne0⟩
    exact Finset.one_le_card.mpr ⟨t₁, ht₁_v⟩
  -- Step 4: Evaluate `P(E_wit) = (1/2) * P(Z ≥ 5/6) > 1/20 = M.α`
  have hPwit : ENNReal.ofReal (1 / 20) < noiseProb 29 1 E_wit := by
    rw [noiseProb_orthonormal_proj 1 Q hQ
      (MeasurableSet.univ_pi fun j => by split_ifs; exact measurableSet_Ici_real 0; exact measurableSet_Ici_real (5 / 6)),
      noiseProb, finPiProb_univ_pi _ _ (fun j => by split_ifs; exact measurableSet_Ici_real 0; exact measurableSet_Ici_real (5 / 6)),
      Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]
    have hn1 : ∀ E : Set ℝ, normalProb 1 E = stdNormalProb E := fun E => by
      change stdNormalProb ((fun z => 1 * z) ⁻¹' E) = stdNormalProb E; simp
    rw [hn1, hn1, stdNormalProb_Ici_zero]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hhalf]
    have hmul : ENNReal.ofReal (1 / 10) * ENNReal.ofReal (1 / 2) <
        stdNormalProb (Set.Ici (5 / 6 : ℝ)) * ENNReal.ofReal (1 / 2) :=
      ENNReal.mul_lt_mul_left (by simp) ENNReal.ofReal_ne_top stdNormalProb_Ici_5_div_6_gt_one_tenth
    rw [mul_comm (ENNReal.ofReal (1 / 10)), mul_comm (stdNormalProb _), ← ENNReal.ofReal_mul (by norm_num)] at hmul
    rwa [show (1 / 2 : ℝ) * (1 / 10) = 1 / 20 by norm_num] at hmul
  have hm_fwer : MeasurableSet {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} :=
    measurableSet_of_finset_detector_pred (measurableSet_bonferroniDetect_eq M mode) (fun D => 1 ≤ detV M D)
  have hlt_e : ENNReal.ofReal (1 / 20) <
      noiseProb 29 1 {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} :=
    lt_of_lt_of_le hPwit ((noiseProb 29 1).mono hm_wit hm_fwer hsub_fwer)
  have hnt : noiseProb 29 1 {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((noiseProb 29 1).le_one hm_fwer)
  unfold bonferroniFWER
  change (1 / 20 : ℝ) < (noiseProb 29 1 {ε : Fin 29 → ℝ | 1 ≤ detV M (bonferroniDetect M mode (observedSignal M ε))}).toReal
  have htr := ENNReal.toReal_strict_mono hnt hlt_e
  rwa [ENNReal.toReal_ofReal (by norm_num)] at htr

end SolveAll.LinearSubspaceFiniteSampleFWERPower

namespace SolveAll

open LinearSubspaceFiniteSampleFWERPower

/-- Main target theorem (`SolveAll.LinearSubspaceFiniteSampleFWERPower`):
Explicit finite-sample Bonferroni FWER (with exact zero slack when `K = 0` or `γ₁(U) = 0`)
and simultaneous exact support-recovery power, together with explicit finite-sample
Benjamini–Hochberg simultaneous exact support-recovery power, FDR, and mFDR control for `1 ≤ K`,
for both calibration modes (Mode A exact score block-max and Mode B coordinate-max surrogate). -/
theorem LinearSubspaceFiniteSampleFWERPower
    {n d r K : ℕ} (M : LinearSubspaceModel n d r K) (mode : CalibrationMode) :
    (bonferroniFWER M mode ≤ M.α + deltaFWER M) ∧
    ((K = 0 ∨ singleShiftIncoherence M.U = 0) → bonferroniFWER M mode ≤ M.α) ∧
    (1 - betaBon M mode ≤ bonferroniPower M mode) ∧
    (∀ (hK : 1 ≤ K) (ε : ℝ), 0 < ε →
      (1 - betaBH M mode hK ≤ bhPower M mode) ∧
      (bhFDR M mode ≤ bhFDRUpperBound M mode hK ε) ∧
      (bhMFDR M mode ≤ bhMFDRUpperBound M mode hK ε)) :=
  ⟨bonferroni_fwer_le M mode,
   bonferroni_fwer_exact_zero_slack M mode,
   bonferroni_power_ge M mode,
   fun hK _ hε => ⟨bh_power_ge M mode hK, bh_fdr_le M mode hK hε, bh_mfdr_le M mode hK hε⟩⟩

/-- Companion sharpness bundle (Theorem 3): certifies impossibility of zero-slack Bonferroni FWER
(`α = 0.05` concrete witness), impossibility of zero-slack BH mFDR (exact `(α + α²)/(1 + α²) > α`
at `d = 1, r = 1, K = 0, n = 2` for all `α ∈ (0, 1)`), universal subspace dimension obstruction
(`2r ≥ d + 2 → γ₁(U) = 1`), and the two-object bridge obstruction (`γ₁ = 1/2 < 1`, `γ(U, 2) = 1`). -/
theorem LinearSubspaceSharpnessObstructions :
    (∀ mode : CalibrationMode, witnessModel005.α < bonferroniFWER witnessModel005 mode) ∧
    (∀ (σ α : ℝ) (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α < 1) (mode : CalibrationMode),
      let M := counterexampleModelK0 σ α hσ hα0 hα1
      bhMFDR M mode = (α + α ^ 2) / (1 + α ^ 2) ∧ α < bhMFDR M mode) ∧
    (∀ {d r : ℕ} (_hr : 1 ≤ r) (_hrd : r ≤ d) (_hdim : d + 2 ≤ 2 * r)
      (U : Matrix (Fin d) (Fin r) ℝ) (_hU : U.transpose * U = 1),
      singleShiftIncoherence U = 1) ∧
    (∀ {σ μ u : ℝ} (_hσ : 0 < σ) (_hμ : 0 < μ) (_hu : u ≤ (μ / 2) ^ 2),
      let x : Fin 4 → ℝ := fun _ => μ / Real.sqrt 2
      singleShiftIncoherence bridgeU = 1 / 2 ∧
      shiftIncoherence bridgeU 2 = 1 ∧
      ENNReal.ofReal (1 / 4 - 4 * expReal (-μ ^ 2 / (16 * σ ^ 2))) ≤
        noiseProb 4 σ {ε : Fin 4 → ℝ |
          greedyPeaksList 2 (by omega) (scoreMap bridgeU (by omega) (x + ε)) = [⟨1, by omega⟩] ∧
          u ≤ scoreMap bridgeU (by omega) (x + ε) ⟨1, by omega⟩}) :=
  ⟨bonferroni_fwer_strict_exceedance_alpha_005,
   bh_mfdr_exact_counterexample_K0,
   fun hr hrd hdim U hU => dim_obstruction_singleShiftIncoherence hr hrd hdim U hU,
   fun hσ hμ hu => two_object_bridge_obstruction hσ hμ hu⟩

end SolveAll
