import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1186

def coeff_deg_sum_mem_lem (Q : ℂ[X]) (n : ℤ) : ℂ := if 0 ≤ n then Q.coeff n.toNat else 0

def sig (p Z : ℂ⸨X⸩) (n : ℤ) : ℂ := -(Z * p ^ (-n - 1)).coeff (-1)

def conv (P : ℂ[X]) (R : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * R (n - i)

lemma convex_measure_eq_lem_6694 {P Q : ℂ[X]} (h : coeff_deg_sum_mem_lem P = coeff_deg_sum_mem_lem Q) : P = Q := by
  ext n
  have := congrFun h n
  simpa [coeff_deg_sum_mem_lem] using this

lemma nat_deg_eq_zero_lem_26 (Q : ℂ[X]) {n : ℤ} (h : n < 0) : coeff_deg_sum_mem_lem Q n = 0 := by
  simp [coeff_deg_sum_mem_lem, not_le.mpr h]

lemma poly_coeff_nat_deg_eq_zero_lem_6 (Q : ℂ[X]) {n : ℤ} (h : (Q.natDegree : ℤ) < n) : coeff_deg_sum_mem_lem Q n = 0 := by
  unfold coeff_deg_sum_mem_lem
  split_ifs with h0
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt; omega
  · rfl

lemma sum_mem_lem_830 {ι : Type} (s : Finset ι) (P : ι → ℂ[X]) :
    coeff_deg_sum_mem_lem (∑ i ∈ s, P i) = ∑ i ∈ s, coeff_deg_sum_mem_lem (P i) := by
  funext n
  simp only [coeff_deg_sum_mem_lem, Finset.sum_apply]
  split_ifs <;> simp [Polynomial.finsetSum_coeff]

lemma coeff_nat_deg_abs_mem_lem (P Q : ℂ[X]) : conv P (coeff_deg_sum_mem_lem Q) = coeff_deg_sum_mem_lem (P * Q) := by
  funext n
  unfold conv
  rcases lt_or_ge n 0 with hn | hn
  · rw [nat_deg_eq_zero_lem_26 _ hn]
    apply Finset.sum_eq_zero
    intro i _
    rw [nat_deg_eq_zero_lem_26 _ (by omega), mul_zero]
  · lift n to ℕ using hn
    have hP : P * Q = (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i) * Q := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow P]
    simp only [coeff_deg_sum_mem_lem, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [hP, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · congr 2; omega
    · omega
    · omega
    · simp

lemma convex_measure_eq_zero_lem_194 (P : ℂ[X]) (R S : ℤ → ℂ) : conv P (R - S) = conv P R - conv P S := by
  funext n
  simp [conv, mul_sub, Finset.sum_sub_distrib]

lemma convex_measure_ne_zero_lem_142 (P : ℂ[X]) : conv P 0 = 0 := by
  funext n
  simp [conv]

lemma convex_measure_eq_zero_lem_96 {D : ℂ[X]} (hD : D ≠ 0) {S : ℤ → ℂ} (N : ℤ) (hS : ∀ n, N ≤ n → S n = 0)
    (h : conv D S = 0) : S = 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  have hex : ∃ m, S m ≠ 0 := by
    by_contra h'
    push_neg at h'
    exact coeff_ne_zero_of_val_lem (funext h')
  obtain ⟨M, hM, h_ideal_hyp_4⟩ := Int.exists_greatest_of_bdd (P := fun m => S m ≠ 0)
    ⟨N, fun m hm => by
      by_contra hlt
      push_neg at hlt
      exact hm (hS m hlt.le)⟩ hex
  have hc := congrFun h (M + D.natDegree)
  unfold conv at hc
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, add_sub_cancel_right] at hc
  · exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD) hM hc
  · intro i hi
    rw [Finset.mem_range] at hi
    have : S (M + D.natDegree - i) = 0 := by
      by_contra hc'
      have := h_ideal_hyp_4 _ hc'
      omega
    rw [this, mul_zero]

lemma convex_measure_eq_lem_188 (R : ℤ → ℂ) (N : ℕ) (h1 : ∀ n < 0, R n = 0) (h2 : ∀ n : ℤ, N ≤ n → R n = 0) :
    ∃ Q : ℂ[X], coeff_deg_sum_mem_lem Q = R := by
  classical
  refine ⟨∑ i ∈ Finset.range N, C (R i) * X ^ i, funext fun n => ?_⟩
  unfold coeff_deg_sum_mem_lem
  split_ifs with hn
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · congr; omega
    · rw [Finset.mem_range] at h
      exact (h2 n (by omega)).symm
  · exact (h1 n (by omega)).symm

lemma convex_measure_ne_zero_lem_96 {j : ℕ} {y : ℂ⸨X⸩} (h : CoreArithmeticEchelonNs2 j y) : y ≠ 0 ∧ y.order = -(j : ℤ) := by
  have coeff_ne_zero_of_val_lem : y ≠ 0 := by
    intro h0
    have := h.1
    rw [h0] at this
    simp at this
  refine ⟨coeff_ne_zero_of_val_lem, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero (by rw [h.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push_neg at hlt
  have hl := HahnSeries.leadingCoeff_ne_zero.mpr coeff_ne_zero_of_val_lem
  rw [HahnSeries.leadingCoeff_eq] at hl
  exact hl (h.2 _ hlt)

lemma convex_measure_eq_lem_3140 {x : ℂ⸨X⸩} (hx : x ≠ 0) (m : ℤ) : (x ^ m).order = m * x.order := by
  have key : ∀ n : ℕ, (x ^ n).order = n * x.order := fun n => by
    simp [HahnSeries.order_pow, nsmul_eq_mul]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using key n
  · rw [zpow_neg, zpow_natCast]
    have hp : x ^ n ≠ 0 := pow_ne_zero _ hx
    have h1 := HahnSeries.order_mul hp (inv_ne_zero hp)
    rw [mul_inv_cancel₀ hp, HahnSeries.order_one, key n] at h1
    push_cast
    linarith

section
variable {p : ℂ⸨X⸩}

lemma coeff_sum_mem_lem_48 (Z W : ℂ⸨X⸩) : sig p (Z - W) = sig p Z - sig p W := by
  funext n
  simp [sig, sub_mul, HahnSeries.coeff_sub]
  ring

lemma sum_mem_lem_48 {ι : Type} (s : Finset ι) (Z : ι → ℂ⸨X⸩) :
    sig p (∑ i ∈ s, Z i) = ∑ i ∈ s, sig p (Z i) := by
  funext n
  simp [sig, Finset.sum_mul, HahnSeries.coeff_sum, Finset.sum_apply]

lemma coeff_eq_lem_682 (c : ℂ) (Z : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * Z).coeff n = c * Z.coeff n := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

lemma convex_measure_eq_lem_6044 (c : ℂ) (W : ℂ⸨X⸩) (n : ℤ) :
    sig p (algebraMap ℂ ℂ⸨X⸩ c * W) n = c * sig p W n := by
  unfold sig
  rw [mul_assoc, coeff_eq_lem_682]
  ring

lemma convex_measure_eq_lem_5354 (hp : p ≠ 0) (i : ℕ) (Z : ℂ⸨X⸩) (n : ℤ) :
    sig p (p ^ i * Z) n = sig p Z (n - i) := by
  unfold sig
  rw [mul_comm (p ^ i) Z, mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]
  congr 4
  ring

lemma poly_exists_lem_2 (hp : p ≠ 0) (P : ℂ[X]) (Z : ℂ⸨X⸩) : sig p (aeval p P * Z) = conv P (sig p Z) := by
  funext n
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, sum_mem_lem_48, Finset.sum_apply]
  unfold conv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc, convex_measure_eq_lem_6044, convex_measure_eq_lem_5354 hp]

lemma convex_measure_eq_zero_lem_904 {k : ℕ} (hp : p ≠ 0) (hk : 0 < k) (h_step_hyp_30152 : p.order = -(k : ℤ)) (Z : ℂ⸨X⸩) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → sig p Z n = 0 := by
  by_cases IsConvexMeasureExistsPred82 : Z = 0
  · exact ⟨0, fun n _ => by simp [sig, IsConvexMeasureExistsPred82]⟩
  refine ⟨(-Z.order).toNat, fun n hn => ?_⟩
  unfold sig
  rw [neg_eq_zero]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul IsConvexMeasureExistsPred82 (zpow_ne_zero _ hp), convex_measure_eq_lem_3140 hp, h_step_hyp_30152]
  have schemes_curves_mem_lem_272 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : -Z.order ≤ n := by omega
  have h1 : 0 ≤ n := by omega
  have : (n + 1) * 1 ≤ (n + 1) * (k : ℤ) := mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 (by omega)
  nlinarith

lemma convex_measure_eq_zero_of_coeff_lem {A : Subalgebra ℂ ℂ⸨X⸩} {ω : ℂ⸨X⸩} (h_step_hyp_53576 : p ∈ A)
    (hω : ∀ y ∈ A, (y * ω).coeff (-1) = 0) {y : ℂ⸨X⸩} (hy : y ∈ A) {n : ℤ} (hn : n < 0) :
    sig p (y * ω) n = 0 := by
  unfold sig
  obtain ⟨t, ht⟩ : ∃ t : ℕ, -n - 1 = t := ⟨(-n - 1).toNat, by omega⟩
  rw [ht, zpow_natCast, neg_eq_zero, mul_right_comm]
  exact hω _ (A.mul_mem hy (A.pow_mem h_step_hyp_53576 t))

end

lemma polynomial_rings_eq_lem_2114 {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have := (Filter.eventually_cofinite.mp h).infinite_compl
  simpa [Set.compl_setOf] using this

lemma ncard_eventually_lem_2 (fl : IsSeparableNatDegEventuallyPred) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : CoreArithmeticEchelonNs A γ)
    (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) :
    ∀ᶠ T in cofinite, (matrix_linear_nonempty_lem_12 φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := fl A γ k φ f hA hk hφ hf
  obtain ⟨hsep, core_arithmetic_eq_lem_7230⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hT => ?_
  obtain ⟨-, IsPolyCoeffNatDegLePred6, hbij⟩ := core_arithmetic_eq_lem_7230 T
  rw [(hbij hT).ncard_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Polynomial.card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), IsPolyCoeffNatDegLePred6]

lemma trace (tr : IsNcardCoeffSumExistsPred) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} (hA : CoreArithmeticEchelonNs A γ)
    (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (y : A) :
    ∃ Q : ℂ[X], (∀ T, (matrix_linear_nonempty_lem_12 φ T).ncard = k → ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x y = Q.eval T) ∧
      sig φ.1 (y.1 * deriv_sum_eq_of_coeff_lem φ.1) = coeff_deg_sum_mem_lem Q := by
  obtain ⟨Q, h1, h2⟩ := tr A γ k φ f y hA hk hφ hf
  refine ⟨Q, h1, funext fun n => ?_⟩
  simp only [sig, coeff_deg_sum_mem_lem, h2 n]
  split_ifs <;> simp

lemma matrix_linear_eq_zero_lem_812 {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (hA : CoreArithmeticEchelonNs A γ) (hk : 0 < k)
    {p : ℂ⸨X⸩} (hp : CoreArithmeticEchelonNs2 k p) (w : ℂ⸨X⸩)
    (h : ∀ y ∈ A, ∀ m : ℤ, (w * y * p ^ m).coeff (-1) = 0) : w = 0 := by
  by_contra hw
  obtain ⟨hp0, hpo⟩ := convex_measure_ne_zero_lem_96 hp
  set o := w.order with ho
  set M : ℕ := o.natAbs + 2 * γ with hM
  have schemes_curves_mem_lem_272 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have habs : (o.natAbs : ℤ) = |o| := Int.natCast_natAbs o
  have h_abs_le_hyp_136 : -|o| ≤ o := neg_abs_le o
  have h_ne_zero_hyp_806 : (M : ℤ) = |o| + 2 * γ := by rw [hM]; push_cast; ring
  have prop_fld_1538 : (0 : ℤ) ≤ M := by positivity
  have hMk : (M : ℤ) ≤ k * M := by nlinarith
  have hj : 0 ≤ 1 + o + k * M := by nlinarith [abs_nonneg o]
  have hj2 : ((2 * γ : ℕ) : ℤ) ≤ 1 + o + k * M := by push_cast; nlinarith [abs_nonneg o]
  obtain ⟨y, hyA, hy⟩ := (convexMeasureDef_662.2 A γ hA).1 (1 + o + k * M).toNat (by omega)
  obtain ⟨hy0, hyo⟩ := convex_measure_ne_zero_lem_96 hy
  have polynomial_rings_eq_lem_1442 : p ^ (-(M : ℤ)) ≠ 0 := zpow_ne_zero _ hp0
  have hu0 : y * p ^ (-(M : ℤ)) ≠ 0 := mul_ne_zero hy0 polynomial_rings_eq_lem_1442
  have h_step_hyp_30152 : w.order + (y * p ^ (-(M : ℤ))).order = -1 := by
    rw [HahnSeries.order_mul hy0 polynomial_rings_eq_lem_1442, convex_measure_eq_lem_3140 hp0, hyo, hpo, Int.toNat_of_nonneg hj]
    ring
  have hc := HahnSeries.coeff_mul_order_add_order w (y * p ^ (-(M : ℤ)))
  rw [h_step_hyp_30152, ← mul_assoc, h y hyA _] at hc
  exact mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hw)
    (HahnSeries.leadingCoeff_ne_zero.mpr hu0) hc.symm

lemma ideal_exists_of_prime_lem : IsCoreArithmeticEqPred1968 := by
  intro e tr A γ k φ f ω hA hk hφ hf
  classical
  obtain ⟨h_ne_zero_hyp_34, h_step_hyp_49866⟩ := convex_measure_ne_zero_lem_96 hφ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := ncard_eventually_lem_2 e.val_fld_3280 hA hk hφ hf
  have hφA : φ.1 ∈ A := φ.2
  refine ⟨fun hω => ⟨?_, ?_⟩, ?_⟩
  · intro D hD
    obtain ⟨b, c, hb, hc, h_step_hyp_9926⟩ := hD
    have hD0 : D ≠ 0 := by
      obtain ⟨⟨D₀, ⟨h_eq_hyp_9452, h_eq_hyp_3386⟩, -⟩, -, h3, -⟩ := e.val_fld_4598 A γ k φ f hA hk hφ hf
      obtain ⟨c', hc', h'⟩ := h3 D₀ b h_eq_hyp_3386 hb
      intro hDz
      have h0 : C c' * D₀ = 0 := polynomial_rings_eq_lem_2114 ((h_step_hyp_9926.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun T hT => by
        rw [eval_mul, eval_C, ← h' T hT.2, hT.1, hDz]
        simp)
      rcases mul_eq_zero.mp h0 with h | h
      · exact hc' (Polynomial.C_eq_zero.mp h)
      · exact h_eq_hyp_9452.ne_zero h
    choose SchemesCurvesNs116 h_le_hyp_8810 h_step_hyp_25560 using fun y : A => trace tr hA hk hφ hf y
    let G : Matrix (Fin k) (Fin k) ℂ[X] := Matrix.of fun i i' => SchemesCurvesNs116 (b i * b i')
    have diff_det_eq_of_matrix_lem_6 : G.det = C c * D := polynomial_rings_eq_lem_2114 ((h_step_hyp_9926.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun T hT => by
      rw [eval_mul, eval_C, ← hT.1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      unfold matrixMatrixDef_4
      congr 1
      ext i i'
      simp only [G, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom]
      rw [← h_le_hyp_8810 _ T hT.2]
      simp_rw [map_mul])
    have core_arithmetic_eq_lem_15176 : ∀ i, ∃ V : ℂ[X], coeff_deg_sum_mem_lem V = sig φ.1 ((b i).1 * ω) := fun i => by
      obtain ⟨N, hN⟩ := convex_measure_eq_zero_lem_904 h_ne_zero_hyp_34 hk h_step_hyp_49866 ((b i).1 * ω)
      exact convex_measure_eq_lem_188 _ N (fun n hn => convex_measure_eq_zero_of_coeff_lem hφA hω (b i).2 hn) hN
    choose v core_arithmetic_eq_lem_15176 using core_arithmetic_eq_lem_15176
    let p : Fin k → ℂ[X] := C c⁻¹ • Matrix.vecMul v G.adjugate
    have h_dvd_hyp_36 : ∀ i, ∑ i', p i' * G i' i = D * v i := by
      intro i
      have h1 : Matrix.vecMul p G = D • v := by
        simp only [p, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6,
          Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul]
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have := congrFun h1 i
      simpa [Matrix.vecMul, dotProduct] using this
    refine ⟨∑ i, aeval φ (p i) * b i, hD0, ?_⟩
    have ha : ((∑ i, aeval φ (p i) * b i : A) : ℂ⸨X⸩) = ∑ i, aeval φ.1 (p i) * (b i).1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    rw [ha, Polynomial.aeval_subalgebra_coe, ← sub_eq_zero]
    set w := (∑ i, aeval φ.1 (p i) * (b i).1) * deriv_sum_eq_of_coeff_lem φ.1 - aeval φ.1 D * ω with hw
    have hwb : ∀ i, sig φ.1 (w * (b i).1) = 0 := by
      intro i
      have e1 : w * (b i).1 = ∑ i', aeval φ.1 (p i') * ((b i' * b i).1 * deriv_sum_eq_of_coeff_lem φ.1)
          - aeval φ.1 D * ((b i).1 * ω) := by
        rw [hw, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Subalgebra.coe_mul]
          ring
        · ring
      have e2 : ∀ i', sig φ.1 (aeval φ.1 (p i') * ((b i' * b i).1 * deriv_sum_eq_of_coeff_lem φ.1)) =
          coeff_deg_sum_mem_lem (p i' * G i' i) := by
        intro i'
        rw [poly_exists_lem_2 h_ne_zero_hyp_34, h_step_hyp_25560, coeff_nat_deg_abs_mem_lem]
        try rfl
      rw [e1, coeff_sum_mem_lem_48, sum_mem_lem_48, Finset.sum_congr rfl fun i' _ => e2 i', ← sum_mem_lem_830, h_dvd_hyp_36,
        poly_exists_lem_2 h_ne_zero_hyp_34, ← core_arithmetic_eq_lem_15176 i, coeff_nat_deg_abs_mem_lem, sub_self]
    apply matrix_linear_eq_zero_lem_812 e.val_fld_2382 hA hk hφ
    intro y hy m
    obtain ⟨q, hq, -⟩ := hb ⟨y, hy⟩
    have hy' : y = ∑ j, aeval φ.1 (q j) * (b j).1 := by
      have := congrArg Subtype.val hq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      refine Eq.trans this ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe]
    have hs : sig φ.1 (w * y) = 0 := by
      rw [hy', Finset.mul_sum, sum_mem_lem_48]
      apply Finset.sum_eq_zero
      intro j _
      rw [show w * (aeval φ.1 (q j) * (b j).1) = aeval φ.1 (q j) * (w * (b j).1) by ring,
        poly_exists_lem_2 h_ne_zero_hyp_34, hwb j, convex_measure_ne_zero_lem_142]
    have h2 := congrFun hs (-m - 1)
    simp only [sig, Pi.zero_apply, neg_eq_zero] at h2
    rwa [show -(-m - 1) - 1 = m by ring] at h2
  · rintro a D y ⟨hD0, hrep⟩
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (y * a)
    obtain ⟨N, hN⟩ := convex_measure_eq_zero_lem_904 h_ne_zero_hyp_34 hk h_step_hyp_49866 (y.1 * ω)
    obtain ⟨Q, hQ⟩ := convex_measure_eq_lem_188 (sig φ.1 (y.1 * ω)) N (fun n hn => convex_measure_eq_zero_of_coeff_lem hφA hω y.2 hn) hN
    have e1 : (y * a).1 * deriv_sum_eq_of_coeff_lem φ.1 = aeval φ.1 D * (y.1 * ω) := by
      rw [Subalgebra.coe_mul, mul_assoc, hrep]
      ring
    have h_step_hyp_26068 : P = D * Q := convex_measure_eq_lem_6694 (by rw [← hP2, e1, poly_exists_lem_2 h_ne_zero_hyp_34, ← hQ, coeff_nat_deg_abs_mem_lem])
    refine ⟨Q, ?_, ?_⟩
    · have h0 := congrFun hQ 0
      simp only [coeff_deg_sum_mem_lem, le_refl, if_true, sig] at h0
      rw [div_eq_mul_inv, ← zpow_neg_one]
      simpa using h0
    · refine matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun T hT => ?_
      rw [← eval_mul, ← h_step_hyp_26068, ← hP1 T hT]
      simp_rw [map_mul]
  · rintro a D ⟨hD0, hrep⟩ h_step_hyp_21532 y hy
    rw [Polynomial.aeval_subalgebra_coe] at hrep
    obtain ⟨Q, hQ⟩ := h_step_hyp_21532 ⟨y, hy⟩
    obtain ⟨P, hP1, hP2⟩ := trace tr hA hk hφ hf (⟨y, hy⟩ * a)
    have h_step_hyp_26068 : P = D * Q := polynomial_rings_eq_lem_2114 ((matrix_linear_eq_of_mvpoly_poly_lem_12.and hQ).mono fun T hT => by
      rw [eval_mul, ← hT.2, ← hP1 T hT.1]
      simp_rw [map_mul])
    have e1 : ((⟨y, hy⟩ * a : A) : ℂ⸨X⸩) * deriv_sum_eq_of_coeff_lem φ.1 = aeval φ.1 D * (y * ω) := by
      show y * a.1 * deriv_sum_eq_of_coeff_lem φ.1 = _
      rw [mul_assoc, hrep]
      ring
    obtain ⟨N, hN⟩ := convex_measure_eq_zero_lem_904 h_ne_zero_hyp_34 hk h_step_hyp_49866 (y * ω)
    have hz : sig φ.1 (y * ω) - coeff_deg_sum_mem_lem Q = 0 := by
      apply convex_measure_eq_zero_lem_96 hD0 (max (N : ℤ) ((Q.natDegree : ℤ) + 1))
      · intro n hn
        simp only [Pi.sub_apply]
        rw [hN n (by omega), poly_coeff_nat_deg_eq_zero_lem_6 Q (by omega), sub_zero]
      · rw [convex_measure_eq_zero_lem_194, ← poly_exists_lem_2 h_ne_zero_hyp_34, ← e1, hP2, coeff_nat_deg_abs_mem_lem, h_step_hyp_26068, sub_self]
    have h1 := congrFun hz (-1)
    simp only [Pi.sub_apply, Pi.zero_apply, nat_deg_eq_zero_lem_26 Q (show (-1 : ℤ) < 0 by norm_num), sub_zero,
      sig] at h1
    simpa using h1

end ConvexMeasureNs1186


theorem ConvexMeasureNs1186 : IsCoreArithmeticEqPred1968 := by
  exact Arithmetic2.MilnorWood.WittSubspaceLawsNs2.ConvexMeasureNs1186.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
