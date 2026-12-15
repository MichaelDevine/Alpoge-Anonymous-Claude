import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.AbelianHeights.UAbelianHeights652
import Proofs.AbelianHeights.AbelianHeightsNs332MatrixLinearNe
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.CoreArithmetic.CoreArithmeticNs4012CoreArithmeticEq
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640

def IsDetNormNeZeroPred2 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (CoreArithmeticNs2748 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖wittSubspaceDef_1026 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

lemma lin_indep_det_exists_of_matrix_lem {l : ℂ} (Λ : AbelianHeightsNs22 l) : Λ.M.det ≠ 0 := by
  intro hd
  rw [Matrix.det_fin_two] at hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ)) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.prop_fld_1538, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₁ * this
  have e2 : ((-(Λ.M 1 0 : ℝ)) : ℂ) * Λ.L1.ω₁ + ((Λ.M 0 0 : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.prop_fld_1538, Λ.hM1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [hd]; simp
    push_cast at this ⊢
    linear_combination Λ.L2.ω₂ * this
  have core_arithmetic_le_lem_4728 := LinearIndependent.pair_iff.mp Λ.L1.indep (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ))
    (by simpa [Complex.real_smul] using e1)
  have core_arithmetic_le_lem_2850 := LinearIndependent.pair_iff.mp Λ.L1.indep (-(Λ.M 1 0 : ℝ)) (Λ.M 0 0 : ℝ)
    (by simpa [Complex.real_smul] using e2)
  have h_step_hyp_49946 : Λ.M 0 0 = 0 := by exact_mod_cast core_arithmetic_le_lem_2850.2
  have matrix_linear_le_lem_662 : Λ.M 0 1 = 0 := by have := core_arithmetic_le_lem_4728.2; simp at this; exact_mod_cast this
  have hω := matrix_linear_ne_zero_lem_44 Λ.L1
  apply hω
  rw [Λ.prop_fld_1538, h_step_hyp_49946, matrix_linear_le_lem_662]
  simp

lemma convex_measure_le_lem_744 {l : ℂ} (Λ : AbelianHeightsNs22 l) : 0 < Λ.N := Int.natAbs_pos.mpr (lin_indep_det_exists_of_matrix_lem Λ)

lemma det_norm_abs_le_lem {l : ℂ} (Λ : AbelianHeightsNs22 l) : (Λ.N : ℝ) = |(Λ.M.det : ℝ)| := by
  rw [AbelianHeightsNs22.N, Nat.cast_natAbs, Int.cast_abs]

lemma det_norm_le_lem_4 {l : ℂ} (Λ : AbelianHeightsNs22 l) : ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖ := by
  have hmem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ∈ Λ.L1.lattice := by
    apply PeriodPair.mem_lattice.mpr
    refine ⟨Λ.M 1 1, -Λ.M 0 1, ?_⟩
    rw [Λ.prop_fld_1538, Λ.hM1, Matrix.det_fin_two]
    push_cast
    ring
  have coeff_ne_zero_of_val_lem : ((Λ.M.det : ℤ) : ℂ) * Λ.L2.ω₁ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast lin_indep_det_exists_of_matrix_lem Λ) (matrix_linear_ne_zero_lem_44 Λ.L2)
  have := (core_arithmetic_eq_lem_8138 Λ.L1 Λ.sum_eq_zero_of_det_lem).2 _ hmem coeff_ne_zero_of_val_lem
  rw [norm_mul, Complex.norm_intCast, ← det_norm_abs_le_lem] at this
  exact this

lemma abelian_heights_mem_lem_34 (L : PeriodPair) (k : ℕ) (hk : 2 ≤ k) : L.ω₁ / k ∉ L.lattice := by
  intro h
  have h' : ((1 / k : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
    convert h using 1; push_cast; ring
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
  have hk' : ((1 / k : ℚ)).den = k := by
    rw [one_div, Rat.inv_natCast_den]; simp; omega
  omega

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640

lemma abelian_heights_prop_lem_562 (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) {l : ℂ} (Λ : AbelianHeightsNs22 l) (z : ℂ) (hz : z ∉ Λ.L1.lattice) :
    (CoreArithmeticNs2748 l).toAffine.Nonsingular (U.abelianHeightsDef_238 Λ.L1 (polynomial_rings_le_lem_2 l) z) (U.derivDef_122 Λ.L1 z) := by
  have coeff_ne_zero_of_val_lem : U.abelianHeightsDef_532 Λ.L1 (polynomial_rings_le_lem_2 l) (U.abelianHeightsDef_652 Λ.L1 (polynomial_rings_le_lem_2 l)) z ≠ 0 :=
    fun h => hz (((polynomial_rings_le_lem_644 Λ.L1 (polynomial_rings_le_lem_2 l)).2.1 z).mp h)
  rw [← U.abelian_heights_eq_lem_2520 Λ.L1 l Λ.logExpDef_12]
  unfold U.abelianHeightsDef_532 at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with h
  · exact h.2
  · exact absurd rfl coeff_ne_zero_of_val_lem

lemma abelian_heights_ne_zero_lem_288 (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) (h_step_hyp_10898 : U.IsAbelianHeightsExistsPred8) {l : ℂ} (Λ : AbelianHeightsNs22 l) : l ≠ 0 ∧ l ≠ 1 := by
  constructor
  · intro hl
    obtain ⟨z, hz, witt_subspace_prop_lem_538⟩ := h_step_hyp_10898 Λ.L1 (polynomial_rings_le_lem_2 l / 3)
    have h := abelian_heights_prop_lem_562 polynomial_rings_le_lem_644 Λ z hz
    have hx : U.abelianHeightsDef_238 Λ.L1 (polynomial_rings_le_lem_2 l) z = 0 := by simp [U.abelianHeightsDef_238, witt_subspace_prop_lem_538]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.derivDef_122 Λ.L1 z ^ 2 = 0 := by linear_combination he
    exact hy (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro hl
    obtain ⟨z, hz, witt_subspace_prop_lem_538⟩ := h_step_hyp_10898 Λ.L1 (polynomial_rings_le_lem_2 l / 3 + 1)
    have h := abelian_heights_prop_lem_562 polynomial_rings_le_lem_644 Λ z hz
    have hx : U.abelianHeightsDef_238 Λ.L1 (polynomial_rings_le_lem_2 l) z = 1 := by simp [U.abelianHeightsDef_238, witt_subspace_prop_lem_538]
    rw [hx] at h
    subst hl
    rw [WeierstrassCurve.Affine.nonsingular_iff'] at h
    simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at h
    obtain ⟨he, hy⟩ := h
    rw [WeierstrassCurve.Affine.equation_iff'] at he
    have : U.derivDef_122 Λ.L1 z ^ 2 = 0 := by linear_combination he
    have hy0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rcases hy with hy | hy
    · norm_num at hy
    · exact hy hy0

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640

lemma norm_le_lem_1058 (L : PeriodPair) (hL : CombinatoricsGraphNs10 L) :
    ∀ w ∈ L.lattice, ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
  intro w hw
  by_cases h0 : w = 0
  · simp [h0]
  · have hs := (core_arithmetic_eq_lem_8138 L hL).2 w hw h0
    have h1 : ‖w‖ - ‖L.ω₁ / 10‖ ≤ ‖L.ω₁ / 10 - w‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le w _
    have h2 : ‖L.ω₁ / 10‖ = ‖L.ω₁‖ / 10 := by simp
    rw [h2] at h1 ⊢
    linarith [norm_nonneg L.ω₁]

lemma norm_le_lem_116 (val_fld_1626 : IsDetNormNeZeroPred2) (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) (h_step_hyp_10898 : U.IsAbelianHeightsExistsPred8) {l : ℂ} (Λ : AbelianHeightsNs22 l) :
    ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ := by
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 polynomial_rings_le_lem_644 h_step_hyp_10898 Λ
  set L := Λ.L1 with h_log_abs_hyp_20
  set z : ℂ := L.ω₁ / ((10 : ℕ) : ℂ) with hz
  have h_mem_hyp_3538 : z ∉ L.lattice := abelian_heights_mem_lem_34 L 10 (by norm_num)
  set P := U.abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (U.abelianHeightsDef_652 L (polynomial_rings_le_lem_2 l)) z with hP
  have det_exists_lem_30 := (polynomial_rings_le_lem_644 L (polynomial_rings_le_lem_2 l)).2.1
  have hP0 : P ≠ 0 := fun h => h_mem_hyp_3538 ((det_exists_lem_30 z).mp h)
  have h_step_hyp_48100 : (10 : ℕ) • P = 0 := by
    let φ : ℂ →+ (U.abelianHeightsDef_652 L (polynomial_rings_le_lem_2 l)).toAffine.Point :=
      AddMonoidHom.mk' (U.abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (U.abelianHeightsDef_652 L (polynomial_rings_le_lem_2 l))) (polynomial_rings_le_lem_644 L (polynomial_rings_le_lem_2 l)).1
    have e : (10 : ℕ) • P = φ ((10 : ℕ) • z) := by rw [map_nsmul]; rfl
    rw [e]
    have complexAnalyticDef_58 : (10 : ℕ) • z = L.ω₁ := by
      rw [nsmul_eq_mul, hz]; field_simp
    rw [complexAnalyticDef_58]
    exact (det_exists_lem_30 L.ω₁).mpr L.ω₁_mem_lattice
  have hxP : wittSubspaceDef_1026 P = U.abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z := by
    have h_le_hyp_6594 := hP0
    simp only [hP, U.abelianHeightsDef_532] at h_le_hyp_6594 ⊢
    split_ifs at h_le_hyp_6594 ⊢ with h
    · rfl
    · exact absurd rfl h_le_hyp_6594
  have h_step_hyp_59368 : ∀ (T : (U.abelianHeightsDef_652 L (polynomial_rings_le_lem_2 l)).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖wittSubspaceDef_1026 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ := by
    rw [U.abelian_heights_eq_lem_2520 L l Λ.logExpDef_12]; exact val_fld_1626 l h_ne_zero_hyp_608 val_fld_1682
  have hx := h_step_hyp_59368 P 10 (by norm_num) h_step_hyp_48100 hP0
  rw [hxP] at hx
  have h_le_hyp_8876 : z = L.ω₁ / 10 := by rw [hz]; norm_num
  have hA := (abelian_heights_eq_lem_2174 L Λ.sum_eq_zero_of_det_lem z (by rw [h_le_hyp_8876]; exact div_ne_zero (matrix_linear_ne_zero_lem_44 L) (by norm_num))
    (by rw [h_le_hyp_8876]; exact norm_le_lem_1058 L Λ.sum_eq_zero_of_det_lem)).2.2
  have ha : ‖z / L.ω₁‖ = 1 / 10 := by
    have e : L.ω₁ / 10 / L.ω₁ = 1 / 10 := by field_simp [matrix_linear_ne_zero_lem_44 L]
    rw [h_le_hyp_8876, e]; norm_num
  rw [ha] at hA
  have hmax : max (1 / 10 : ℝ) ((1 / 10) ^ 2) = 1 / 10 := by norm_num
  rw [hmax] at hA
  have h_step_hyp_2520 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 L)
  set q := ‖L.ω₁‖⁻¹ ^ 2 with hq
  have hinv : ‖1 / z ^ 2‖ = 100 * q := by
    rw [h_le_hyp_8876, hq, norm_div, norm_one, norm_pow, norm_div]
    simp only [Complex.norm_ofNat]
    field_simp
    norm_num
  have hwp : PeriodPair.weierstrassP L z = U.abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z + polynomial_rings_le_lem_2 l / 3 := by
    simp [U.abelianHeightsDef_238]
  have matrix_linear_eq_lem_2406 : ‖polynomial_rings_le_lem_2 l / 3‖ ≤ (1 + ‖l‖) / 3 := by
    rw [norm_div, Complex.norm_ofNat, polynomial_rings_le_lem_2, norm_neg]
    gcongr
    exact (norm_add_le _ _).trans (by simp)
  have det_eq_lem_342 : ‖1 / z ^ 2‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖PeriodPair.weierstrassP L z‖ := by
    have := norm_sub_le (PeriodPair.weierstrassP L z) (PeriodPair.weierstrassP L z - 1 / z ^ 2)
    rw [sub_sub_cancel] at this
    linarith
  have h_norm_le_hyp_108 : ‖PeriodPair.weierstrassP L z‖ ≤ ‖U.abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z‖ + ‖polynomial_rings_le_lem_2 l / 3‖ := by
    rw [hwp]; exact norm_add_le _ _
  have hm1 : 1 ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  rw [hinv] at det_eq_lem_342
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := by positivity
  norm_num at hx
  nlinarith

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

theorem AbelianHeightsNs332.exp_le_lem_60 (val_fld_1626 : IsDetNormNeZeroPred2) (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) (h_step_hyp_10898 : U.IsAbelianHeightsExistsPred8) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred6 := fun _ Λ =>
  ⟨norm_le_lem_116 val_fld_1626 polynomial_rings_le_lem_644 h_step_hyp_10898 Λ, det_norm_le_lem_4 Λ⟩

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640 NumberField

lemma log_exp_abs_le_lem_8 (t : ℝ) : max 1 t ≤ Real.exp t.posLog := by
  rcases le_or_gt t 1 with h | h
  · rw [max_eq_left h]; exact Real.one_le_exp Real.posLog_nonneg
  · rw [max_eq_right h.le]
    have h1 : Real.log t ≤ t.posLog := by simp [Real.posLog_def]
    calc t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp t.posLog := Real.exp_le_exp.mpr h1

lemma log_height_exp_norm_le_lem {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (x : K) :
    max 1 ‖ι x‖ ≤ Real.exp (Height.logHeight₁ x) := by
  refine (log_exp_abs_le_lem_8 _).trans (Real.exp_le_exp.mpr ?_)
  rw [NumberField.logHeight₁_eq]
  set v := InfinitePlace.mk ι
  have core_arithmetic_eq_lem_15176 : v x = ‖ι x‖ := InfinitePlace.apply ι x
  have h1 : (v.mult : ℝ) * (v x).posLog ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * (w x).posLog :=
    Finset.single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * (w x).posLog)
      (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have h2 : 0 ≤ ∑ᶠ w : FinitePlace K, (w x).posLog := finsum_nonneg fun _ => Real.posLog_nonneg
  have h3 : (v x).posLog ≤ (v.mult : ℝ) * (v x).posLog :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  rw [← core_arithmetic_eq_lem_15176]
  linarith

lemma exp_le_lem_488 (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ Real.exp (2 * t)) : a ≤ Real.exp t := by
  have e : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e] at h
  exact (pow_le_pow_iff_left₀ ha (Real.exp_pos t).le two_ne_zero).mp h

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

theorem AbelianHeightsNs332.abelian_heights_eq_lem_1816 (val_fld_1626 : IsDetNormNeZeroPred2) (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) (h_step_hyp_10898 : U.IsAbelianHeightsExistsPred8) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsExpNormLePred4 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  obtain ⟨hl, _, _, hd, prop_fld_20⟩ := H
  have h_lt_hyp_842 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := AbelianHeightsNs446.G.LogHeightFinrankStruct12 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast convex_measure_le_lem_744 Λ
  have h_eq_hyp_1320 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have infPlaceFinPlaceDiscrDef : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast prop_fld_20
  have hm : max 1 ‖l‖ ≤ Real.exp (ℓ / 3000) := by
    rw [← hl]
    refine (log_height_exp_norm_le_lem ι l1).trans (Real.exp_le_exp.mpr ?_)
    rw [hb]
    have hg0 : 0 ≤ affineHeight l1 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have h_abs_le_hyp_192 : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    have core_arithmetic_eq_lem_23628 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by
      have hg0 : 0 ≤ affineHeight l1 := by
        by_contra hc; push Not at hc; nlinarith
      nlinarith
    calc (Λ.N : ℝ) ≤ 6 * Λ.N := by linarith
      _ = Real.exp (Real.log (6 * (Λ.N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (ℓ / 26000) := Real.exp_le_exp.mpr core_arithmetic_eq_lem_23628
  have hA := norm_le_lem_116 val_fld_1626 polynomial_rings_le_lem_644 h_step_hyp_10898 Λ
  have h_step_hyp_2520 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 Λ.L1)
  have h_norm_lt_hyp_14 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 Λ.L2)
  have h21 : (21 : ℝ) ≤ Real.exp (ℓ / 100) := by
    have := Real.add_one_le_exp (ℓ / 100); linarith
  have polynomial_rings_eq_lem_774 : ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 100) * Real.exp (ℓ / 3000) :=
    hA.trans (mul_le_mul h21 hm (by positivity) (by positivity))
  have hN := det_norm_le_lem_4 Λ
  have hinv : ‖Λ.L2.ω₁‖⁻¹ ≤ Λ.N * ‖Λ.L1.ω₁‖⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h_norm_lt_hyp_14, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h_step_hyp_2520]
    linarith
  refine ⟨exp_le_lem_488 _ _ (by positivity) ?_, exp_le_lem_488 _ _ (by positivity) ?_⟩
  · refine polynomial_rings_eq_lem_774.trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have hs : ‖Λ.L2.ω₁‖⁻¹ ^ 2 ≤ (Λ.N : ℝ) ^ 2 * ‖Λ.L1.ω₁‖⁻¹ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinv 2
    have hN2 : (Λ.N : ℝ) ^ 2 ≤ Real.exp (ℓ / 26000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h_abs_le_hyp_192 2
    refine hs.trans ((mul_le_mul hN2 polynomial_rings_eq_lem_774 (by positivity) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640 NumberField

lemma norm_exists_lem_74 (L : PeriodPair) (z : ℂ) :
    ∃ polynomial_rings_lt_lem_158 ∈ L.lattice, ∀ w ∈ L.lattice, ‖z - polynomial_rings_lt_lem_158‖ ≤ ‖z - w‖ := by
  obtain ⟨y, hy, hd⟩ := L.isClosed_lattice.exists_infDist_eq_dist
    ⟨0, L.lattice.zero_mem⟩ z
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

lemma norm_le_lem_274 (L : PeriodPair) (hL : CombinatoricsGraphNs10 L) (z : ℂ)
    (hR : ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖z - w‖) :
    ‖PeriodPair.weierstrassP L z‖ ≤ (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 := by
  obtain ⟨polynomial_rings_lt_lem_158, hw0, artin_galois_exists_of_submodule_matrix_lem⟩ := norm_exists_lem_74 L z
  have h_step_hyp_2520 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 L)
  set z' := z - polynomial_rings_lt_lem_158
  have hper : PeriodPair.weierstrassP L z = PeriodPair.weierstrassP L z' :=
    (L.weierstrassP_sub_coe z ⟨polynomial_rings_lt_lem_158, hw0⟩).symm
  have h_norm_le_hyp_16 : ‖L.ω₁‖ ≤ ‖z'‖ := hR polynomial_rings_lt_lem_158 hw0
  have hz' : z' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le h_step_hyp_2520 h_norm_le_hyp_16)
  have polynomial_rings_eq_lem_148 : ∀ w ∈ L.lattice, ‖z'‖ ≤ ‖z' - w‖ := by
    intro w hw
    have := artin_galois_exists_of_submodule_matrix_lem (polynomial_rings_lt_lem_158 + w) (L.lattice.add_mem hw0 hw)
    rw [show z - (polynomial_rings_lt_lem_158 + w) = z' - w by simp [z']; ring] at this
    exact this
  obtain ⟨_, ha, hwp⟩ := abelian_heights_eq_lem_2174 L hL z' hz' polynomial_rings_eq_lem_148
  have hT : 1 ≤ ‖L.ω₂ / L.ω₁‖ := hL.2.2
  set a := ‖z' / L.ω₁‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hmax : max a (a ^ 2) ≤ ‖L.ω₂ / L.ω₁‖ ^ 2 := by
    apply max_le
    · nlinarith
    · exact pow_le_pow_left₀ ha0 ha 2
  have hinv : ‖1 / z' ^ 2‖ ≤ ‖L.ω₁‖⁻¹ ^ 2 := by
    rw [norm_div, norm_one, norm_pow, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h_step_hyp_2520 h_norm_le_hyp_16) 2
  have hq : 0 ≤ ‖L.ω₁‖⁻¹ ^ 2 := by positivity
  have det_eq_lem_342 : ‖PeriodPair.weierstrassP L z'‖ ≤
      ‖PeriodPair.weierstrassP L z' - 1 / z' ^ 2‖ + ‖1 / z' ^ 2‖ := by
    have := norm_add_le (PeriodPair.weierstrassP L z' - 1 / z' ^ 2) (1 / z' ^ 2)
    rwa [sub_add_cancel] at this
  rw [hper]
  have h_step_hyp_37906 : 252 * max a (a ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 ≤
      252 * ‖L.ω₂ / L.ω₁‖ ^ 2 * ‖L.ω₁‖⁻¹ ^ 2 := by gcongr
  nlinarith

lemma abs_le_lem_116 (n : ℤ) : (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - n| := by
  rcases le_or_gt n 0 with h | h
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

lemma norm_le_of_abs_lem_14 (L : PeriodPair) (t : ℂ)
    (ht : |t.im| ≤ (L.ω₂ / L.ω₁).im / 4) (hy : 0 ≤ (L.ω₂ / L.ω₁).im) :
    ∀ w ∈ L.lattice, ‖L.ω₁‖ * ((L.ω₂ / L.ω₁).im / 4) ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ := by
  intro w hw
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hω := matrix_linear_ne_zero_lem_44 L
  set τ := L.ω₂ / L.ω₁
  have e : L.ω₂ / 2 + t * L.ω₁ - (m * L.ω₁ + n * L.ω₂) =
      L.ω₁ * (t - m + (1 / 2 - n) * τ) := by
    simp only [τ]; field_simp; ring
  rw [e, norm_mul]
  gcongr
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have core_arithmetic_eq_of_has_deriv_lem : (t - m + (1 / 2 - n) * τ).im = t.im + ((1 / 2 : ℝ) - n) * τ.im := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [core_arithmetic_eq_of_has_deriv_lem]
  have h1 := abs_le_lem_116 n
  have h2 : (1 / 2 : ℝ) * τ.im ≤ |((1 / 2 : ℝ) - n) * τ.im| := by
    rw [abs_mul, abs_of_nonneg hy]; exact mul_le_mul_of_nonneg_right h1 hy
  have h3 := abs_sub_abs_le_abs_sub (((1 / 2 : ℝ) - n) * τ.im) (-t.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at h3
  linarith

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640 NumberField

lemma norm_le_lem_404 (L : PeriodPair) (hL : CombinatoricsGraphNs10 L) (hy : 4 ≤ (L.ω₂ / L.ω₁).im) :
    ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)‖ *
      Real.sinh (Real.pi * ((L.ω₂ / L.ω₁).im / 4)) ≤
      12 * (2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := by
  set y := (L.ω₂ / L.ω₁).im
  set M := 2 * ((1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)
  set φ : ℂ → ℂ := fun t =>
    PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁) - PeriodPair.weierstrassP L (L.ω₂ / 2)
  have h_step_hyp_2520 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 L)
  have hy0 : 0 ≤ y := by linarith
  have h_norm_le_hyp_172 : ∀ t : ℂ, |t.im| ≤ y / 4 → ∀ w ∈ L.lattice, ‖L.ω₁‖ ≤ ‖L.ω₂ / 2 + t * L.ω₁ - w‖ :=
    fun t ht w hw => le_trans (by nlinarith) (norm_le_of_abs_lem_14 L t ht hy0 w hw)
  have hnot : ∀ t : ℂ, |t.im| ≤ y / 4 → L.ω₂ / 2 + t * L.ω₁ ∉ L.lattice := by
    intro t ht hmem
    have := h_norm_le_hyp_172 t ht _ hmem
    rw [sub_self, norm_zero] at this
    linarith
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ t : ℂ, |t.im| ≤ y / 4 →
      ‖PeriodPair.weierstrassP L (L.ω₂ / 2 + t * L.ω₁)‖ ≤
        (1 + 252 * ‖L.ω₂ / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2 :=
    fun t ht => norm_le_lem_274 L hL _ (h_norm_le_hyp_172 t ht)
  have h0 : |(0 : ℂ).im| ≤ y / 4 := by simp; linarith
  have hdiff : DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ y / 4} := by
    intro t ht
    have hz := hnot t ht
    have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) (L.ω₂ / 2 + t * L.ω₁) :=
      (L.differentiableOn_weierstrassP _ hz).differentiableAt
        (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
    have hc : DifferentiableAt ℂ (fun t : ℂ => L.ω₂ / 2 + t * L.ω₁) t := by fun_prop
    exact ((hd.comp t hc).sub (differentiableAt_const _)).differentiableWithinAt
  have hper : ∀ t : ℂ, |t.im| ≤ y / 4 → φ (t + 1) = φ t := by
    intro t _
    simp only [φ]
    have := L.weierstrassP_add_coe (L.ω₂ / 2 + t * L.ω₁) ⟨L.ω₁, L.ω₁_mem_lattice⟩
    rw [show L.ω₂ / 2 + (t + 1) * L.ω₁ = L.ω₂ / 2 + t * L.ω₁ + L.ω₁ by ring]
    rw [this]
  have hM : ∀ t : ℂ, |t.im| ≤ y / 4 → ‖φ t‖ ≤ M := by
    intro t ht
    simp only [φ, M]
    have h1 := supp_coeff_le_of_mvpoly_poly_lem_80 t ht
    have h2 := supp_coeff_le_of_mvpoly_poly_lem_80 0 h0
    rw [zero_mul, add_zero] at h2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have h_step_hyp_31558 : ∀ j : ℕ, j < 1 → ‖φ ((j : ℂ) / ((1 : ℕ) : ℂ))‖ ≤ 0 := by
    intro j hj
    have : j = 0 := by omega
    subst this
    simp [φ]
  have h_eq_hyp_1326 := AbelianHeightsNs446.MatrixLinearNs1640.core_arithmetic_eq_lem_15630 φ (y / 4) M 0 1 odd_one (by norm_num; linarith) le_rfl
    (by simpa using hdiff) (by simpa using hper) (by simpa using hM) h_step_hyp_31558 (1 / 2)
    (by simp)
  have hs : 0 < Real.sinh (Real.pi * (y / 4)) :=
    Real.sinh_pos_iff.mpr (by positivity)
  simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] at h_eq_hyp_1326
  rw [le_div_iff₀ hs] at h_eq_hyp_1326
  exact h_eq_hyp_1326

lemma abelian_heights_eq_zero_lem_234 (L : PeriodPair) (c h : ℂ) (h2 : 2 * h ∈ L.lattice) (hh : h ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L h = 0 ∧
      Polynomial.eval (PeriodPair.weierstrassP L h - c / 3) (polyDef_8 L c) = 0 := by
  have hd : PeriodPair.derivWeierstrassP L h = 0 := by
    have e1 := L.derivWeierstrassP_neg h
    have e2 := L.derivWeierstrassP_sub_coe h ⟨2 * h, h2⟩
    rw [show h - 2 * h = -h by ring] at e2
    rw [e2] at e1
    linear_combination e1 / 2
  refine ⟨hd, ?_⟩
  have hsq := L.derivWeierstrassP_sq h hh
  rw [hd] at hsq
  simp only [polyDef_8, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * hsq

lemma abelian_heights_exists_of_poly_prod_lem_2 (ρ : Fin 3 → ℂ) (x : ℂ)
    (h : Polynomial.eval x (∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) = 0) :
    ∃ i, x = ρ i := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

lemma abelian_heights_exists_of_poly_prod_lem (L : PeriodPair) (c : ℂ) (h_step_hyp_8972 : U.IsDerivMemPred6) (ρ : Fin 3 → ℂ)
    (h_step_hyp_7434 : polyDef_8 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ρ i))) :
    ∃ i j, PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) -
      PeriodPair.weierstrassP L (L.ω₂ / 2) = ρ j - ρ i ∧ ρ j ≠ ρ i := by
  have hn2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hn3 : L.ω₂ / 2 + 1 / 2 * L.ω₁ ∉ L.lattice := by
    intro h
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert h using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this
  have matrix_linear_eq_zero_lem_508 : 2 * (L.ω₂ / 2) ∈ L.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have prop_fld_212 : 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) ∈ L.lattice := by
    rw [show 2 * (L.ω₂ / 2 + 1 / 2 * L.ω₁) = L.ω₁ + L.ω₂ by ring]
    exact L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
  obtain ⟨d2, r2⟩ := abelian_heights_eq_zero_lem_234 L c _ matrix_linear_eq_zero_lem_508 hn2
  obtain ⟨d3, matrix_linear_le_lem_238⟩ := abelian_heights_eq_zero_lem_234 L c _ prop_fld_212 hn3
  rw [h_step_hyp_7434] at r2 matrix_linear_le_lem_238
  obtain ⟨i, hi⟩ := abelian_heights_exists_of_poly_prod_lem_2 ρ _ r2
  obtain ⟨j, hj⟩ := abelian_heights_exists_of_poly_prod_lem_2 ρ _ matrix_linear_le_lem_238
  refine ⟨i, j, ?_, ?_⟩
  · rw [← hi, ← hj]; ring
  · intro hij
    have heq : PeriodPair.weierstrassP L (L.ω₂ / 2 + 1 / 2 * L.ω₁) =
        PeriodPair.weierstrassP L (L.ω₂ / 2) := by
      have := hj.trans (hij.trans hi.symm)
      linear_combination this
    have := h_step_hyp_8972 L _ _ hn3 hn2 heq (d3.trans d2.symm)
    rw [add_sub_cancel_left] at this
    have h' : ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((0 : ℚ) : ℂ) * L.ω₂ ∈ L.lattice := by
      convert this using 1; push_cast; ring
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice.mp h').1
    norm_num at this

lemma log_height_exp_norm_le_lem_2 {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ) (δ : K) (hδ : δ ≠ 0) :
    Real.exp (-Height.logHeight₁ δ) ≤ ‖ι δ‖ := by
  have h := log_height_exp_norm_le_lem ι δ⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv] at h
  have hpos : 0 < ‖ι δ‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hδ)
  have h2 : ‖ι δ‖⁻¹ ≤ Real.exp (Height.logHeight₁ δ) := (le_max_right _ _).trans h
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (Real.exp_pos _)] at h2
  exact h2

lemma matrix_linear_mem_of_mvpoly_poly_lem_134 (y ℓ : ℝ) (hℓ : 46000 ≤ ℓ) (hy : ℓ - 1 ≤ y) :
    6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) < Real.sinh (Real.pi * (y / 4)) := by
  have hpi := Real.pi_gt_three
  have hy0 : 45999 ≤ y := by linarith
  set E := Real.exp (ℓ / 40)
  have hE : 1 ≤ E := Real.one_le_exp (by linarith)
  have hF := Real.pow_div_factorial_le_exp (7 / 10 * y) (by linarith) 4
  norm_num [Nat.factorial] at hF
  have hx : ℓ / 40 + 7 / 10 * y ≤ Real.pi * (y / 4) := by nlinarith
  have matrix_linear_eq_lem_5150 : E * Real.exp (7 / 10 * y) ≤ Real.exp (Real.pi * (y / 4)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hx
  have hneg : Real.exp (-(Real.pi * (y / 4))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ Real.pi * (y / 4) := by positivity
    linarith)
  rw [Real.sinh_eq]
  set P := (7 / 10 * y) ^ 4 / 24
  have hP : 12200 * (1 + y ^ 2) + 2 ≤ P := by
    simp only [P]
    have hy2 : 45999 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy0 2
    nlinarith
  have h_step_hyp_12922 : E * P ≤ E * Real.exp (7 / 10 * y) :=
    mul_le_mul_of_nonneg_left (by simpa [P] using hF) (by linarith)
  have val_fld_1674 := mul_le_mul_of_nonneg_left hP (by linarith : (0 : ℝ) ≤ E)
  nlinarith

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

open AbelianHeightsNs446.MatrixLinearNs1640 NumberField

lemma norm_le_of_poly_log_height_lem (L : PeriodPair) (hL : CombinatoricsGraphNs10 L) (h_step_hyp_8972 : U.IsDerivMemPred6) (c : ℂ) {K1 : Type} [Field K1]
    [NumberField K1] (ι : K1 →+* ℂ) (R : Fin 3 → K1) (B ℓ : ℝ)
    (hB : ∀ i, Height.logHeight₁ (R i) ≤ B)
    (h_step_hyp_7434 : polyDef_8 L c = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (R i))))
    (hℓ : 46000 ≤ ℓ) (hq : ‖L.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100))
    (hB' : 2 * B + (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 400) :
    ‖L.ω₂ / L.ω₁‖ ≤ ℓ := by
  by_contra hc
  push Not at hc
  obtain ⟨hy0, core_arithmetic_eq_of_has_deriv_lem_2, hT⟩ := hL
  set τ := L.ω₂ / L.ω₁ with hτ
  set y := τ.im
  have hn2 : ‖τ‖ ^ 2 = τ.re ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h_eq_hyp_5738 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp core_arithmetic_eq_of_has_deriv_lem_2).1 (abs_le.mp core_arithmetic_eq_of_has_deriv_lem_2).2
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ℓ ^ 2 < ‖τ‖ ^ 2 := pow_lt_pow_left₀ hc (by linarith) two_ne_zero
  have artin_galois_eq_lem_3756 : ℓ - 1 ≤ y := by
    have h : (ℓ - 1) ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (by linarith) hy0.le two_ne_zero).mp h
  have h_norm_le_hyp_32 : 4 ≤ y := by linarith
  have hS := norm_le_lem_404 L ⟨hy0, core_arithmetic_eq_of_has_deriv_lem_2, hT⟩ h_norm_le_hyp_32
  obtain ⟨i, j, hd, coeff_ne_zero_of_val_lem⟩ := abelian_heights_exists_of_poly_prod_lem L c h_step_hyp_8972 (fun k => ι (R k)) h_step_hyp_7434
  rw [hd] at hS
  have hδ : R j - R i ≠ 0 := by
    intro h; apply coeff_ne_zero_of_val_lem; rw [sub_eq_zero.mp h]
  have h_le_hyp_3512 : ι (R j) - ι (R i) = ι (R j - R i) := by rw [map_sub]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := log_height_exp_norm_le_lem_2 ι _ hδ
  have h_eq_hyp_7622 : Height.logHeight₁ (R j - R i) ≤ ℓ / 400 := by
    have := Height.logHeight₁_sub_le (R j) (R i)
    rw [NumberField.totalWeight_eq_finrank] at this
    linarith [hB i, hB j]
  have h_eq_hyp_1262 : Real.exp (-(ℓ / 400)) ≤ ‖ι (R j) - ι (R i)‖ := by
    rw [h_le_hyp_3512]; exact (Real.exp_le_exp.mpr (by linarith)).trans polynomial_rings_le_of_mvpoly_poly_lem_152
  set s := Real.sinh (Real.pi * (y / 4))
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have norm_le_lem_540 : ‖L.ω₁‖⁻¹ ^ 2 ≤ Real.exp (ℓ / 50) := by
    have e : Real.exp (ℓ / 50) = Real.exp (ℓ / 100) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hq 2
  have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 4 + y ^ 2 := by linarith
  have h1 : Real.exp (-(ℓ / 400)) * s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by
    calc Real.exp (-(ℓ / 400)) * s ≤ ‖ι (R j) - ι (R i)‖ * s :=
          mul_le_mul_of_nonneg_right h_eq_hyp_1262 hs.le
      _ ≤ 12 * (2 * ((1 + 252 * ‖τ‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2)) := hS
      _ ≤ 12 * (2 * ((1 + 252 * (1 / 4 + y ^ 2)) * Real.exp (ℓ / 50))) := by gcongr
      _ = 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) := by ring
  have h2 : s ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 50) * Real.exp (ℓ / 400) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (ℓ / 400)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
    linarith
  have h3 : Real.exp (ℓ / 50) * Real.exp (ℓ / 400) ≤ Real.exp (ℓ / 40) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h4 : s ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
    have hE := Real.exp_pos (ℓ / 40)
    calc s ≤ 24 * (64 + 252 * y ^ 2) * (Real.exp (ℓ / 50) * Real.exp (ℓ / 400)) := by linarith
      _ ≤ 24 * (64 + 252 * y ^ 2) * Real.exp (ℓ / 40) := by gcongr
      _ ≤ 6100 * (1 + y ^ 2) * Real.exp (ℓ / 40) := by
        have : 24 * (64 + 252 * y ^ 2) ≤ 6100 * (1 + y ^ 2) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hE.le
  have := matrix_linear_mem_of_mvpoly_poly_lem_134 y ℓ hℓ artin_galois_eq_lem_3756
  linarith

lemma log_height_le_lem_110 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (k : Fin 9) :
    Height.logHeight₁ (abelianHeightsDef_556 l1 r k) ≤ Height.logHeight (abelianHeightsDef_556 l1 r) := by
  rw [Height.logHeight₁_eq_logHeight]
  have h := Height.logHeight_comp_le (![k, 0] : Fin 2 → Fin 9) (abelianHeightsDef_556 l1 r)
  convert h using 2
  funext j
  fin_cases j <;> rfl

lemma card_le_of_matrix_lem {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1) (i : Fin 3) :
    Height.logHeight₁ (r i) ≤ Height.logHeight (abelianHeightsDef_556 l1 r) := by
  fin_cases i
  · exact log_height_le_lem_110 l1 r 6
  · exact log_height_le_lem_110 l1 r 7
  · exact log_height_le_lem_110 l1 r 8

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332 NumberField

theorem AbelianHeightsNs332.abelian_heights_eq_lem_2880 (val_fld_1626 : IsDetNormNeZeroPred2) (polynomial_rings_le_lem_644 : U.PolynomialRingsNs2000) (h_step_hyp_10898 : U.IsAbelianHeightsExistsPred8) (h_step_hyp_8972 : U.IsDerivMemPred6) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have he := AbelianHeightsNs332.abelian_heights_eq_lem_1816 val_fld_1626 polynomial_rings_le_lem_644 h_step_hyp_10898 l Λ ℓ K1 ι l1 r H
  obtain ⟨hl, hg, hh, hd, prop_fld_20⟩ := H
  have h_lt_hyp_842 : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  have hb := AbelianHeightsNs446.G.LogHeightFinrankStruct12 K1 l1
  have hlh := Height.zero_le_logHeight₁ l1
  have hg0 : 0 ≤ affineHeight l1 := by
    by_contra hc; push Not at hc; nlinarith
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast convex_measure_le_lem_744 Λ
  have h_eq_hyp_1320 : 1 ≤ Real.log (6 * (Λ.N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have infPlaceFinPlaceDiscrDef : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast prop_fld_20
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have core_arithmetic_eq_lem_3242 : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ ℓ / 26000 := by
    have : 26 * (Module.finrank ℚ K1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N := by
      rw [infPlaceFinPlaceDiscrDef]; nlinarith
    have h' : (Module.finrank ℚ K1 : ℝ) * Real.log 2 ≤ Module.finrank ℚ K1 :=
      mul_le_of_le_one_right h_lt_hyp_842.le h_log_eq_hyp_6
    nlinarith
  constructor
  ·
    refine norm_le_of_poly_log_height_lem Λ.L1 Λ.sum_eq_zero_of_det_lem h_step_hyp_8972 (polynomial_rings_le_lem_2 l) ι ![0, 1, l1] (Height.logHeight₁ l1) ℓ ?_ ?_ hℓ he.1 ?_
    · intro i
      fin_cases i <;> simp [Height.logHeight₁_zero, Height.logHeight₁_one, hlh]
    · rw [Λ.logExpDef_12]
      simp [Fin.prod_univ_three, f, hl, mul_assoc]
    · rw [hb]
      have : (Module.finrank ℚ K1 : ℝ) * affineHeight l1 ≤ (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N / 3 := by
        rw [infPlaceFinPlaceDiscrDef]; nlinarith
      nlinarith
  ·
    have norm_le_lem_26 : polyDef_8 Λ.L2 (polynomial_rings_le_lem_2 l) = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) := by
      rw [← hg]; simp [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, AbelianHeightsNs22.core_arithmetic_eq_lem_17920]
    refine norm_le_of_poly_log_height_lem Λ.L2 Λ.witt_subspace_eq_zero_of_sum_lem_4 h_step_hyp_8972 (polynomial_rings_le_lem_2 l) ι r (Height.logHeight (abelianHeightsDef_556 l1 r)) ℓ (card_le_of_matrix_lem l1 r) norm_le_lem_26
      hℓ he.2 ?_
    have core_arithmetic_eq_lem_15176 : Height.logHeight (abelianHeightsDef_556 l1 r) ≤ (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N := by
      rw [div_le_iff₀ h_lt_hyp_842] at hh; linarith
    nlinarith

theorem AbelianHeightsNs332.abelian_heights_eq_lem_278 (hf : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbsLePred66 := by
  intro l Λ ℓ K1 _ _ ι l1 r H
  have hτ := (hf l Λ ℓ K1 ι l1 r H).1
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.prop_fld_20
  have hN := det_norm_le_lem_4 Λ
  have val_fld_4070 : (0 : ℝ) ≤ Λ.N := Nat.cast_nonneg _
  have h_norm_lt_hyp_14 : 0 < ‖Λ.L2.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 Λ.L2)
  have h_step_hyp_2520 : 0 < ‖Λ.L1.ω₁‖ := norm_pos_iff.mpr (matrix_linear_ne_zero_lem_44 Λ.L1)
  have hA := (core_arithmetic_eq_lem_8138 Λ.L2 Λ.witt_subspace_eq_zero_of_sum_lem_4).1
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    linarith
  have h_step_hyp_19594 : ‖Λ.L1.ω₂‖ ≤ ℓ * (Λ.N * ‖Λ.L2.ω₁‖) := by
    have e : Λ.L1.ω₂ = Λ.L1.ω₁ * (Λ.L1.ω₂ / Λ.L1.ω₁) := by field_simp [matrix_linear_ne_zero_lem_44 Λ.L1]
    rw [e, norm_mul]
    nlinarith [norm_nonneg (Λ.L1.ω₂ / Λ.L1.ω₁)]
  have row : ∀ (a b : ℤ) (AbelianHeightsNs314 : ℝ), ‖(a : ℂ) * Λ.L2.ω₁ + (b : ℂ) * Λ.L2.ω₂‖ ≤ AbelianHeightsNs314 * ‖Λ.L2.ω₁‖ →
      AbelianHeightsNs314 ≤ Λ.N * ℓ → |(a : ℝ)| ≤ 2 * Λ.N * ℓ ∧ |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
    intro a b AbelianHeightsNs314 h hB
    have h1 := (hA a b).trans h
    have h2 : Real.sqrt 3 / 2 * max |(a : ℝ)| |(b : ℝ)| ≤ AbelianHeightsNs314 :=
      le_of_mul_le_mul_right h1 h_norm_lt_hyp_14
    have h3 : max |(a : ℝ)| |(b : ℝ)| ≤ 2 * Λ.N * ℓ := by
      have hm : 0 ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_left (abs_nonneg _)
      nlinarith
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have abelianHeightsDef_526 := row (Λ.M 0 0) (Λ.M 0 1) Λ.N (by rw [← Λ.prop_fld_1538]; exact hN) (by nlinarith)
  have r1 := row (Λ.M 1 0) (Λ.M 1 1) (ℓ * Λ.N) (by rw [← Λ.hM1]; linarith)
    (by rw [mul_comm])
  intro i j
  fin_cases i <;> fin_cases j
  · exact abelianHeightsDef_526.1
  · exact abelianHeightsDef_526.2
  · exact r1.1
  · exact r1.2

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs332

theorem abelian_heights_eq_lem_2594 (val_fld_1626 : IsDetNormNeZeroPred2) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred6 := exp_le_lem_60 val_fld_1626 matrix_linear_eq_lem_13076 abelian_heights_eq_lem_1746

theorem abelian_heights_eq_lem_1980 (val_fld_1626 : IsDetNormNeZeroPred2) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsExpNormLePred4 := abelian_heights_eq_lem_1816 val_fld_1626 matrix_linear_eq_lem_13076 abelian_heights_eq_lem_1746

theorem abelian_heights_eq_lem_58 (val_fld_1626 : IsDetNormNeZeroPred2) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsNormLePred16 := abelian_heights_eq_lem_2880 val_fld_1626 matrix_linear_eq_lem_13076 abelian_heights_eq_lem_1746 abelian_heights_eq_lem_1678

theorem abelian_heights_eq_lem_1976 (val_fld_1626 : IsDetNormNeZeroPred2) : AbelianHeightsNs446.MatrixLinearNs1640.A.IsAbsLePred66 := abelian_heights_eq_lem_278 (abelian_heights_eq_lem_58 val_fld_1626)

end AbelianHeightsNs446.MatrixLinearNs1640
