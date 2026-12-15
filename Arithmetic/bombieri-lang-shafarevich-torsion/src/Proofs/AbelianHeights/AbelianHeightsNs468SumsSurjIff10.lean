import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs468AbsLt554
import Proofs.MatrixLinear.AbelianHeightsNs468MatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsValNs2ValAbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

theorem surj_iff_lem_10 (l : ℂ) (L : PeriodPair) (hf : polyDef_8 L (polynomial_rings_le_lem_2 l) = f l) :
    (∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b) ∧
      (∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) ∧
      Function.Surjective (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) := by
  have h := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_13076 L (polynomial_rings_le_lem_2 l)
  rw [abelian_heights_eq_lem_2520 L l hf] at h
  exact h

section Sums

variable (l : ℂ) (L L' : PeriodPair)

theorem sum_mem_lem_1226 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice)
    [Finite (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    PeriodPair.weierstrassP L' z - polynomial_rings_le_lem_2 l / 3 =
      wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) + ∑ T ∈ (abelian_heights_finite_lem_8 l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))).toFinset,
        (wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z + T) - wittSubspaceDef_1026 T) := by
  set C := abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) with hC
  set S := abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z with hS
  have hfin : (C : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite := Set.toFinite _
  have h_step_hyp_58444 : z ∉ L.lattice := fun h => hz (h_finrank_le_hyp_46 h)
  have key := abelian_heights_prop_of_has_sum_sum_lem l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 hfin (fun w => 1 / (z - w) ^ 2 - 1 / w ^ 2) _
    (L'.hasSum_weierstrassP z)
  simp only [abelian_heights_eq_of_sum_lem_12 L] at key
  rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, sum_mem_lem_754 l C] at key
  obtain ⟨h_step_hyp_12838, h_step_hyp_61896⟩ := abelian_heights_mem_lem l L L' matrix_linear_le_lem_250 0 C.zero_mem
  have h_mem_hyp_3320 : rep l L L' 0 ∈ L.lattice := (det_exists_lem_30 _).mp h_step_hyp_61896
  rw [PeriodPair.weierstrassP_sub_coe L z ⟨_, h_mem_hyp_3320⟩,
    PeriodPair.weierstrassP_coe L ⟨_, h_mem_hyp_3320⟩, sub_zero] at key
  have h_abs_hyp_36 : ∀ T ∈ (abelian_heights_finite_lem_8 l C).toFinset,
      PeriodPair.weierstrassP L (z - rep l L L' T) - PeriodPair.weierstrassP L (rep l L L' T) =
        wittSubspaceDef_1026 (S - T) - wittSubspaceDef_1026 T := by
    intro T hT
    rw [abelian_heights_iff_lem_188] at hT
    obtain ⟨hm, hψ⟩ := abelian_heights_mem_lem l L L' matrix_linear_le_lem_250 T hT.1
    have prop_fld_1452 : rep l L L' T ∉ L.lattice := fun h => hT.2 (hψ ▸ (det_exists_lem_30 _).mpr h)
    have h_mem_hyp_3560 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_finrank_le_hyp_46 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (abelian_heights_eq_lem_698 l L det_exists_lem_30 _ h_mem_hyp_3560).1
    have e2 := (abelian_heights_eq_lem_698 l L det_exists_lem_30 _ prop_fld_1452).1
    rw [artin_galois_mem_lem_1346 l L matrix_linear_le_lem_250, hψ] at e1
    rw [hψ] at e2
    rw [e1, e2]
    simp only [abelianHeightsDef_238]
    ring
  rw [Finset.sum_congr rfl h_abs_hyp_36] at key
  have hS' := (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1
  have hr := sum_mem_lem_684 l C (fun T => wittSubspaceDef_1026 (S + T) - wittSubspaceDef_1026 T)
  simp only [abs_eq_zero_lem_80, ← sub_eq_add_neg] at hr
  rw [← hr, key, hS']
  simp only [abelianHeightsDef_238]
  ring

theorem sum_mem_lem_594 (matrix_linear_le_lem_250 : ∀ a b : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (a + b) =
      abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) a + abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) b)
    (det_exists_lem_30 : ∀ z : ℂ, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = 0 ↔ z ∈ L.lattice) (h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice)
    [Finite (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))] (z : ℂ) (hz : z ∉ L'.lattice) :
    derivDef_122 L' z = ∑ᶠ T ∈ (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) : Set (CoreArithmeticNs2748 l).toAffine.Point),
      AbelianHeightsNs446.V.absDef_186 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z + T) := by
  set C := abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) with hC
  set S := abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z with hS
  have hfin : (C : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite := Set.toFinite _
  have key := abelian_heights_prop_of_has_sum_sum_lem l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 hfin (fun w => -2 / (z - w) ^ 3) _
    (L'.hasSum_derivWeierstrassP z)
  simp only [deriv_eq_of_sum_lem_2 L] at key
  have h_abs_hyp_36 : ∀ T ∈ hfin.toFinset,
      PeriodPair.derivWeierstrassP L (z - rep l L L' T) / 2 = AbelianHeightsNs446.V.absDef_186 (S + -T) := by
    intro T hT
    rw [Set.Finite.mem_toFinset] at hT
    obtain ⟨hm, hψ⟩ := abelian_heights_mem_lem l L L' matrix_linear_le_lem_250 T hT
    have h_mem_hyp_3560 : z - rep l L L' T ∉ L.lattice := fun h =>
      hz (by have := L'.lattice.add_mem (h_finrank_le_hyp_46 h) hm; rwa [sub_add_cancel] at this)
    have e1 := (abelian_heights_eq_lem_698 l L det_exists_lem_30 _ h_mem_hyp_3560).2
    rw [artin_galois_mem_lem_1346 l L matrix_linear_le_lem_250, hψ, sub_eq_add_neg] at e1
    rw [e1]; rfl
  have hneg : ∑ T ∈ hfin.toFinset, AbelianHeightsNs446.V.absDef_186 (S + -T) = ∑ T ∈ hfin.toFinset, AbelianHeightsNs446.V.absDef_186 (S + T) := by
    apply Finset.sum_nbij' (fun T => -T) (fun T => -T)
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T hT; simp only [Set.Finite.mem_toFinset] at hT ⊢; exact C.neg_mem hT
    · intro T _; simp
    · intro T _; simp
    · intro T _; rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← hneg, ← Finset.sum_congr rfl h_abs_hyp_36,
    ← Finset.sum_div, ← key]
  rfl

end Sums

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

theorem abelian_heights_eq_lem_3048 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsLePred8 := by
  intro l L L' hf h_finrank_le_hyp_46
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 l L hf
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 l L matrix_linear_le_lem_250 det_exists_lem_30
  have := abelian_heights_finite_lem_2 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  refine ⟨inferInstance, fun z hz => ?_⟩
  have h_step_hyp_58444 : z ∉ L.lattice := fun h => hz (h_finrank_le_hyp_46 h)
  have hSC : ∀ T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l), abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 l ℂ T := by
    intro T hT he
    rw [abs_lt_lem_554] at he
    obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
    have := (abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_finrank_le_hyp_46 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := AbelianHeightsNs446.V.abelian_heights_eq_lem_266 ℂ l h_ne_zero_hyp_608 val_fld_1682 (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) ℂ
    (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) hSC
  simp only [abs_lt_lem_554, Algebra.algebraMap_self, RingHom.id_apply] at h1
  rw [finsum_mem_eq_finite_toFinset_sum _ (AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2.abelian_heights_finite_lem_8 l _)] at h1
  rw [sum_mem_lem_1226 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 z hz, ← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1]
  exact h1.symm

theorem abelian_heights_eq_lem_1114 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsLePred106 := by
  intro l L L' hf h_finrank_le_hyp_46 z hz
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 l L hf
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 l L matrix_linear_le_lem_250 det_exists_lem_30
  have := abelian_heights_finite_lem_2 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  have h_step_hyp_58444 : z ∉ L.lattice := fun h => hz (h_finrank_le_hyp_46 h)
  have hSC : ∀ T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l), abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 l ℂ T := by
    intro T hT he
    rw [abs_lt_lem_554] at he
    obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
    have := (abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30 z w).mp he
    exact hz (by have h2 := L'.lattice.add_mem (h_finrank_le_hyp_46 this) hw; rwa [sub_add_cancel] at h2)
  have h1 := AbelianHeightsNs446.V.abelian_heights_eq_lem_654 ℂ l h_ne_zero_hyp_608 val_fld_1682 (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) ℂ
    (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) hSC
  simp only [abs_lt_lem_554, Algebra.algebraMap_self] at h1
  rw [sum_mem_lem_594 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46 z hz, ← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1,
    ← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).2]
  exact h1.symm

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

theorem deriv_eq_lem_256 (L : PeriodPair) (c z : ℂ) (hz : z ∉ L.lattice) :
    derivDef_122 L z ^ 2 = (polyDef_8 L c).eval (abelianHeightsDef_238 L c z) := by
  have h := L.derivWeierstrassP_sq z hz
  simp only [derivDef_122, abelianHeightsDef_238, polyDef_8, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination h / 4

theorem abelian_heights_eq_lem_432 (l : ℂ) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (MatrixLinearNs774 : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    [Finite MatrixLinearNs774] (a v w : ℂ) (h : AbelianHeightsLogDerivNs (RingHom.id ℂ) a (AbelianHeightsNs446.V.zmodDef_102 l MatrixLinearNs774) v w) :
    (f l).eval a * w ^ 2 = (g l MatrixLinearNs774).eval v := by
  obtain ⟨p, q, hq, hz, core_arithmetic_eq_lem_15176, hw⟩ := h
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  have H := AbelianHeightsNs446.V.abelian_heights_eq_lem_2340 ℂ l h_ne_zero_hyp_608 val_fld_1682 MatrixLinearNs774
  rw [hz, deriv_eq_lem_98 p q polynomial_rings_eq_lem_1442] at H
  have hqa := abelian_heights_ne_zero_lem_356 polynomial_rings_eq_lem_1442
  simp only [g, map_add, map_mul, map_pow, aeval_X, aeval_C] at H
  generalize hP : derivative p * q - p * derivative q = P at H hw
  have H2 : algebraMap ℂ[X] (RatFunc ℂ) (f l * P ^ 2) =
      algebraMap ℂ[X] (RatFunc ℂ) ((p ^ 3 + C (polynomial_rings_le_lem_2 l) * p ^ 2 * q + C (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l MatrixLinearNs774) * p * q ^ 2 +
        C (-4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l MatrixLinearNs774 - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l MatrixLinearNs774) * q ^ 3) * q) := by
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C] at H ⊢
    field_simp at H
    linear_combination H
  have E := congrArg (Polynomial.eval a) (inj_ne_zero_lem_20 H2)
  simp only [eval_mul, eval_pow, eval_add, eval_C] at E
  simp only [Polynomial.eval₂_id] at hq core_arithmetic_eq_lem_15176 hw
  rw [core_arithmetic_eq_lem_15176, hw]
  simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  field_simp
  linear_combination E

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468 AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

theorem abelian_heights_eq_lem_2130 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsLePred64 := by
  intro l L L' hf h_finrank_le_hyp_46
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 l L hf
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 l L matrix_linear_le_lem_250 det_exists_lem_30
  have := abelian_heights_finite_lem_2 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  have key : ∀ z : ℂ, z ∉ L'.lattice →
      (polyDef_8 L' (polynomial_rings_le_lem_2 l)).eval (abelianHeightsDef_238 L' (polynomial_rings_le_lem_2 l) z) = (g l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l))).eval (abelianHeightsDef_238 L' (polynomial_rings_le_lem_2 l) z) := by
    intro z hz
    have h_step_hyp_58444 : z ∉ L.lattice := fun h => hz (h_finrank_le_hyp_46 h)
    have hSC : ∀ T ∈ abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l), abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 l ℂ T := by
      intro T hT he
      rw [abs_lt_lem_554] at he
      obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
      have := (abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30 z w).mp he
      exact hz (by have h2 := L'.lattice.add_mem (h_finrank_le_hyp_46 this) hw; rwa [sub_add_cancel] at h2)
    obtain ⟨-, h_eq_hyp_322⟩ := matrixLinearDef_604 l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) hSC
    have hrep := deriv_sum_mem_lem_10 l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) (wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z))
      (fun T hT => (h_eq_hyp_322 T hT).1)
    simp only [Algebra.algebraMap_self] at hrep
    have core_arithmetic_eq_lem_15176 := abelian_heights_eq_lem_432 l h_ne_zero_hyp_608 val_fld_1682 _ _ _ _ hrep
    have ev := hrep.abelian_heights_eq_lem_30
    have ha := (abelian_heights_eq_lem_3048 l L L' hf h_finrank_le_hyp_46).2 z hz
    have hb := abelian_heights_eq_lem_1114 l L L' hf h_finrank_le_hyp_46 z hz
    rw [← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1, ev.1] at ha
    rw [← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1, ev.2] at hb
    have hy := deriv_eq_lem_256 L (polynomial_rings_le_lem_2 l) z h_step_hyp_58444
    rw [hf, ← (abelian_heights_eq_lem_698 l L det_exists_lem_30 z h_step_hyp_58444).1] at hy
    rw [← deriv_eq_lem_256 L' (polynomial_rings_le_lem_2 l) z hz, show abelianHeightsDef_238 L' (polynomial_rings_le_lem_2 l) z = PeriodPair.weierstrassP L' z - polynomial_rings_le_lem_2 l / 3 from rfl,
      ha, hb, mul_pow, hy, core_arithmetic_eq_lem_15176]
  apply Polynomial.funext
  intro t
  obtain ⟨z, hz, hzt⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_1746 L' (t + polynomial_rings_le_lem_2 l / 3)
  have e : abelianHeightsDef_238 L' (polynomial_rings_le_lem_2 l) z = t := by simp only [abelianHeightsDef_238, hzt]; ring
  rw [← e]
  exact key z hz

end AbelianHeightsNs446.MatrixLinearNs1640

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

def submoduleDef_286 (L : PeriodPair) : Module.Basis (Fin 2) ℤ L.lattice.toAddSubgroup.toIntSubmodule :=
  L.latticeBasis.map (LinearEquiv.ofEq _ _ (by ext; rfl))

theorem submodule_eq_lem_166 (L : PeriodPair) (i : Fin 2) : ((submoduleDef_286 L i : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ) =
    ![L.ω₁, L.ω₂] i := by
  change ((L.latticeBasis i : L.lattice) : ℂ) = _
  fin_cases i <;> simp

theorem abelian_heights_eq_of_submodule_lem (L : PeriodPair) (a b : ℤ)
    (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ ∈ L.lattice.toAddSubgroup.toIntSubmodule) :
    (submoduleDef_286 L).repr ⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ = Finsupp.single 0 a + Finsupp.single 1 b := by
  have e : (⟨(a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂, h⟩ : L.lattice.toAddSubgroup.toIntSubmodule) =
      a • submoduleDef_286 L 0 + b • submoduleDef_286 L 1 := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, submodule_eq_lem_166, zsmul_eq_mul]
    simp
  rw [e, map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self]
  simp [Finsupp.smul_single]

theorem det_eq_of_matrix_lem_172 (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ) (hf : polyDef_8 L (polynomial_rings_le_lem_2 l) = f l)
    (h0 : L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂)
    (h1 : L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂) :
    AbelianHeightsNs446.nat_deg_exists_lem l (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) = M.det.natAbs := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_10 l L hf
  have hm0 : L.ω₁ ∈ L'.lattice := by rw [h0]; exact PeriodPair.mem_lattice.mpr ⟨M 0 0, M 0 1, rfl⟩
  have hm1 : L.ω₂ ∈ L'.lattice := by rw [h1]; exact PeriodPair.mem_lattice.mpr ⟨M 1 0, M 1 1, rfl⟩
  have h_finrank_le_hyp_46 : L.lattice ≤ L'.lattice := by
    show Submodule.span ℤ {L.ω₁, L.ω₂} ≤ L'.lattice
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm0
    · exact hm1
  set φ : L'.lattice.toAddSubgroup →+ (CoreArithmeticNs2748 l).toAffine.Point :=
    (abelianHeightsDef_426 l L matrix_linear_le_lem_250).comp L'.lattice.toAddSubgroup.subtype with hφ
  have hrange : abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) = φ.range := by
    rw [abelian_heights_eq_lem_128 l L L' matrix_linear_le_lem_250, hφ, AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have h_step_hyp_48420 : φ.ker = L.lattice.toAddSubgroup.addSubgroupOf L'.lattice.toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hφ, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, abelianHeightsDef_426, AddMonoidHom.mk'_apply, det_exists_lem_30]
    rfl
  show Nat.card (abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l)) = _
  rw [hrange, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, h_step_hyp_48420]
  have H := AddSubgroup.relIndex_eq_natAbs_det L.lattice.toAddSubgroup L'.lattice.toAddSubgroup
    (fun x hx => h_finrank_le_hyp_46 hx) (submoduleDef_286 L) (submoduleDef_286 L')
  rw [AddSubgroup.relIndex, AddSubgroup.index] at H
  rw [H]
  congr 1
  have v0 : (⟨((submoduleDef_286 L 0 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_finrank_le_hyp_46 (submoduleDef_286 L 0).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂, by rw [← h0]; exact hm0⟩ :=
    Subtype.ext (by rw [submodule_eq_lem_166]; simp [h0])
  have v1 : (⟨((submoduleDef_286 L 1 : L.lattice.toAddSubgroup.toIntSubmodule) : ℂ), h_finrank_le_hyp_46 (submoduleDef_286 L 1).2⟩ :
      L'.lattice.toAddSubgroup.toIntSubmodule) =
      ⟨(M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂, by rw [← h1]; exact hm1⟩ :=
    Subtype.ext (by rw [submodule_eq_lem_166]; simp [h1])
  rw [Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  erw [v0, v1]
  rw [abelian_heights_eq_of_submodule_lem, abelian_heights_eq_of_submodule_lem]
  simp
  ring

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem abelian_heights_eq_lem_326 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsMatrixDetEqPred6 := by
  intro l L L' M hf h0 h1
  exact AbelianHeightsNs468.det_eq_of_matrix_lem_172 l L L' M hf h0 h1

theorem abelian_heights_eq_lem_2314 : AbelianHeightsNs446.MatrixLinearNs1640.U.PolynomialRingsNs1746 :=
  ⟨abelian_heights_eq_lem_3048, abelian_heights_eq_lem_1114, abelian_heights_eq_lem_2130, abelian_heights_eq_lem_326, matrix_linear_eq_lem_12292⟩

end AbelianHeightsNs446.MatrixLinearNs1640
