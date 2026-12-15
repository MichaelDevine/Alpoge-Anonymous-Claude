module
public import Proofs.CoreArithmetic.CoreArithmeticNs138CoreArithmeticNs3512

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

namespace CoreArithmeticNs3512

open UniformSpace

def coreArithmeticDef_2602 {K L : Type*} [NormedField K] [Field L] [Algebra K L]
    (f : MulAlgebraNorm K L) : AbsoluteValue L ℝ where
  toFun := f
  map_mul' := map_mul f
  nonneg' := apply_nonneg f
  eq_zero' _ := map_eq_zero_iff_eq_zero f
  add_le' := map_add_le_add f

theorem core_arithmetic_prop_lem_618 {L : Type*} [Field L] [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [AbsoluteValue.trivial_apply hxy]
      exact le_max_left _ _

theorem CoreArithmeticStruct150 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (hw : ¬ w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  classical
  refine ⟨AlgebraicClosure F, inferInstance,
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance, inferInstance,
    algebraMap F (AlgebraicClosure F), AbsoluteValue.trivial, core_arithmetic_prop_lem_618, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [AbsoluteValue.trivial_apply ((map_ne_zero _).mpr hz), AbsoluteValue.not_isNontrivial_apply hw hz]

theorem core_arithmetic_prop_lem_1136 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    IsUltrametricDist w.Completion := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact hw a.ofAbs b.ofAbs

theorem CoreArithmeticStruct54 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hnt : w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  have : IsUltrametricDist w.Completion := core_arithmetic_prop_lem_1136 w hw
  obtain ⟨x, hx⟩ := hnt.exists_abv_gt_one
  have hnorm : ‖((WithAbs.toAbs w x : WithAbs w) : w.Completion)‖ = w x := by
    rw [Completion.norm_coe, WithAbs.norm_toAbs_eq]
  let _ : NontriviallyNormedField w.Completion := NontriviallyNormedField.ofNormNeOne
    ⟨_, norm_ne_zero_iff.mp (by rw [hnorm]; linarith), by rw [hnorm]; exact hx.ne'⟩
  let ι : F →+* AlgebraicClosure w.Completion := (algebraMap w.Completion _).comp
    (Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom)
  refine ⟨AlgebraicClosure w.Completion, inferInstance, (RingHom.charZero_iff ι.injective).mp inferInstance,
    inferInstance, ι, coreArithmeticDef_2602 (spectralMulAlgNorm w.Completion _),
    isNonarchimedean_spectralNorm, fun z => ?_⟩
  change spectralNorm w.Completion _ (algebraMap w.Completion _ _) = w z
  rw [spectralNorm_extends]
  exact (Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq w z)

end CoreArithmeticNs3512

open CoreArithmeticNs3512 in
theorem core_arithmetic_eq_lem_21528 : CoreArithmeticNs3512 := by
  intro F _ _ w hw
  by_cases hnt : w.IsNontrivial
  · exact CoreArithmeticStruct54 w hw hnt
  · exact CoreArithmeticStruct150 w hnt

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
