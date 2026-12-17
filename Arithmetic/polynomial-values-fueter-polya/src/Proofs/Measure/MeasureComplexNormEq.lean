module

public import Proofs.Measure.MeasureIntegralComplex14
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261
open UnitAddTorus MeasureTheory

namespace AuxNs89

theorem aux_eq_lem_7197 {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem measure_lem_15 {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem measure_eq_lem_12 {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := measure_lem_15 (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem eq_of_complex_finset_lem_8 (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    complexFinsetSumDef_2 (I.image fun n => -n) a t = complexFinsetSumDef_2 I (fun n => a (-n)) (-t) := by
  unfold complexFinsetSumDef_2
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have aux_sym_6589 : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [aux_sym_6589, aux_eq_lem_7197]

end AuxNs89

open AuxNs89 in
theorem aux_lem_8203 : AuxNs89 := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨measure_eq_lem_12⟩
  simp_rw [eq_of_complex_finset_lem_8]
  exact integral_neg_eq_self (fun t => ‖complexFinsetSumDef_2 I (fun n => a (-n)) t‖ ^ 8) volume

end aux_sym_5167.AuxNs6785.AuxNs3261
