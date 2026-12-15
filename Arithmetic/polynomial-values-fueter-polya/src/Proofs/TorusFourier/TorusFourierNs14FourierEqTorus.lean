module

public import Proofs.TorusFourier.TorusFourierNs14CubicVinogradovTorus
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.TorusFourierNs14
open UnitAddTorus MeasureTheory

namespace TorusFourierNs

theorem fourier_eq_of_torus_lem {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem torus_prop_lem {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem torus_eq_lem_6 {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := torus_prop_lem (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem torus_fourier_eq_of_torus_lem (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    cubicVinogradovTorusSum (I.image fun n => -n) a t = cubicVinogradovTorusSum I (fun n => a (-n)) (-t) := by
  unfold cubicVinogradovTorusSum
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have core_arithmetic_eq_lem_15176 : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [core_arithmetic_eq_lem_15176, fourier_eq_of_torus_lem]

end TorusFourierNs

open TorusFourierNs in
theorem torus_eq_lem_2 : TorusFourierNs := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨torus_eq_lem_6⟩
  simp_rw [torus_fourier_eq_of_torus_lem]
  exact integral_neg_eq_self (fun t => ‖cubicVinogradovTorusSum I (fun n => a (-n)) t‖ ^ 8) volume

end Arithmetic2.TorusFourierNs28.TorusFourierNs14
