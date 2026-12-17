module

public import Proofs.Measure.MeasureIntegralComplex16
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261
open UnitAddTorus MeasureTheory

namespace AuxNs6471

theorem complex_exp_lem_15 (k : ℤ) (x t : ℝ) :
    mFourier ![k, k ^ 3] ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm
        ((x : UnitAddCircle), (t : UnitAddCircle))) =
      Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp [MeasurableEquiv.piFinTwo]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem integrable_of_continuous_lem_2 {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_eq_of_continuous_lem {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      f ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm ((x : UnitAddCircle), (t : UnitAddCircle))) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => UnitAddCircle
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwo _).symm
  rw [← hp.integral_comp' f]
  have hi : Integrable (fun p => f (e.symm p)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_lem_2 hf)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have h1 : ∀ u : UnitAddCircle, ∫ v, f (e.symm (u, v)) = ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle))) :=
    fun u => by simpa using (UnitAddCircle.intervalIntegral_preimage 0 fun v => f (e.symm (u, v))).symm
  simp_rw [h1]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    fun u => ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle)))).symm

theorem continuous_of_complex_finset_lem (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (complexFinsetSumDef_2 I a) := by
  unfold complexFinsetSumDef_2
  fun_prop

end AuxNs6471

theorem aux_lem_2959 : AuxNs6471 := by
  intro N a
  rw [AuxNs6471.integral_eq_of_continuous_lem (f := fun z => ‖complexFinsetSumDef_2 (Finset.Icc (-(N : ℤ)) N) a z‖ ^ 8)
    ((AuxNs6471.continuous_of_complex_finset_lem _ a).norm.pow 8)]
  simp only [complexFinsetSumDef_2, AuxNs6471.complex_exp_lem_15]

end aux_sym_5167.AuxNs6785.AuxNs3261
