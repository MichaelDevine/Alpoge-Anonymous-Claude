module
public import Proofs.ZMod.ZmodPrimeNnreal43
import Proofs.ZMod.ZmodFinsetCard14
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasureZmodLog28
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterDistExists3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

open aux_sym_1069 AuxNs1028.AuxNs1232 in
theorem log_sqrt_le_lem_35 {K : Type} [Field K] (W : AuxStruct53 K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 (finsetDef_12 Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, aux_sym_2804 (aux_sym_9505 W (auxDef_13368 Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      aux_sym_2804 (finsetDef_215 W (finsetDef_12 Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : aux_sym_1797 → ZMod Y × ZMod N' × ZMod N' := fun o => (aux_sym_271 Y 0 o, aux_sym_271 N' 1 o, aux_sym_271 N' 2 o) with hV
  have h_step_30044 : Loc V := by
    have h0 := (AuxNs325.aux_lem_11655 (q := Y) (by omega) 0).1
    have h1 := (AuxNs325.aux_lem_11655 (q := N') (by omega) 1).1
    have h2 := (AuxNs325.aux_lem_11655 (q := N') (by omega) 2).1
    exact h0.aux_sym_352 (h1.aux_sym_352 h2)
  have h_step_40752 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have aux_sym_8532 : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := log_card_le_lem_12 h_step_30044
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_step_40752, Real.log_nonneg hN1]
  have h_step_45446 : auxDef_10189 (aux_sym_9859 (finsetDef_12 Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [finsetDef_12, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [AuxNs325.aux_lem_7182 (by omega), AuxNs325.aux_lem_7182 (by omega)] at h0
      exact (AuxNs325.aux_sym_2394 _ _).injective h0
    · rw [AuxNs325.aux_lem_7182 (by omega), AuxNs325.aux_lem_7182 (by omega)] at h1
      exact (AuxNs325.aux_sym_2394 _ _).injective h1
    · rw [AuxNs325.aux_lem_7182 (by omega), AuxNs325.aux_lem_7182 (by omega)] at h2
      exact (AuxNs325.aux_sym_2394 _ _).injective h2
  have hL : ∀ v : ℤ, auxDef_10189 (auxDef_13368 Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [auxDef_13368, auxDef_3995, auxDef_10829, aux_sym_1850, h0, h1, h2]
  have hT : H (aux_sym_9859 (finsetDef_12 Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (aux_le_lem_9674 h_step_30044 h_step_45446).trans aux_sym_8532
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := aux_eq_lem_12804 (W := W) (of_finset_lem_390 (finsetDef_12 Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := aux_eq_lem_12804 (W := W) (h_step_30044.aux_decl_1006 (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (aux_le_lem_9674 h_step_30044 (hL v)).trans aux_sym_8532))
  · have e := (eq_of_finset_lem_109 (W := W) (finsetDef_12 Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end aux_sym_9833
