module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs5594

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_det_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (AuxNs265 p))
    (hM : IsUnit M.det) : AuxNs564 M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem aux_eq_lem_8815 (h_step_10567 : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {x y : M.F}
    (h : ∀ ε > 0, aux_sym_7087 x y ε) : x = y := by
  have hx : eventuallyFilterDef_6 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using AuxNs4096.aux_sym_7087.aux_sym_169 x le_rfl⟩
  have hy : eventuallyFilterDef_6 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_step_10567 p M (fun _ => x)).2.1 x y hx hy

end AuxNs5594

open AuxNs5594 in
theorem aux_lem_15183 : AuxNs5594 := by
  intro h_step_10567 p _ _ W n ζ ξ κ _ _ _ h_step_39066 hT σ _ _ M a hM hbase A _ _ Z w aux_sym_5944 hw
  obtain ⟨E, hE, h_step_42453⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) aux_sym_5944 hw
    (fun b => by cases b
                 · exact of_matrix_det_lem_2 1 (by simp)
                 · exact of_matrix_det_lem_2 M hM)
  have aux_sym_1626 : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_step_39066.base E a hE).symm
  refine aux_eq_lem_8815 h_step_10567 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_step_42453 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [aux_sym_1626] at top
  simpa using (top.symm.trans bot)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
