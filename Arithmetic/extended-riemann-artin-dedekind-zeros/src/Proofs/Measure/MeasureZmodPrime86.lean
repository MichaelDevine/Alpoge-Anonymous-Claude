module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasureFinrankSubmodule7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.MeasureZmodNs93
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_zmod_nnreal_lem_93 (hW : aux_sym_9833.auxDef_5356) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, aux_sym_9833.AuxNs5949 n (a α))
    (t : ℝ≥0) {Z : aux_sym_1797 → σ → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    AuxNs3846 (aux_sym_9833.Cone.aux_decl_413 S n a Z ⊞₂ t • aux_sym_9505 W Z) := by
  have hx : AuxNs3846 (aux_sym_9833.Cone.aux_decl_413 S n a Z) := (aux_sym_9833.Cone.aux_lem_11819 S ha).2 Z aux_sym_5944
  have hf : aux_sym_34 Z (aux_sym_9833.Cone.aux_decl_413 S n a Z) := aux_sym_9833.Cone.aux_lem_11205 S ha aux_sym_5944
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
    exact hx
  · have hd := aux_sym_7945.aux_lem_11704 (W := W) aux_sym_5944 ⟨hx.smul t⁻¹, (aux_lem_5172 Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [aux_sym_7451, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end aux_sym_10207.aux_sym_305.MeasureZmodNs93
