module
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private def auxDef_11595 : w.AuxNs3 := ⟨∅, fun _ => AuxNs423.o, fun q => (w.aux_sym_195 q).aux_eq_zero_lem_1065⟩

private theorem aux_eq_lem_9763 (x : w.W.M.F) : w.aux_sym_7532 (auxDef_11595 w) x = w.aux_decl_136 x := by
  simp [AuxStruct6.aux_sym_7532, auxDef_11595]

theorem AuxNs1686.dist_le_lem_214 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.aux_sym_49 x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.AuxNs1526 y ∧ AuxNs3783 y δ (R + 2 * δ) ∧ w.aux_decl_136 y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_step_47938⟩ := hy₀.aux_decl_82 hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_step_47938⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold AuxNs3783
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem AuxNs1686.dist_log_le_lem_32 {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (aux_sym_10730 : w.AuxNs1526 y)
    (aux_sym_403 : w.AuxNs1526 z) (hy : AuxNs3783 y δ S) (hz : AuxNs3783 z δ S) :
    w.aux_decl_136 (y ⊞₂ z) ≤ w.aux_decl_136 y + w.aux_decl_136 z + w.aux_sym_9065 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (aux_sym_360 L), ∑ p ∈ s, w.auxDef_958 p y z S * w.logCardDef_9 p ≤
        w.aux_decl_136 y + w.aux_decl_136 z + w.aux_sym_9065 * S * Real.log (2 * S / δ)) ∧
      ∀ p : aux_sym_360 L, dist (w.auxDef_6224 p (y ⊞₂ z)) (w.auxDef_6224 p y ⊞₂ w.auxDef_6224 p z) ^ 2 ≤ 8 * S * w.auxDef_958 p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have h_step_25479 : ∀ s : Finset (aux_sym_360 L), w.aux_decl_136 (y ⊞₂ z) + ∑ p ∈ s, w.logCardDef_9 p * w.auxDef_958 p y z S ≤
      w.aux_decl_136 y + w.aux_decl_136 z + w.aux_sym_9065 * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.fld_2853.box y z δ S hδ hS aux_sym_10730 aux_sym_403 hy hz (auxDef_11595 w) s (fun _ _ q hq => by simp [auxDef_11595] at hq)
    simpa only [aux_eq_lem_9763] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using h_step_25479 ∅
  · have h0 := Ext.aux_sym_5700 w.toExt (Ext.aux_lem_31526 w.toExt aux_sym_10730 aux_sym_403)
    have h1 := h_step_25479 s
    have h2 : ∑ p ∈ s, w.auxDef_958 p y z S * w.logCardDef_9 p = ∑ p ∈ s, w.logCardDef_9 p * w.auxDef_958 p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := AuxStruct6.aux_eq_lem_10998 w.toAuxStruct6 p aux_sym_10730 aux_sym_403 hS0
    have i := AuxStruct6.aux_le_lem_10045 w.toAuxStruct6 p y z
    linarith

end aux_sym_9833.Field.AuxNs305
