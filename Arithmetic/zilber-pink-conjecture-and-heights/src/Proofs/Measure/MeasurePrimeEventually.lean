module
public import Proofs.Measure.MeasureSubgroupZmod4
import Proofs.Measure.MeasurableMeasureIntegrable168
import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurePrimeEventuallyDefs
public import Proofs.Measure.MeasureZmodPrimeLe66

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_57.AuxNs34]
open aux_sym_10020
theorem _root_.aux_sym_5167.aux_sym_57.eventually_lem_24 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, AuxNs6111 s.aux_sym_36 s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_57.aux_lem_1510 3 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_57.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine aux_sym_3054 (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_57.eventually_le_lem_35 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, s.t⁻¹ / 2 ≤ √(aux_sym_197 s.aux_sym_36) ∧ √(aux_sym_197 s.aux_sym_36) ≤ s.t⁻¹ := by
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_lem_24,
    aux_sym_5167.aux_sym_57.aux_lem_1510 1 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.aux_sym_36 = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.aux_sym_5122⟩⟩
  have := h.fld_1878
  rw [e] at this ⊢
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_57.eventually_le_lem_43 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, 0 ≤ (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ∧
    (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_lem_24,
    aux_sym_5167.aux_sym_57.aux_lem_1510 1 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_57.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.aux_sym_36 s.lam := by linarith [h.aux_sym_4805]
  have h₄ : 0 ≤ aux_sym_197 s.aux_sym_36 := by linarith [h.fld_1878, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.aux_sym_36 s.lam * aux_sym_197 s.aux_sym_36 ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.aux_sym_5122, h.small]
    _ = s.lam := by ring
section aux_sym_10526
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n j : ℕ} {lam η α : ℝ} (T : AuxStruct14 W n lam η)
end aux_sym_10526
end aux_sym_4249.aux_sym_1256.AuxNs284
