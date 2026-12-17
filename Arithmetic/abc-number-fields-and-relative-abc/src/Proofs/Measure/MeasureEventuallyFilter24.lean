import Proofs.Measure.MeasureSubgroupZmod
import Proofs.Measure.MeasurableMeasureIntegrable32
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureZmodEventually7
import Proofs.Measure.MeasureZmodPrimeLe18

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_lem_24 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
    AuxNs6111 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_2357.aux_lem_1510 3 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ht hl
  have h : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ := by positivity
  refine aux_sym_3054 (by change 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2; positivity) ?_ hl
  change (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_43 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 0 ≤
    (1 + 3 / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ∧
    (1 + 3 / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤
        s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lem_24,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam := by linarith [h.aux_sym_4805]
  have h₄ : 0 ≤ aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := by linarith [h.fld_1878, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤
        (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.aux_sym_5122, h.small]
    _ = s.lam := by ring
end aux_sym_4249.aux_sym_1256.AuxNs284
