module
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.DistSqrtNnrealLe2
import Proofs.Metric.DistNnrealFinset22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (A : aux_sym_279) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}

theorem finset_of_nnreal_lem_7 (hX : AuxNs2970 h_step_54834) (a b f : κ → A.M.F)
    (ha : ∀ k, aux_sym_34 (h_step_54834 k) (a k) ∧ (a k).aux_sym_181 = 0) (hb : ∀ k, aux_sym_34 (h_step_54834 k) (b k) ∧ (b k).aux_sym_181 = 0)
    (hf : ∀ k, aux_sym_34 (h_step_54834 k) (f k) ∧ (f k).aux_sym_181 = 0) (r : ℝ≥0) :
    (aux_sym_4518 Finset.univ a ⊞₂ r • aux_sym_4518 Finset.univ f) ⊞₂ (aux_sym_4518 Finset.univ b ⊞₂ r • aux_sym_4518 Finset.univ f) =
      aux_sym_4518 Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ auxDef_11741 A (h_step_54834 k) := fun k => (aux_lem_16178 A (h_step_54834 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ auxDef_11741 A (h_step_54834 k) :=
    fun k => (aux_lem_16178 A (h_step_54834 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ auxDef_11741 A (h_step_54834 k) :=
    fun k => (aux_lem_16178 A (h_step_54834 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [aux_sym_670, (dist_finset_eq_lem_6 A hX (fun k => ha k) hrf).2, (dist_finset_eq_lem_6 A hX (fun k => hb k) hrf).2,
    (dist_finset_eq_lem_6 A hX haf hbf).2]

theorem finset_eq_of_nnreal_lem_4 (hX : AuxNs2970 h_step_54834) (s f : κ → A.M.F) (hs : ∀ k, aux_sym_34 (h_step_54834 k) (s k) ∧ (s k).aux_sym_181 = 0)
    (hf : ∀ k, aux_sym_34 (h_step_54834 k) (f k) ∧ (f k).aux_sym_181 = 0) (r : ℝ≥0) :
    aux_sym_4518 Finset.univ s ⊞₂ (2 * r) • aux_sym_4518 Finset.univ f = aux_sym_4518 Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ auxDef_11741 A (h_step_54834 k) :=
    fun k => (aux_lem_16178 A (h_step_54834 k)).smul (2 * r) (f k) (hf k)
  rw [aux_sym_670, (dist_finset_eq_lem_6 A hX (fun k => hs k) h2f).2]

theorem dist_finset_eq_lem_8 (hX : AuxNs2970 h_step_54834) (x x' : κ → A.M.F) (hx : ∀ k, aux_sym_34 (h_step_54834 k) (x k) ∧ (x k).aux_sym_181 = 0)
    (hx' : ∀ k, aux_sym_34 (h_step_54834 k) (x' k) ∧ (x' k).aux_sym_181 = 0) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_finset_eq_lem_6 A hX (fun k => hx k) (fun k => hx' k)).1

theorem finset_eq_lem_162 {Δ : κ → Type} {V : ∀ k, aux_sym_1797 → Δ k} (hV : AuxNs2970 V) (hL : ∀ k, Loc (V k)) :
    aux_sym_4518 Finset.univ (fun k => aux_sym_9505 A.toAuxStruct53 (V k)) = aux_sym_9505 A.toAuxStruct53 (fun ω k => V k ω) := by
  rw [← aux_eq_lem_4154 A.toAuxStruct53 hV hL]
  simp [aux_sym_4646]

end aux_sym_9833
