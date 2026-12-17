module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

theorem AuxNs2068.aux_decl_574 {m : ℕ} [NeZero m] {τ : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) (hV : Loc V)
    (g : auxDef_4947) : AuxNs2068 τ (aux_decl_574 g E) (aux_decl_574 g V) := by
  refine ⟨h.1.aux_decl_574 g, ?_⟩
  have hA : Loc fun ω => E ω ≠ aux_sym_4713 m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, aux_sym_5952⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := aux_sym_5952 fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [aux_sym_4713, h1, h2]
  have e : (fun ω => aux_sym_4249.aux_sym_1256.aux_decl_574 g E ω ≠ aux_sym_4713 m (aux_sym_4249.aux_sym_1256.aux_decl_574 g V) ω) =
      aux_sym_4249.aux_sym_1256.aux_decl_574 g (fun ω => E ω ≠ aux_sym_4713 m V ω) := rfl
  rw [e, aux_eq_lem_7317 g hA]
  exact h.2

theorem AuxNs1686.dist_eq_of_zmod_nnreal_lem_2 (w : AuxNs1686) (P : Nat.Primes) (g : auxDef_4947) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 (P : ℕ) (aux_sym_23 P γ)) {e : aux_sym_1797 → ZMod (P : ℕ)} (he : AuxNs2909 e) :
    dist (w.A.auxDef_6224 P (g • y)) (w.aux_sym_2265 P γ e) = dist (w.A.auxDef_6224 P y) (w.aux_sym_2265 P γ (aux_decl_574 g⁻¹ e)) := by
  have hb : g⁻¹ • w.aux_sym_2265 P γ e = w.aux_sym_2265 P γ (aux_decl_574 g⁻¹ e) := by
    unfold AuxNs1686.aux_sym_2265
    rw [← Core.aux_sym_5140, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [aux_eq_lem_8263, ← smul_inv_smul g (w.aux_sym_2265 P γ e), hb, _root_.dist_smul]

end aux_sym_9833
