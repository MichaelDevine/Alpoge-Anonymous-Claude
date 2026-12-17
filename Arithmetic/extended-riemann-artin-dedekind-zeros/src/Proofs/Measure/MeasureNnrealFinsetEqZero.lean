module
public import Proofs.Measure.MeasureZmodNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
private theorem aux_eq_zero_lem_1377 {Γ : Type} (c₀ : Γ) : H (fun _ : aux_sym_1797 => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [aux_eq_lem_2827 (fun _ => hc)]
    simp
  · rw [aux_eq_zero_lem_86 (fun _ => hc)]
    simp

open aux_sym_4249.aux_sym_1256.aux_sym_1069 in
theorem sum_le_lem_423 {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → aux_sym_1797 → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.aux_decl_151 h
  let M : Finset ι → aux_sym_1797 → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, aux_eq_zero_lem_1377]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h_step_55675 : auxDef_10189 (M (insert i s)) (aux_sym_352 (M s) (Λ i)) := by
        intro ω ω' h_step_37942
        simp only [aux_sym_352, Prod.mk.injEq] at h_step_37942
        obtain ⟨h1, h2⟩ := h_step_37942
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (aux_sym_352 (M s) (Λ i)) := aux_le_lem_9674 (Loc.aux_sym_352 (hM s) (h i)) h_step_55675
        _ ≤ H (M s) + H (Λ i) := aux_le_lem_268 (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have h_step_55675 : auxDef_10189 (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' h_step_37942
    funext i
    have := congrFun h_step_37942 i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := aux_le_lem_9674 (hM _) h_step_55675
    _ ≤ ∑ i, H (Λ i) := key _

end aux_sym_10207.AuxNs124.AuxNs5405.AuxNs2460
