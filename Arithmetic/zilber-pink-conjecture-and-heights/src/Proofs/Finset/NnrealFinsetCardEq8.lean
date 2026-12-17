module
public import Proofs.Measure.MeasurableMeasureZmod55
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.NnrealFinsetNs8
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {Γ Δ : Type}

open Classical in
theorem card_eq_of_finset_lem_22 [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem card_eq_of_finset_lem_3 [Fintype Γ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (A : Finset Γ) :
    aux_sym_297 (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [AuxNs325.aux_eq_lem_7618 hE]
  convert card_eq_of_finset_lem_22 A

open Classical in
theorem aux_eq_lem_4212 [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, aux_sym_297 fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (aux_sym_297 fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert AuxNs325.aux_eq_lem_7618 hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem le_of_finset_card_lem_11 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : aux_sym_1797 → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_step_25479 : ∀ A : Finset (Γ × Δ), aux_sym_297 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : aux_sym_1797 → Γ} (h_step_53101 : AuxNs2909 Ê) (h₀ : aux_sym_297 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : aux_sym_1797 → Δ, AuxNs2909 (aux_sym_352 Ê Z) ∧ aux_sym_297 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := AuxNs325.aux_sym_9630 hV hV (fun a _ => a.2)
  obtain ⟨Z, aux_sym_5944, hi, aux_sym_8036⟩ := AuxNs325.aux_lem_21860 (Z := Ê) (V := fun o => (V o).2) h_step_53101.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : aux_sym_297 (fun o => (Ê o, (V o).2) ∈ A) ≤ aux_sym_297 (fun o => V o ∈ A) +
          aux_sym_297 (fun o => (Ê o, (V o).2) ≠ V o) := AuxNs325.aux_le_lem_2517 (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (aux_sym_297 fun o => (Ê o, (V o).2) ≠ V o) = aux_sym_297 fun o => Ê o ≠ (V o).1 :=
        AuxNs325.aux_eq_lem_4678 fun o => by simp [Prod.ext_iff]
      have h3 : (aux_sym_297 fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := h_step_25479 A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, aux_sym_297 fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [aux_eq_lem_4212 h_step_53101 A, ← card_eq_of_finset_lem_22 A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, aux_sym_3104.2 ⟨h_step_53101, aux_sym_5944, hi.symm⟩, aux_sym_8036⟩

open Classical in
theorem card_le_of_finset_lem_65 {α : Type} [Fintype α] [Fintype Γ] {T : aux_sym_1797 → α} (hT : AuxNs2909 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    aux_sym_297 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + aux_sym_297 (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : aux_sym_297 (fun o => φ (T o) ∈ A) ≤ aux_sym_297 (fun o => T o ∈ S) + aux_sym_297 (fun o => T o ∉ G) :=
    AuxNs325.aux_le_lem_2945 fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : aux_sym_297 (fun o => T o ∈ S) = S.card / Fintype.card α := card_eq_of_finset_lem_3 hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end aux_sym_9833.NnrealFinsetNs8
