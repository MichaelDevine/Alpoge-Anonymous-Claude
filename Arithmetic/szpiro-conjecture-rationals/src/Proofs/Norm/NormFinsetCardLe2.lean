module

public import Proofs.Finset.FinsetCardLe6

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

private lemma aux_le_lem_479 {x d r c t : ℕ} {Ψ Φ aux_sym_10766 : ℝ} (hr : 0 < r) (hx : x ≤ aux_sym_10766) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * aux_sym_10766 ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * aux_sym_10766 ^ 2 := by gcongr

lemma card_le_lem_282 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : AuxNs6218) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), aux_sym_7322 𝒜 c nR N (aux_sym_9551 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → aux_sym_7322 𝒜 c' nR (N + 6 * B) (aux_sym_9551 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, aux_sym_5829, V, h_step_38185, ref, state, aux_sym_7055, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (aux_sym_9551 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) aux_sym_5829 V ref (aux_injective_lem_229 _)
    (fun k _ o => (aux_sym_7055 k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl h_step_38185 le_rfl le_rfl le_rfl
  · simpa using aux_decl_269 (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [aux_sym_5701.aux_decl_88] using sq ω hω

lemma aux_exists_lem_360 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, AuxNs2832 hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := card_le_lem_282 D hr c
  obtain ⟨t, h1, aux_sym_10106, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_15337, ⟨Y, _, e, h_step_34068, comm⟩, state, aux_sym_3103⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, h_step_34068.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.aux_lt_lem_660 h1) (aux_sym_3103.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have h_step_23665 : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [h_step_23665]
  exact aux_le_lem_479 hr h_step_15337 aux_sym_3103 hd

end
end aux_sym_4249.AuxNs385.AuxNs429
