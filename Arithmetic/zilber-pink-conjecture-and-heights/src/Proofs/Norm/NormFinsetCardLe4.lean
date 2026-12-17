module

public import Proofs.Finset.FinsetCardLe21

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
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

lemma card_le_lem_282 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : AuxNs6218) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), aux_sym_7322 𝒜 c nR N (aux_sym_9551 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    aux_sym_7322 𝒜 c' nR (N + 6 * B) (aux_sym_9551 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, aux_sym_5829, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (aux_sym_9551 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) aux_sym_5829 V hV
    (aux_injective_lem_229 π) (fun k _ o => (h3 k o).map fun m => (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ => h4 k) hK (fun ω hω => by simpa using aux_decl_269 (n := fun k o => n k o ω) (h5 ω hω) hB)
    (fun ω hω => ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [aux_sym_5701.aux_decl_88, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

lemma aux_exists_lem_360 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, AuxNs2832 hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := card_le_lem_282 D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ _ _ _ sd hΦ h => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_15337, ⟨Y, _, e, h_step_34068, comm⟩, state, aux_sym_3103⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (aux_sym_3103.trans hΦ)
  refine aux_sym_4958.mono ⟨X, _, ‹_›, fun k => π k.1, _, h_step_15337, ⟨Y, _, e, h_step_34068, fun k => comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left aux_sym_4386 (by omega))
    (one_mul aux_sym_10766).ge le_rfl
  simpa [Fintype.card_sigma] using
    aux_le_lem_479 hr h_step_15337 aux_sym_3103 (Nat.le_add_left _ (c' + 6))

end
end aux_sym_4249.AuxNs385.AuxNs429
