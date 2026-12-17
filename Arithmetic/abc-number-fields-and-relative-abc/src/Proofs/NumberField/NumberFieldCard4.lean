import Proofs.NumberField.NumberFieldMvpolyFinrank138

section

noncomputable section
namespace aux_sym_5167
open aux_sym_349

def cardDef_132 (aux_sym_10515 : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ aux_sym_10515 k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → AuxStruct12 (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 k) J₀ Q →
    wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ ((Q + 1) * aux_sym_10515 k)

theorem card_le_lem_374 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (AuxStruct24 r) ≤ aux_sym_5822 d r s l m κ ∧ 7 ≤ aux_sym_5822 d r s l m κ ∧ d + 1 ≤ aux_sym_5822 d r s l m κ ∧ m + 1 ≤
        aux_sym_5822 d r s l m κ := by
  have h1 : m + 1 ≤ aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := by
    have : m + 1 ≤ aux_sym_4230 m := by unfold aux_sym_4230; nlinarith
    nlinarith [Nat.zero_le (aux_sym_4202 d κ (d + 1)), Nat.zero_le (aux_sym_4230 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (AuxStruct24 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = aux_sym_4230 m * (l + s + 1) + aux_sym_4202 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [aux_sym_5822, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have aux_sym_10106 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_21241 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_256 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem aux_le_lem_6752 (d t : ℕ) : 2 ≤ aux_sym_9056 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold aux_sym_9056
  nlinarith

theorem le_of_number_field_lem_37 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.finrankIdealLogDef_6 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

theorem aux_sym_7083 (ε A : ℝ) : aux_sym_4157.aux_sym_6738 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end aux_sym_5167
