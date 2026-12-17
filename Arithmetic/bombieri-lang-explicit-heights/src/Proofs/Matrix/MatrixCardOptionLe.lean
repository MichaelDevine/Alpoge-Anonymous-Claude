module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.Derivation.DerivationMatrixDetNeZero

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_5167.V.AuxNs6735
open Fintype (card)

private theorem card_option_le_lem_9 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem eq_of_option_lem_39 (X : AuxStruct16) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    optionDef_92 X ξ π o i = X.T i ∨ ∃ b j, optionDef_92 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change auxDef_7670 X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, auxDef_7670 X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold auxDef_7670
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem aux_lt_lem_216 (X : AuxStruct16) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    optionDef_133 (optionDef_45 (some (b, k))) < optionDef_133 (some (b, k)) ∧
      ∀ i ≠ optionDef_117 hs (some (b, k)),
        optionDef_92 X ξ π (optionDef_45 (some (b, k))) i = optionDef_92 X ξ π (some (b, k)) i := by
  have aux_sym_8036 : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [optionDef_45, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [aux_sym_8036 i hi]; omega)).symm
  · rw [optionDef_45, ite_eq_right hk]
    refine ⟨by simp only [optionDef_133]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), aux_sym_8036 i hi]

theorem aux_lem_10997 : auxDef_5348 := by
  intro aux_sym_900 X hs B _ ξ hξ
  have hT : aux_sym_7846 X.D X.T ≠ 0 := fun h => by
    simpa [h] using prod_eq_lem_136 X
  choose π hπ using fun b => aux_sym_900 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, aux_sym_7846 X.D (optionDef_92 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change aux_sym_7846 X.D (auxDef_7670 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrix_det_lt_lem]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, optionDef_92 X ξ π, none, optionDef_45, optionDef_133,
    optionDef_117 hs, card_option_le_lem_9 B X.s, eq_of_option_lem_39 X ξ π, rfl, prod_eq_lem_136 X,
    fun o => ⟨hη o, aux_ne_zero_lem_170 (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) aux_sym_8036
    · exact absurd rfl aux_sym_8036
    · exact aux_lt_lem_216 X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end aux_sym_5167.V.aux_sym_7037.Field
