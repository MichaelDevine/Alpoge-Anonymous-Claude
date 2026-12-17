module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.Derivation.DerivationMatrixDetNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_5167.V.AuxNs6735
open Fintype (card)

private theorem card_option_le_lem_8 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem eq_of_option_lem_39 (X : AuxStruct16) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    optionDef_92 X ξ π o i = X.T i ∨ ∃ b j, optionDef_92 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [optionDef_92, auxDef_7670, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem aux_lt_lem_216 (X : AuxStruct16) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (aux_sym_8036 : o ≠ none) :
    optionDef_133 (optionDef_45 o) < optionDef_133 o ∧
      ∀ i ≠ optionDef_117 hs o, optionDef_92 X ξ π (optionDef_45 o) i = optionDef_92 X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl aux_sym_8036
  · by_cases hk : (k : ℕ) = 0
    · have hp : optionDef_45 (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : optionDef_45 (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem aux_lem_10997 : auxDef_5348 := by
  intro aux_sym_900 X hs B _ ξ hξ
  have hT : aux_sym_7846 X.D X.T ≠ 0 := by
    intro h
    have h1 := prod_eq_lem_136 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => aux_sym_900 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, aux_sym_7846 X.D (optionDef_92 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show aux_sym_7846 X.D (auxDef_7670 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrix_det_lt_lem]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, optionDef_92 X ξ π, none, optionDef_45, optionDef_133, optionDef_117 hs,
    card_option_le_lem_8 B X.s, eq_of_option_lem_39 X ξ π, rfl, prod_eq_lem_136 X,
    fun o => ⟨hη o, aux_ne_zero_lem_170 (hη o), ?_⟩, rfl, aux_lt_lem_216 X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end aux_sym_5167.V.aux_sym_7037.Field
