module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.MatrixLinear.ArtinGaloisNs3096MatrixLinearNe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open Arithmetic2.V.ArtinGaloisNs3096
open Fintype (card)

private theorem combinatorics_graph_le_lem_1624 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem combinatorics_graph_exists_lem_230 (X : PolynomialRingsNs44) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    absAbsDef_12 X ξ π o i = X.T i ∨ ∃ b j, absAbsDef_12 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [absAbsDef_12, IsMatrixDetLtPred6, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem combinatorics_graph_ne_lem_18 (X : PolynomialRingsNs44) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (coeff_ne_zero_of_val_lem : o ≠ none) :
    absDef_514 (absDef_180 o) < absDef_514 o ∧
      ∀ i ≠ absDef_448 hs o, absAbsDef_12 X ξ π (absDef_180 o) i = absAbsDef_12 X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl coeff_ne_zero_of_val_lem
  · by_cases hk : (k : ℕ) = 0
    · have hp : absDef_180 (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : absDef_180 (some (b, k)) =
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

theorem combinatorics_graph_ne_zero_lem_184 : IsPolynomialRingsEqPred592 := by
  intro matrixDef_68 X hs B _ ξ hξ
  have hT : abelianHeightsDef_608 X.D X.T ≠ 0 := by
    intro h
    have h1 := matrix_prod_eq_lem_16 X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => matrixDef_68 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, abelianHeightsDef_608 X.D (absAbsDef_12 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show abelianHeightsDef_608 X.D (IsMatrixDetLtPred6 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrix_det_lt_lem]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, absAbsDef_12 X ξ π, none, absDef_180, absDef_514, absDef_448 hs,
    combinatorics_graph_le_lem_1624 B X.s, combinatorics_graph_exists_lem_230 X ξ π, rfl, matrix_prod_eq_lem_16 X,
    fun o => ⟨hη o, matrix_linear_ne_zero_lem_130 (hη o), ?_⟩, rfl, combinatorics_graph_ne_lem_18 X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end Arithmetic2.V.EffectiveForm.Field
