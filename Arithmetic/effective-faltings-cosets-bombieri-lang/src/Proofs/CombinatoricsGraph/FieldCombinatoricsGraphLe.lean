module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.MatrixLinear.ArtinGaloisNs3096MatrixLinearNe

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.Field
open Arithmetic2.V.ArtinGaloisNs3096
open Fintype (card)

private theorem combinatorics_graph_le_lem_1648 (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem combinatorics_graph_exists_lem_230 (X : PolynomialRingsNs44) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    absAbsDef_12 X ξ π o i = X.T i ∨ ∃ b j, absAbsDef_12 X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change IsMatrixDetLtPred6 X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, IsMatrixDetLtPred6 X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold IsMatrixDetLtPred6
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem combinatorics_graph_ne_lem_18 (X : PolynomialRingsNs44) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    absDef_514 (absDef_180 (some (b, k))) < absDef_514 (some (b, k)) ∧
      ∀ i ≠ absDef_448 hs (some (b, k)),
        absAbsDef_12 X ξ π (absDef_180 (some (b, k))) i = absAbsDef_12 X ξ π (some (b, k)) i := by
  have coeff_ne_zero_of_val_lem : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [absDef_180, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [coeff_ne_zero_of_val_lem i hi]; omega)).symm
  · rw [absDef_180, ite_eq_right hk]
    refine ⟨by simp only [absDef_514]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), coeff_ne_zero_of_val_lem i hi]

theorem combinatorics_graph_ne_zero_lem_184 : IsPolynomialRingsEqPred592 := by
  intro matrixDef_68 X hs B _ ξ hξ
  have hT : abelianHeightsDef_608 X.D X.T ≠ 0 := fun h => by
    simpa [h] using matrix_prod_eq_lem_16 X
  choose π hπ using fun b => matrixDef_68 X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, abelianHeightsDef_608 X.D (absAbsDef_12 X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change abelianHeightsDef_608 X.D (IsMatrixDetLtPred6 X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [matrix_det_lt_lem]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, absAbsDef_12 X ξ π, none, absDef_180, absDef_514,
    absDef_448 hs, combinatorics_graph_le_lem_1648 B X.s, combinatorics_graph_exists_lem_230 X ξ π, rfl, matrix_prod_eq_lem_16 X,
    fun o => ⟨hη o, matrix_linear_ne_zero_lem_130 (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) coeff_ne_zero_of_val_lem
    · exact absurd rfl coeff_ne_zero_of_val_lem
    · exact combinatorics_graph_ne_lem_18 X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end Arithmetic2.V.EffectiveForm.Field
