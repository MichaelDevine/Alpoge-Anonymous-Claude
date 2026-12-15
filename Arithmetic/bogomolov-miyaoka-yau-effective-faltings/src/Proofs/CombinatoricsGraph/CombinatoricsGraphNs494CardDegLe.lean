import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs494

abbrev IsCardDegLePred (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def IsCombinatoricsGraphLePred76 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then IsCardDegLePred (δ - 3) else ∅

abbrev CombinatoricsGraphStruct24 (δ : ℕ) : Type := (Fin 3 × IsCombinatoricsGraphLePred76 δ) ⊕ IsCardDegLePred (δ - 2)

abbrev CombinatoricsGraphStruct36 (δ : ℕ) : Type := IsCardDegLePred (2 * δ - 4)

def IsMvpolyPolyLtPred12 (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def matrix_linear_prop_lem_1608 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ IsCardDegLePred n,
    if IsMvpolyPolyLtPred12 α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def mvpolyPolyMatrixDef_50 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => matrix_linear_prop_lem_1608 n α (F i) j

def matrixMvpolyPolyDef_14 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : CombinatoricsGraphStruct24 δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (mvpolyPolyMatrixDef_50 (δ - 1) α.1 fun i => pderiv i G).det

def matrixCoeffDef_24 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (CombinatoricsGraphStruct24 δ) (CombinatoricsGraphStruct36 δ) R :=
  Matrix.of fun r γ => (matrixMvpolyPolyDef_14 δ G r).coeff γ.1

theorem card_le_lem_708 (n : ℕ) : (IsCardDegLePred n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem card_le_lem_1242 (δ : ℕ) :
    (IsCombinatoricsGraphLePred76 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold IsCombinatoricsGraphLePred76
  split_ifs with h
  · rw [card_le_lem_708, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem card_abs_exists_lem_18 (δ : ℕ) : Fintype.card (CombinatoricsGraphStruct24 δ) = Fintype.card (CombinatoricsGraphStruct36 δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, card_le_lem_1242, card_le_lem_708, card_le_lem_708]
  rcases Nat.lt_or_ge δ 3 with h | h
  · simp only [show ¬ 3 ≤ δ by omega, ↓reduceIte, show δ - 2 = 0 by omega,
      show 2 * δ - 4 = 0 by omega, mul_zero, zero_add]
  · obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    simp only [h, ↓reduceIte]
    rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 + 2 = k + 3 by omega,
      show 2 * (k + 3) - 4 + 2 = 2 * k + 4 by omega]
    have key : ∀ a : ℕ, ((a.choose 2 : ℕ) : ℚ) = a * (a - 1) / 2 := fun a => Nat.cast_choose_two ℚ a
    have : ((3 * (k + 2).choose 2 + (k + 3).choose 2 : ℕ) : ℚ) = ((2 * k + 4).choose 2 : ℕ) := by
      push_cast; rw [key, key, key]; push_cast; ring
    exact_mod_cast this

def mvpolyPolyMatrixDef_150 (δ : ℕ) : CombinatoricsGraphStruct36 δ ≃ CombinatoricsGraphStruct24 δ := (Fintype.equivOfCardEq (card_abs_exists_lem_18 δ)).symm

def mvpolyPolyMatrixDef_60 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (CombinatoricsGraphStruct36 δ) (CombinatoricsGraphStruct36 δ) R :=
  (matrixCoeffDef_24 δ G).submatrix (mvpolyPolyMatrixDef_150 δ) id

def mvpolyPolySumDef_76 (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ IsCardDegLePred δ, monomial μ (X μ)

def mvpolyPolyDetDef_16 (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (mvpolyPolyMatrixDef_60 δ (mvpolyPolySumDef_76 δ)).det

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CombinatoricsGraphNs18.CombinatoricsGraphNs494
