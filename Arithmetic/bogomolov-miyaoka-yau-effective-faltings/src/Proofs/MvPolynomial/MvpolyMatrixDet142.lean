import Mathlib

noncomputable section

open MvPolynomial Matrix

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs22

abbrev finsetDef_264 (n : ℕ) : Finset (Fin 3 →₀ ℕ) := Finset.univ.finsuppAntidiag n

def finsetDef_396 (δ : ℕ) : Finset (Fin 3 →₀ ℕ) := if 3 ≤ δ then finsetDef_264 (δ - 3) else ∅

abbrev auxDef_7774 (δ : ℕ) : Type := (Fin 3 × finsetDef_396 δ) ⊕ finsetDef_264 (δ - 2)

abbrev auxDef_11790 (δ : ℕ) : Type := finsetDef_264 (2 * δ - 4)

def auxDef_2348 (α μ : Fin 3 →₀ ℕ) : Fin 3 := if α 0 < μ 0 then 0 else if α 1 < μ 1 then 1 else 2

variable {R : Type*} [CommRing R]

def aux_decl_810 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    MvPolynomial (Fin 3) R :=
  ∑ μ ∈ finsetDef_264 n,
    if auxDef_2348 α μ = j then monomial (μ - Finsupp.single j (α j + 1)) (F.coeff μ) else 0

def matrixDef_138 (n : ℕ) (α : Fin 3 →₀ ℕ) (F : Fin 3 → MvPolynomial (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) R) :=
  Matrix.of fun i j => aux_decl_810 n α (F i) j

def mvpolyDetDef_7 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : auxDef_7774 δ → MvPolynomial (Fin 3) R
  | .inl (i, β) => monomial β.1 1 * pderiv i G
  | .inr α => (matrixDef_138 (δ - 1) α.1 fun i => pderiv i G).det

def matrixCoeffDef_5 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (auxDef_7774 δ) (auxDef_11790 δ) R :=
  Matrix.of fun r γ => (mvpolyDetDef_7 δ G r).coeff γ.1

theorem card_eq_lem_119 (n : ℕ) : (finsetDef_264 n).card = (n + 2).choose 2 := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

theorem card_lem_171 (δ : ℕ) :
    (finsetDef_396 δ).card = if 3 ≤ δ then (δ - 1).choose 2 else 0 := by
  unfold finsetDef_396
  split_ifs with h
  · rw [card_eq_lem_119, show δ - 3 + 2 = δ - 1 by omega]
  · rfl

theorem card_eq_lem_130 (δ : ℕ) : Fintype.card (auxDef_7774 δ) = Fintype.card (auxDef_11790 δ) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, card_lem_171, card_eq_lem_119, card_eq_lem_119]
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

def auxDef_13351 (δ : ℕ) : auxDef_11790 δ ≃ auxDef_7774 δ := (Fintype.equivOfCardEq (card_eq_lem_130 δ)).symm

def mvpolyMatrixDef_11 (δ : ℕ) (G : MvPolynomial (Fin 3) R) : Matrix (auxDef_11790 δ) (auxDef_11790 δ) R :=
  (matrixCoeffDef_5 δ G).submatrix (auxDef_13351 δ) id

def mvpolySumDef_38 (δ : ℕ) : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ) :=
  ∑ μ ∈ finsetDef_264 δ, monomial μ (X μ)

def mvpolyDetDef_4 (δ : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ :=
  (mvpolyMatrixDef_11 δ (mvpolySumDef_38 δ)).det

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs287.MvpolyMatrixNs22
