import Mathlib
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly16

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566

open UpperHalfPlane aux_sym_1422

noncomputable section

def aux_sym_8248 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ aux_sym_8248 k x

def aux_sym_10288 (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def aux_sym_5701 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (aux_sym_8248 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def AuxStruct232 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * aux_sym_5701 n δ B e A D) ^ aux_sym_10288 B

def AuxNs823 {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def mvpolyComplexCoeffDef_7 {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def AuxNs5915 (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = aux_sym_8934 τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def aux_sym_270 {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (aux_sym_1422.C.aux_sym_3604 t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, complexDef_637 (x i) → AuxNs5915 X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ complexDef_637 (x i) → complexDef_349 N (x i) (x k) → (N : ℝ) ≤ X

def mvpolyIdealComplexDef_27 : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → AuxNs823 δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → mvpolyIdealAlgHomDef_14 {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (mvpolyIdealComplexDef_21 p i k i' k' X).Finite ∧
          ((mvpolyIdealComplexDef_21 p i k i' k' X).ncard : ℝ) ≤
            (aux_sym_8248 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def mvpolyIdealComplexDef_36 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyIdealComplexDef_50 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ auxDef_12854 x i k ∧ auxDef_12854 x i' k'}

def auxDef_2178 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (aux_sym_1422.C.aux_sym_3604 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) K₀ → Module.finrank (aux_sym_1422.C.aux_sym_3604 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → AuxNs823 δ p →
      mvpolyComplexCoeffDef_7 (K₀ : Set ℂ) p → mvpolyIdealAlgHomDef_7 p →
        (mvpolyIdealComplexDef_36 p).Finite ∧ ((mvpolyIdealComplexDef_36 p).ncard : ℝ) ≤ aux_sym_5701 n δ B e A D ∧
          ∀ x ∈ mvpolyIdealComplexDef_36 p, aux_sym_270 K₀ (aux_sym_5701 n δ B e A D) (AuxStruct232 n δ B e A D) x

def intermediateFieldMvpolyFinrankDef_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (aux_sym_1422.C.aux_sym_3604 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) K₀ → Module.finrank (aux_sym_1422.C.aux_sym_3604 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → AuxNs823 δ p →
      mvpolyComplexCoeffDef_7 (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ mvpolyIdealComplexDef_50 p, ∃ y ∈ mvpolyIdealComplexDef_50 p, x i ≠ y i) → (∃ x ∈ mvpolyIdealComplexDef_50 p, ∃ y ∈ mvpolyIdealComplexDef_50 p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ mvpolyIdealComplexDef_50 p, ¬ complexDef_349 N (x i) (x k)) →
        {x | x ∈ mvpolyIdealComplexDef_50 p ∧ complexDef_637 (x i) ∧ complexDef_637 (x k)}.Finite ∧
          (({x | x ∈ mvpolyIdealComplexDef_50 p ∧ complexDef_637 (x i) ∧ complexDef_637 (x k)}.ncard : ℕ) : ℝ) ≤ aux_sym_5701 n δ B e A D ∧
            ∀ x ∈ mvpolyIdealComplexDef_50 p, complexDef_637 (x i) → complexDef_637 (x k) →
              aux_sym_270 K₀ (aux_sym_5701 n δ B e A D) (AuxStruct232 n δ B e A D) x

theorem aux_lem_9788 (x : ℕ) : aux_sym_8248 0 x = x := rfl
theorem aux_eq_lem_13993 (k x : ℕ) : aux_sym_8248 (k + 1) x = 2 ^ aux_sym_8248 k x := rfl
theorem aux_eq_lem_11865 : aux_sym_8248 2 3 = 256 := by decide
theorem AuxNs5915.of_complex_lem_290 {X : ℝ} {x : ℂ} (h : AuxNs5915 X x) : complexDef_637 x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem of_mvpoly_ideal_lem_32 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : mvpolyComplexCoeffDef_7 Set.univ p := by
  unfold mvpolyComplexCoeffDef_7
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end AuxNs1566
