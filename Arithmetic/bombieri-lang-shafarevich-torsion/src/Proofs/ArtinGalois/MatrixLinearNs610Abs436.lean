import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.ArtinGalois.CPoly30

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610

open UpperHalfPlane PolynomialRingsNs360

noncomputable section

def absDef_436 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ absDef_436 k x

def ackermannBound (B : ℕ) : ℕ := 10 ^ 58 * (B + 4)

def AbelianHeightsNs314 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ :=
  (absDef_436 40 (n + δ + B + e + 2 ^ 16) : ℝ) * (2 * A * D) ^ ((1 : ℝ) / e)

def CoreArithmeticNs2664 (n δ B e : ℕ) (A : ℝ) (D : ℕ) : ℝ := (2 * A * D * AbelianHeightsNs314 n δ B e A D) ^ ackermannBound B

def PolynomialRingsDegreesNs {n : ℕ} (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ i k : Fin n, i ≠ k → ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ δ ∧
    MvPolynomial.rename ![i, k] G ∈ p

def IsMvpolyPolySubmoduleEqZeroPred {n : ℕ} (K : Set ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = Ideal.span {F | F ∈ p ∧ ∀ m, F.coeff m ∈ K}

def ArtinGaloisNs2718 (X : ℝ) (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧
    x = discrDef_12 τ ∧ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ X

def ConvexMeasurePermNs {n r : ℕ} {t : Fin r → ℂ} (K₀ : IntermediateField (PolynomialRingsNs360.C.MatrixLinearNs972 t) ℂ) (Y X : ℝ)
    (x : Fin n → ℂ) : Prop :=
  FiniteDimensional K₀ (IntermediateField.adjoin K₀ (Set.range x)) ∧
    (Module.finrank K₀ (IntermediateField.adjoin K₀ (Set.range x)) : ℝ) ≤ Y ∧
      (∀ i, IsCM (x i) → ArtinGaloisNs2718 X (x i)) ∧
        ∀ (i k : Fin n) (N : ℕ), ¬ IsCM (x i) → IsPolynomialRingsExistsPred266 N (x i) (x k) → (N : ℝ) ≤ X

def IsMvpolyPolyIdealNePred6 : Prop :=
  ∀ (n δ h : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ h → p.IsPrime →
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) ≤ 1 → PolynomialRingsDegreesNs δ p →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsMvpolyPolyPropPred132 {i, k, i', k'} p →
        ∀ X : ℝ, 1 ≤ X → (mvpolyPolyDef_448 p i k i' k' X).Finite ∧
          ((mvpolyPolyDef_448 p i k i' k' X).ncard : ℝ) ≤
            (absDef_436 36 (n + δ + h + 2 ^ 16) : ℝ) * X ^ ((1 : ℝ) / h)

def IsAbsMvpolyPolyExistsPred2 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyPolyDef_1024 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ IsMvpolyPolyIdealExistsPred180 x i k ∧ IsMvpolyPolyIdealExistsPred180 x i' k'}

def IsWittSubspaceEqPred242 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (PolynomialRingsNs360.C.MatrixLinearNs972 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ → Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → PolynomialRingsDegreesNs δ p →
      IsMvpolyPolySubmoduleEqZeroPred (K₀ : Set ℂ) p → IsMvpolyPolyPropPred74 p →
        (IsAbsMvpolyPolyExistsPred2 p).Finite ∧ ((IsAbsMvpolyPolyExistsPred2 p).ncard : ℝ) ≤ AbelianHeightsNs314 n δ B e A D ∧
          ∀ x ∈ IsAbsMvpolyPolyExistsPred2 p, ConvexMeasurePermNs K₀ (AbelianHeightsNs314 n δ B e A D) (CoreArithmeticNs2664 n δ B e A D) x

def IsMvpolyPolyIdealLePred10 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (n δ e D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (PolynomialRingsNs360.C.MatrixLinearNs972 t) ℂ)
      (p : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ e → AlgebraicIndependent ℚ t →
      FiniteDimensional (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ → Module.finrank (PolynomialRingsNs360.C.MatrixLinearNs972 t) K₀ ≤ D →
      p.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ p) = 1 → PolynomialRingsDegreesNs δ p →
      IsMvpolyPolySubmoduleEqZeroPred (K₀ : Set ℂ) p → ∀ i k : Fin n, i ≠ k →
      (∃ x ∈ mvpolyPolyDef_1024 p, ∃ y ∈ mvpolyPolyDef_1024 p, x i ≠ y i) → (∃ x ∈ mvpolyPolyDef_1024 p, ∃ y ∈ mvpolyPolyDef_1024 p, x k ≠ y k) →
      (∀ N : ℕ, ∃ x ∈ mvpolyPolyDef_1024 p, ¬ IsPolynomialRingsExistsPred266 N (x i) (x k)) →
        {x | x ∈ mvpolyPolyDef_1024 p ∧ IsCM (x i) ∧ IsCM (x k)}.Finite ∧
          (({x | x ∈ mvpolyPolyDef_1024 p ∧ IsCM (x i) ∧ IsCM (x k)}.ncard : ℕ) : ℝ) ≤ AbelianHeightsNs314 n δ B e A D ∧
            ∀ x ∈ mvpolyPolyDef_1024 p, IsCM (x i) → IsCM (x k) →
              ConvexMeasurePermNs K₀ (AbelianHeightsNs314 n δ B e A D) (CoreArithmeticNs2664 n δ B e A D) x

theorem witt_subspace_eq_zero_lem_90 (x : ℕ) : absDef_436 0 x = x := rfl
theorem artin_galois_eq_lem_8892 (k x : ℕ) : absDef_436 (k + 1) x = 2 ^ absDef_436 k x := rfl
theorem artin_galois_eq_lem_7456 : absDef_436 2 3 = 256 := by decide
theorem ArtinGaloisNs2718.artin_galois_eq_lem_3396 {X : ℝ} {x : ℂ} (h : ArtinGaloisNs2718 X x) : IsCM x := by
  obtain ⟨τ, a, b, c, h1, h2, h3, -⟩ := h
  exact ⟨τ, a, b, c, h1, h2, h3⟩
theorem coeff_abs_mem_of_mvpoly_poly_lem_4 {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : IsMvpolyPolySubmoduleEqZeroPred Set.univ p := by
  unfold IsMvpolyPolySubmoduleEqZeroPred
  have : {F | F ∈ p ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} = (p : Set _) := by
    ext F; simp
  rw [this, Ideal.span_eq]

end

end MatrixLinearNs610
