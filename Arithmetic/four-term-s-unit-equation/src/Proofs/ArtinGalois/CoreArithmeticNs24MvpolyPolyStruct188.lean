module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

def MvpolyPolyStruct188 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), Tangent2 ρ x v → Tangent2 ρ x v' → v = v'

def IsMvpolyPolyMatrixNeZeroPred12 : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), Specialises x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def IsArtinGaloisEqPred10 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : MatrixLinearStateNs σ) (X : PolynomialRingsNs44) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' →
  Specialises (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → Exceptional (G^[10] g) (x ∘ .inl)

def IsArtinGaloisExistsPred128 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyExistsPred206 G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MatrixLinearStateNs σ) (X : PolynomialRingsNs44) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' → FewOptimal (G^[30] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), Specialises (Sum.elim c' x') (Sum.elim c x) →
    Exceptional (G^[60] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c (x ∘ .inl)) ∨ ∃ z : CoreArithmeticNs62 X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def IsMvpolyPolyMatrixExistsPred150 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → IsMvpolyPolyCardLePred28 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MatrixLinearStateNs σ)
  (X : PolynomialRingsNs44) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
  Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, Tangent2 ρ x' v' ∧ (∀ s l, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (matrixDetDef_4 x' v' I)

def IsMvpolyPolyMemPred4 : Prop := MvpolyPolyStruct188 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : CoreArithmeticNs62 K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Tangent2 ρ x' v' → Tangent2 ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def IsMvpolyPolyExistsPred50 : Prop := MvpolyPolyStruct188 → PolynomialRingsStruct82 → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  Tangent2 ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (deriv_sum_eq_of_coeff_lem : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x₀ ∘ I ∘ e)) = matrixDetDef_4 x' v' I

def IsArtinGaloisLePred160 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs10.CoreArithmeticNs134 G → IsWittSubspaceNeZeroPred18 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MatrixLinearStateNs σ) (X : PolynomialRingsNs44)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (IdealIdealStruct : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (deriv_sum_eq_of_coeff_lem : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (IdealIdealStruct i))) → Sized2 (G g) X (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) c' x' →
    (∀ s l, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, AlgOfSize (G^[5] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) (matrixDetDef_4 x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (x₀ ∘ I ∘ e)) = matrixDetDef_4 x' v' I) →
    ∃ 𝒢 : Finset X.K, FewOptimal (G^[30] g) (S.ncard_supp_eq_zero_of_lin_indep_lem c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : CoreArithmeticNs62 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → IsMvpolyPolyLogHeightExistsPred58 g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          IsMvpolyPolyExistsPred246 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def IsArtinGaloisEqPred1480 : Prop := MvpolyPolyStruct188 → IsMvpolyPolyMatrixNeZeroPred12 → IsArtinGaloisEqPred10 → IsArtinGaloisExistsPred128 → IsMvpolyPolyMatrixExistsPred150 → IsMvpolyPolyMemPred4 →
  IsMvpolyPolyExistsPred50 → IsArtinGaloisLePred160 → IsWittSubspaceEqPred450

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
