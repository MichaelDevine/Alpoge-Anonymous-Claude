import Proofs.WittSubspace.MatrixLinearNs2646WittSubspace586

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm
open AbcStatement (ht)
open Fintype (card)

def PolynomialRingsNs1832 : Prop := ∀ (F E γ σ : Type) [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] (s r : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (π : E →ₗ[F] F)
  (c : γ → F) (t : Fin s → F) (ϑ : F),
  (∀ (w : γ ⊕ Fin s → E) l,
    π (𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) = 𝒮.polynomialRingsDef_630 c t ϑ (π ∘ w) l) ∧
  ∀ w : γ → E, 𝒮.IsDerivSumEqZeroPred2 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w →
    𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (π ∘ w)

def IsExpCoeffNormLePred : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] (s r n N : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ (c : γ → F)
  (B : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_step_hyp_47282 (D : 𝓞 F),
  𝒮.ConvexMeasureNs10 ρ (algebraMap F E ∘ c) n z q t₀ h_step_hyp_47282 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → (∀ b k, z b k ∈ y) →
  (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) → (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular2 c t ϑ → ∀ b I (u : Fin s → E), 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 →
    (∀ j, 𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) (I j) = 0) →
    ∀ l, ∃ (e : Fin n → Fin N → E) (f : Fin n → Fin N → F),
      (∀ k j, IsIntegral ℤ (e k j) ∧ ∀ τ : E →+* ℂ, ‖τ (e k j)‖ ≤ 2 * Real.exp ((n - k : ℕ) * B)) ∧
      (∀ k j (w : FinitePlace F), (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) → w (f k j) ≤ 1) ∧
      (∀ k j (w : InfinitePlace F), (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) → w (f k j) ≤ 1) ∧
      (algebraMap F E (D : F) *
          𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ n +
        ∑ k, (∑ j, e k j * algebraMap F E (f k j)) * (algebraMap F E (D : F) *
          𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l) ^ (k : ℕ) = 0

def IsMatrixLinearEqZeroPred26 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E] (s r n N : ℕ)
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (B R : ℝ) (y : Finset E) (z : Fin (card σ) → γ → E) q t₀ h_step_hyp_47282 (D : 𝓞 F)
  (ω : E), 𝒮.ConvexMeasureNs10 ρ (algebraMap F E ∘ c) n z q t₀ h_step_hyp_47282 → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N →
  (∀ b k, z b k ∈ y) → (∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)) →
  (∀ φ : F →+* ℂ, ‖φ (D : F)‖ ≤ Real.exp B) →
  (∀ x ∈ y, IsIntegral ℤ (algebraMap F E (D : F) * x) ∧
    ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (D : F) * x)‖ ≤ 2 * Real.exp B) →
  IsIntegral ℤ ω → (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ R) →
  ∀ (t : Fin s → F) (ϑ : F), 𝒮.Regular2 c t ϑ → ∀ b,
    𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) ∧
    ∀ I v, 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 →
      (∀ j, 𝒮.polynomialRingsDef_630 c t ϑ
        (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) (I j) = 0) → ∀ l,
      (∀ w : FinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          1) ∧
      ∀ w : InfinitePlace F, (∀ I', w (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ w (𝒮.mvpolyPolyMvpolyDef c t ϑ I)) →
        w (𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) v) l) ≤
          finrank F E * (R * (2 * (2 * N * Real.exp B)))

def WittSubspaceNs850 : Prop := PolynomialRingsNs1832 → IsExpCoeffNormLePred → FinPlaceSumStruct → WittSubspaceNs684 → IsMatrixLinearEqZeroPred26

def IsSubmoduleExistsPred70 : Prop := ∀ (F γ σ E : Type) [Field F] [CharZero F] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] [Field E] [Algebra F E] [FiniteDimensional F E] (s r : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → F)
  (y : Finset E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_step_hyp_47282 : E) (Ω : Finset E), (∀ b k, z b k ∈ y) →
  (∀ ω ∈ Ω, ω ∈ Algebra.adjoin F (y : Set E)) →
  Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (Ω : Set E) →
  𝒮.IsMvpolyPolySumExistsPred (algebraMap F E ∘ c) t₀ h_step_hyp_47282 z → ∃ IsCoreArithmeticExistsPred526 : Fin (card σ) → Option (E × Fin (card σ)),
    (∀ b p, IsCoreArithmeticExistsPred526 b = some p → p.1 ∈ Ω) ∧ 𝒮.IsMvpolyPolySumExistsPred (algebraMap F E ∘ c) t₀ h_step_hyp_47282 fun b k =>
      algebraMap F E ((IsCoreArithmeticExistsPred526 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k))

def IsWittSubspaceEqPred414 : Prop := WittSubspaceNs276 → IsSubmoduleExistsPred70

def IsWittSubspaceEqPred830 : Prop := CardNatDegStruct → LinearRecurrenceNs100 → FinrankSubmoduleStruct12 → IsSubmoduleExistsPred70 → IsMatrixLinearEqZeroPred26 →
  Arithmetic2.PointBounds.IsFinrankCardCoeffExistsPred

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
