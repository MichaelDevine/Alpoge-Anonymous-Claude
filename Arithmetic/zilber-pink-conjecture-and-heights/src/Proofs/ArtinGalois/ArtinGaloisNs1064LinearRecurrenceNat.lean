import Proofs.ArtinGalois.CoreArithmeticNs1450CoreArithmeticNs3170
import Proofs.MatrixLinear.MatrixLinearNs1452Std

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1064
open Matrix Complex PolynomialRingsNs280 NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 IsMvpolyPolyExistsPred54 val_iff_lem_160 ArtinGaloisNs1828)
open CoreArithmeticNs1450 (CoreArithmeticNs3170 PolynomialRingsNs1332 CoreArithmeticNs3798 MatrixLinearNs2330)

def LinearRecurrenceNatNs8 {p : ℕ} (v : ArtinGaloisNs2550 p) : Prop := ∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖
def IsValIffPred16 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : ArtinGaloisNs2550 p, LinearRecurrenceNatNs8 v ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε
def IsPrimeExistsPred8 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) y γ, LinearRecurrenceNatNs8 v → CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y →
    (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ IsMvpolyPolyExistsPred54 p (p ^ c') γ w δ
def IsConvexMeasureEqPred220 (S : WittSubspaceNs1120) : Prop := IsDedekindZetaDiffOnDiffExistsPred → ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B →
  (∀ i, |t i| ≤ B) → submoduleDef_248 t ∈ U → (∀ a ∈ U, ad D.L ℚ (submoduleDef_248 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, LinearRecurrenceNatNs8 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PolynomialRingsNs1684.Sub p E U t y x γ w 𝔱
theorem artin_galois_eq_lem_1736 {S : WittSubspaceNs1120} (h : CoreArithmeticNs1450.IsPrimeExistsPred8 S) : IsPrimeExistsPred8 S := fun D s r₀ _ hr =>
  let ⟨c, c', ζ, a, b, f⟩ := h D s r₀ hr
  ⟨c, c', ζ, a, b, fun p v y γ _ => f p v y γ⟩

variable {n l : ℕ} (H : ArtinGaloisNs1828 n l) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) {R : Type} [CommRing R] (A : Subring R) (ϖ : Rˣ)
def ConvexMeasureNs1968 (μ : Fin l → ℤ) (b : CoreArithmeticNs1920 n R) : Prop := ∃ k ∈ MatrixLinearNs1452.G H Λ A, ∃ k' ∈ MatrixLinearNs1452.G H Λ A, b = k * H.tensorPower μ ϖ * k'
def IsAbsIffPred30 (ν : Fin l → ℤ) (k : CoreArithmeticNs1920 n R) : Prop := k ∈ MatrixLinearNs1452.G H Λ A ∧ H.tensorPower (-ν) ϖ * k * H.tensorPower ν ϖ ∈ MatrixLinearNs1452.G H Λ A
def IsDiffDerivInjEventuallyPred : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, MatrixLinearNs1452.IsIdealExistsPred O ϖ → MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring →
  ∀ μ ν b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ConvexMeasureNs1968 H Λ O.toSubring ϖ μ b →
    ConvexMeasureNs1968 H Λ O.toSubring ϖ μ (H.tensorPower (-ν) ϖ * b * H.tensorPower ν ϖ) → ∃ μ' k₀ k k',
      (∃ w ∈ MatrixLinearNs1452.G H Λ O.toSubring, ∀ u, w * H.tensorPower μ u = H.tensorPower μ' u * w) ∧ IsAbsIffPred30 H Λ O.toSubring ϖ ν k₀ ∧
      IsAbsIffPred30 H Λ O.toSubring ϖ (ν + μ') k ∧ IsAbsIffPred30 H Λ O.toSubring ϖ ν k' ∧ b = k₀ * k * H.tensorPower μ' ϖ * k'
def IsPolyNatDegExistsPred : Prop := MatrixLinearNs1452.CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O →
  MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring → ∀ ν k, IsAbsIffPred30 H Λ O.toSubring ϖ ν k → ∃ B : CoreArithmeticNs1920 _ (Polynomial F),
    (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ B.map (Polynomial.eval 1) ∈ MatrixLinearNs1452.T H O.toSubring ∧
    IsAbsIffPred30 H Λ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) ν B

end PureShimura.ArtinGaloisNs1064
