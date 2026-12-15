module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

def wittSubspaceDef_270 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    ArtinGaloisNs758 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure Sized2 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, AlgOfSize g₁ (P.x ∘ T) (P.x b) ∧ AlgOfSize g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, AlgOfSize g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, AlgOfSize g₁ (P.x ∘ T) (u l) ∧ AlgOfSize g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, AlgOfSize g₁ (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I)) ∧
    AlgOfSize g₁ (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I))⁻¹ ∧
    AlgOfSize g₁ (P.x ∘ T) (P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I))
  form : ∀ j b, AlgOfSize g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    AlgOfSize g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, AlgOfSize g₁ (P.x ∘ T) (f i) ∧ AlgOfSize g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    AlgOfSize g₁ (P.x ∘ T) (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i)

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
