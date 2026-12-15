import Proofs.PolynomialRings.PolynomialRingsNs2264MvpolyPolyStruct164

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

def IsMvpolyPolyPropPred16 {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def MvpolyPolyStruct246 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.Regular2 c t ϑ → AlgebraicIndependent F T →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → IsMvpolyPolyPropPred16 c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (h_step_hyp_47282 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular2 (algebraMap F E ∘ c) t₀ h_step_hyp_47282 →
    𝒮.IsMvpolyPolySumExistsPred (algebraMap F E ∘ c) t₀ h_step_hyp_47282 (fun b k => algebraMap F E (z b k)) →
      IsMvpolyPolyExistsPred246 (G g) (G g * (H + |h|)) t ∨ 𝒮.IsMvpolyPolySumExistsPred c t ϑ z

def IsPolynomialRingsEqPred1052 : Prop := PolynomialRingsNs1424 → ∀ a G, WittSubspaceNs1180 a G → MvpolyPolyStruct164 G^[3] →
  MvpolyPolyStruct246 a G^[4]
end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
