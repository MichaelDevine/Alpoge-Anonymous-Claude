import Proofs.ArtinGalois.CoreArithmeticNs1734WittSubspaceNs282
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {p : ℕ} (e : Loc p)
def IsCoreArithmeticMemPred26 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring K) →
  ∀ g : CoreArithmeticNs1920 _ K, g.map ι ∈ MatrixLinearNs1452.G H Λ ⊤ → g ∈ MatrixLinearNs1452.G H Λ ⊤
def IsCoreArithmeticExistsPred484 : Prop := ∀ s : PolynomialRingsNs1658, PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 s) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun ε => PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 s) (PureShimuraBounds.Y.convex_measure_le_lem_54 2) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < ε ∧ ∀ p (e : Loc p), e.toPolynomialRingsNs1658 = s → c < p → ∀ (F : Subfield ℂ) (T : WittSubspaceNs282 p ε e.K F), e.ConvexMeasureNs74 T →
  ∀ Λ ϱ (B : ℕ), e.WittSubspaceNs24 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ MatrixLinearNs1452.T e.H ⊤, ∃ h_step_hyp_29182 ∈ MatrixLinearNs1452.G e.H Λ (⊤ : Subring F),
    h_step_hyp_29182.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_step_hyp_29182 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_step_hyp_29182⁻¹ * h_step_hyp_29182.map g ∈ MatrixLinearNs1452.N e.H Λ T.O.toSubring
def IsAbsExistsPred34 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  MatrixLinearNs1452.IsIdealExistsPred O v → MatrixLinearNs1452.ConvexMeasureSitesNs2 c O.toSubring → ∀ k ∈ MatrixLinearNs1452.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : IsPolynomialRingsEqPred490 _ F, AbelianHeightsNs112 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ CoreArithmeticNs3732 H μ (k * ex H Z)
def IsAbsExistsPred262 : Prop := MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : WittSubspaceNs282 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ArtinGaloisNs1064.ConvexMeasureNs1968 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ MatrixLinearNs1452.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ MatrixLinearNs1452.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ MatrixLinearNs1452.N H Λ T.O.toSubring) →
  ∃ h ∈ MatrixLinearNs1452.G H Λ (⊤ : Subring K), (∃ k ∈ MatrixLinearNs1452.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.tensorPower μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ MatrixLinearNs1452.G H Λ (⊤ : Subring K), PolynomialRingsNs244 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ MatrixLinearNs1452.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ MatrixLinearNs1452.G H Λ T.W.toSubring ∧
    ∃ w ∈ MatrixLinearNs1452.N H Λ (⊤ : Subring F), ∃ k ∈ MatrixLinearNs1452.G H Λ T.O.toSubring, PolynomialRingsNs244 T.O T.v k ∧ CoreArithmeticNs3732 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def IsCoreArithmeticEqPred284 : Prop := MatrixLinearNs1452.IsIdealIffPred4 → MatrixLinearNs1452.IsIdealExistsPred86 → IsAbsExistsPred262
def IsCoreArithmeticEqPred970 : Prop := IsArtinGaloisExistsPred310 → IsCoreArithmeticMemPred26 → IsCoreArithmeticExistsPred484 → IsAbsExistsPred34 → IsAbsExistsPred262 → IsCoreArithmeticExistsPred476
end PureShimura.CoreArithmeticNs1734
