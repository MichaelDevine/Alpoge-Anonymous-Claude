import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828 CoreArithmeticNs3878 Eqv submoduleMatrixMatrixDef_2)
open Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)
variable {n l : ℕ} (H : ArtinGaloisNs1828 n l) {R : Type} [CommRing R]
variable (Λ : ArtinGaloisFramesNs l) (A : Subring R)
def CoreArithmeticNs2060 (h_step_hyp_11836 : ℕ) (Sₜ : PureShimuraBounds.Y.CoreArithmeticNs2664) (P : ∀ {n l : ℕ}, ArtinGaloisNs1828 n l → ℕ → ArtinGaloisFramesNs l → Prop) : Prop := ∀ n l (H : ArtinGaloisNs1828 n l), Std H → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 H).core_arithmetic_eq_lem_264 (Sₜ)))) h_step_hyp_11836 PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem CoreArithmeticNs2060.up {h_step_hyp_25842 h_step_hyp_11836 h_step_hyp_20562 : ℕ} {Sₜ h_step_hyp_39674 : PureShimuraBounds.Y.CoreArithmeticNs2664} {P} (h_step_hyp_44006 : CoreArithmeticNs2060 (h_step_hyp_11836 := h_step_hyp_25842) (Sₜ := h_step_hyp_39674) P) [h_eq_hyp_5898 : PureShimuraBounds.Y.AbelianHeightsNs314 Sₜ h_step_hyp_39674 h_step_hyp_20562]
    [PureShimuraBounds.Y.Le (Nat.add h_step_hyp_25842 h_step_hyp_20562) h_step_hyp_11836] : CoreArithmeticNs2060 (h_step_hyp_11836 := h_step_hyp_11836) (Sₜ := Sₜ) P := @fun x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => (@h_step_hyp_44006 x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916).lift h_eq_hyp_5898
def IsAbsExistsPred212 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), ConvexMeasureSitesNs2 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, MatrixLinearNs34 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.tensorPower ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.tensorPower ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1))
def IsCoreArithmeticIffPred38 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c _ => ∃ 𝒟 : Finset (CoreArithmeticNs1920 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], ConvexMeasureSitesNs2 c (⊤ : Subring R) → ∀ g : CoreArithmeticNs1920 _ R,
    MatrixLinearNs34 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def IsCoreArithmeticExistsPred186 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), ConvexMeasureSitesNs2 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def IsCoreArithmeticExistsPred142 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, IsIdealExistsPred O ϖ → ConvexMeasureSitesNs2 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.tensorPower ν ϖ * k'
def IsCoreArithmeticExistsPred184 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), ConvexMeasureSitesNs2 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def IsIdealExistsPred60 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  ConvexMeasureSitesNs2 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), IsIdealMemPred4 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : IsPolynomialRingsEqPred490 _ O, SchemesCurvesNs156 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ SchemesCurvesNs156 H (k *ᵥ y)
def IsCoreArithmeticExistsPred200 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], ConvexMeasureSitesNs2 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : IsPolynomialRingsEqPred490 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), SchemesCurvesNs156 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def IsIdealIffPred4 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : CoreArithmeticNs1920 _ O), 2 ≤ q →
  ConvexMeasureSitesNs2 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → MatrixLinearNs34 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def IsIdealExistsPred86 : Prop := CoreArithmeticNs2060 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 1)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), ConvexMeasureSitesNs2 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.tensorPower ν ζ * k.map τ
end PureShimura.MatrixLinearNs1452
