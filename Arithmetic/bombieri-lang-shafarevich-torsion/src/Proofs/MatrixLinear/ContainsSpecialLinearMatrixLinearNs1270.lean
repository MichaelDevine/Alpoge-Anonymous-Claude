import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.CombinatoricsGraph.ArtinGaloisNs3042ConvexMeasureNs1104
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear
open ArtinGaloisNs2890 MvPolynomial Module ArtinGaloisNs3042
noncomputable section
variable {ν : ℕ} {L : Type} [Field L] (O : ValuationSubring L)

abbrev MatrixLinearNs1270 (ν : ℕ) (L : Type) : Type := MvPowerSeries (Fin ν) L
def AbelianHeightsNs314 (K : ℕ) (p : MatrixLinearNs1270 ν L) (t : O.ValueGroup) : Prop := ∀ α : Fin ν →₀ ℕ, α.degree ≤ K → O.valuation (p.coeff α) ≤ t
def PolynomialRingsNs1066 (P : MatrixLinearNs70 L ν) (t : O.ValueGroup) : Prop := ∀ α, O.valuation (P.coeff α) ≤ t
def ideal_deg_exists_of_mvpoly_poly_lem (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a => Fin.cons ((ξ a).coeff 0) fun i => (ξ a).coeff (Finsupp.single i 1)
structure ArtinGaloisNs88 (Φ : Fin (ν + 1) → MatrixLinearNs70 L ν) (K j : ℕ) (e : O.ValueGroup) (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (β : L) : Prop where
  ne : (ideal_deg_exists_of_mvpoly_poly_lem ξ).det ≠ 0
  val_fld_6352 : β ≠ 0
  int : ∀ a, AbelianHeightsNs314 O K (ξ a) 1
  phi : ∀ a, AbelianHeightsNs314 O K (aeval ξ (Φ a)) (O.valuation β)
  one_le : 1 ≤ e
  subsetLogPrice : ∀ a, PolynomialRingsNs1066 O (C β⁻¹ * Φ a) e
  high : ∀ (P : MatrixLinearNs70 L ν) (n : ℕ), PolynomialRingsNs1066 O P (e ^ n) → ∀ α : Fin ν →₀ ℕ, n * j < α.degree → α.degree ≤ K →
    O.valuation ((aeval ξ P).coeff α) ≤ 1
  dual : ∀ (a : Fin (ν + 1)) (α : Fin ν →₀ ℕ), j < α.degree → α.degree ≤ K →
    O.valuation (∑ b, (ideal_deg_exists_of_mvpoly_poly_lem ξ)⁻¹ a b * (ξ b).coeff α) ≤ 1
section
open Classical
variable {n b : ℕ} (g : Basis (MatrixLinearNs1768 ν (8 * n + b)) L (homogeneousSubmodule (Fin (ν + 1)) L (8 * n + b)))
def CoreArithmeticNs2686 (a : ℕ) (ξ : Fin (ν + 1) → MatrixLinearNs1270 ν L) (β : L) : L :=
  (Matrix.of fun α γ : MatrixLinearNs1768 ν (8 * n + b) => β⁻¹ ^ a * (aeval ξ (g α : MatrixLinearNs70 L ν)).coeff γ.1).det
end

end
end PolynomialRingsNs2312.ContainsSpecialLinear
