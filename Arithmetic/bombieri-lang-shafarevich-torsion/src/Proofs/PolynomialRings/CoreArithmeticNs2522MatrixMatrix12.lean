import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs1806
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def matrixMatrixDef_12 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def IsPolynomialRingsIffPred28 (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure ComplexAnalyticNs28 (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  deriv_eq_zero_fld : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def polynomialRingsDef_776 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * computableDef_38 g 2).factorial

def IsDiscrFinrankMatrixExistsPred (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open SchemesCurvesGaloisNs4 NumberField in
  ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) ∧ SchemesCurvesStruct78 (U := U) t u ∧ MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ matrixMatrixDef_12 Ω) ∧ (∀ z ∈ matrixMatrixDef_12 Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def IsComputableCardExistsPred : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, IsDiscrFinrankMatrixExistsPred n Λ → ∃ Λ' ∈ S, IsPolynomialRingsIffPred28 Λ Λ'

end CoreArithmeticNs2522
