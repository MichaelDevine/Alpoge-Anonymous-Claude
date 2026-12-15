import Proofs.AbelianHeights.ZCardStruct40

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)
open OptimalSubvarieties.MatrixLinearNs1842 (discrFinrankLogDef_6)
open Module (finrank)
open Height (logHeight logHeight₁)
def IsSchemesCurvesExistsPred116 : Prop := ∀ (k : AlgClosureLoc10) [NumberField k] (s R a m : ℕ) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (w : Fin s → k) (y : ν → k) (d : Fin s → ν → k) (Q : ν → MvPolynomial (Option (Fin s)) ℤ) (X : ∀ b, κ b → k) (e : β → ℤ),
  ContainsSpecialLinear R → s + Fintype.card ν + a + m ≤ R →
  (∀ q, MatrixLinearNs1270 (Q q) R (2 ^ R) ∧ aeval (fun o : Option _ => o.elim (y q) w) (Q q) = 0 ∧
    aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) ≠ 0 ∧
    ∀ c, d c q * aeval (fun o : Option _ => o.elim (y q) w) (pderiv none (Q q)) +
      aeval (fun o : Option _ => o.elim (y q) w) (pderiv (some c) (Q q)) = 0) →
  Indep w (A 4 R) → (∀ b, X b ≠ 0) →
  (∀ (v : AbsoluteValue k ℝ) (t : ℝ), 0 ≤ t → (∀ p q, v (p + q) ≤ Real.exp t * max (v p) (v q)) → ∃ I : Fin s → ν,
    (of fun i j => d i (I j)).det ≠ 0 ∧ ∑ b, e b * Real.log (⨆ i, v (X b i)) ≤
      a * (Real.log (v (of fun i j => d i (I j)).det) - ∑ j, 2 * Real.posLog (v (y (I j)))) + m * t) →
  ∑ b, e b * logHeight (X b) ≤ ∑ c, logHeight₁ (w c) + A 4 R * finrank ℚ k * (discrFinrankLogDef_6 k + finrank ℚ k)
def IsAbelianHeightsEqPred150 : Prop := ArtinGaloisNs298.H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20) → IsAbelianHeightsEqPred770 → IsSchemesCurvesExistsPred116
end PureShimuraBounds.Z
