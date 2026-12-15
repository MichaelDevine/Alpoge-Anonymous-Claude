module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeighted

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def IsMvpolyPolyLogHeightExistsPred52 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (wittSubspaceDef_922 t) ≤ IsPrimeSpectrumIdealNormIdealExistsPred46 (wittSubspaceDef_378 t) +
          1 / ((n : ℝ) + 1) * logHeightSumDef (wittSubspaceDef_378 t) + log |(discr F : ℝ)| + (C d n : ℝ)

def IsAbelianHeightsEqPred102 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, ExplicitInequalities.IsMvpolyPolyLogHeightExistsPred40 E C → IsMvpolyPolyLogHeightExistsPred52 (fun d n => 4 * E 5 d n) (C 5)

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities
