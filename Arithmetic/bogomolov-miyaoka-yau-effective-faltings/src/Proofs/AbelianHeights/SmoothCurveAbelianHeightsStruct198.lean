import Proofs.SchemesCurves.SmoothCurveAmple

noncomputable section
namespace Arithmetic2.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def AbelianHeightsStruct198 : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def AbelianHeightsNs544.IsAbelianHeightsPropPred18 (Φ : AbelianHeightsNs544) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.MatrixLinearNs30 E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ IsImage (σ.x.1 ≫ i) s a ∧ IsImage (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def IsPrimeSpectrumAbsExistsPred10 (γ n : ℕ) (h : AbelianHeightsStruct198) : Prop := ∃ (Φ : AbelianHeightsNs544) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), IsAmple Φ.π Φ.log_eq_lem_2 ∧
    Φ.InjAbsStruct (n - 1) ∧ 0 < k ∧ IsPresentation Φ.log_eq_lem_2 s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = γ → P.degree_2 = n - 1 → ∃ w, Φ.IsAbelianHeightsPropPred18 s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.schemes_curves_prop_lem_1272 {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.IsMvpolyPolyPropPred52 (l.valuation F).valuationSubring}

def Pair.conductor_2 {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.schemes_curves_prop_lem_1272, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def AbelianHeightsStruct172 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.schemes_curves_prop_lem_1272.Finite

def IsFinrankExistsPred192 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, IsPrimeSpectrumAbsExistsPred10 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree_2 = n - 1 →
    h F P ≤ (1 + ε) * P.conductor_2 + C

def PsiFibre : Prop := ∃ h, IsPrimeSpectrumAbsExistsPred10 0 4 h

end Arithmetic2.SmoothCurve
