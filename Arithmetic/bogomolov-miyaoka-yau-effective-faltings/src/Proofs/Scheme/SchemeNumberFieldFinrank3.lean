import Proofs.Scheme.SchemeIntermediateFieldNumberField29

noncomputable section
namespace aux_sym_5167.AuxNs2369
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def numberFieldDef_179 : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ

def AuxStruct323.schemeNumberFieldFinrankDef (Φ : AuxStruct323) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.AuxStruct11 E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ auxDef_197 (σ.x.1 ≫ i) s a ∧ auxDef_197 (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)

def numberFieldDef_196 (γ n : ℕ) (h : numberFieldDef_179) : Prop := ∃ (Φ : AuxStruct323) (ν ν' : ℕ)
  (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ) (c : ℝ), schemeDef_130 Φ.π Φ.aux_decl_95 ∧
    Φ.schemeDef_181 (n - 1) ∧ 0 < k ∧ aux_decl_163 Φ.aux_decl_95 s r k ∧ ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.aux_sym_2928 = γ → P.aux_sym_327 = n - 1 → ∃ w, Φ.schemeNumberFieldFinrankDef s r k (n - 1) P w ∧ |h F P - w| ≤ c

def Pair.aux_sym_8494 {F : Type} [Field F] [NumberField F] (P : Pair F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {l | ¬ P.auxDef_2097 (l.valuation F).valuationSubring}

def Pair.aux_decl_261 {F : Type} [Field F] [NumberField F] (P : Pair F) : ℝ :=
  (∑ᶠ l ∈ P.aux_sym_8494, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) / finrank ℚ F

def numberFieldDef_158 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.aux_sym_8494.Finite

def numberFieldFinrankDef_110 : Prop := ∀ γ n r : ℕ, 1 ≤ n → 1 ≤ r → 3 < 2 * γ + n → ∀ ε > (0 : ℝ), ∀ h, numberFieldDef_196 γ n h →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r → ∀ P : Pair F, P.C.aux_sym_2928 = γ → P.aux_sym_327 = n - 1 →
    h F P ≤ (1 + ε) * P.aux_decl_261 + C

def auxDef_1826 : Prop := ∃ h, numberFieldDef_196 0 4 h

end aux_sym_5167.AuxNs2369
