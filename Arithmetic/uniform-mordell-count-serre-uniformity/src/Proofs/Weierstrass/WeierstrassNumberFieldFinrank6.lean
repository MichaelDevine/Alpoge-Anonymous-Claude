module
public import Proofs.NumberField.NumberFieldFinrankLog5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def aux_sym_7900 (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def aux_sym_4393 (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def auxDef_8128 (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (aux_sym_7900 v x : ℝ) - b * max 0 (aux_sym_7900 v (x - 1) : ℝ) - c * max 0 (-(aux_sym_7900 v x) : ℝ))

def finrankSumDef_2 (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), auxDef_8128 a b c v x * aux_sym_4393 v) / finrank ℚ F

def AuxNs5239 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def AuxNs6688 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, AuxNs5239 v (C • W) ∧ v.valuation F (C • W).Δ = 1

def weierstrassDef_25 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, AuxNs5239 v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def aux_sym_164 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if AuxNs6688 v W then 0 else if weierstrassDef_25 v W then 1 else 2

def auxDef_3628 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if AuxNs6688 v W then 0 else 1) * aux_sym_4393 v) / finrank ℚ F

def weierstrassFinrankSumDef_2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_164 v W : ℝ) * aux_sym_4393 v) / finrank ℚ F

def weierstrassDef_31 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, AuxNs5239 v (C • W) ∧
    aux_sym_7900 v (C • W).Δ = n}

def weierstrassFinrankSumDef (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (weierstrassDef_31 v W : ℝ) * aux_sym_4393 v) / finrank ℚ F

end aux_sym_5167.AuxNs1866
