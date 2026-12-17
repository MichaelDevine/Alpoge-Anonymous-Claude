module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField20

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module
open scoped Classical

def weierstrassGaloisIntermediateFieldDef_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (aux_sym_4971 W)) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
      aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def AuxNs2974 : Prop :=
  weierstrassMultisetDef_2 → weierstrassDef_73 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 →
    auxDef_10491 → weierstrassGaloisIntermediateFieldDef_5

def weierstrassGaloisIntermediateFieldDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    FiniteDimensional F K →
    (∀ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 → v.valuation F (aux_sym_4971 W) ≤ 1) →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
      aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def auxDef_14195 : Prop := weierstrassGaloisIntermediateFieldDef_5 → weierstrassGaloisIntermediateFieldDef_3 → weierstrassGaloisIntermediateFieldDef_9

end AuxNs3019
