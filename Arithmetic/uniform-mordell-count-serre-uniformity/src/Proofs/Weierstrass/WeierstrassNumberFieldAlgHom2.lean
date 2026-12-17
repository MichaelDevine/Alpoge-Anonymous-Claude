module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField
open scoped Classical

def weierstrassNumberFieldAlgHomDef_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    (∀ (T : AuxNs3019.auxDef_4766 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      aux_sym_5431 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ aux_sym_7900 w (aux_sym_4971 W) → 3 ∣ aux_sym_7900 w W.Δ

def AuxNs6110 : Prop := weierstrassNumberFieldZmodDef → weierstrassDef_73 → weierstrassNumberFieldAlgHomDef_6

def AuxNs6322 : Prop :=
  weierstrassNumberFieldAlgHomDef_6 → weierstrassGaloisIntermediateFieldDef_11 → matrixDetZmodDef_3 → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 →
    AuxNs6167 → auxDef_10491 → weierstrassNumberFieldPrimeDef_9

end aux_sym_5167.AuxNs105.aux_sym_66
