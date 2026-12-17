module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def weierstrassNumberFieldFinrankDef_77 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))) (ξ : L), W.Δ ≠ 0 → p.Prime → auxDef_5059 ≤ p →
    IsPrimitiveRoot ξ 12 → addOrderOf T = p → (∀ w ∈ S, weierstrassNumberFieldAlgHomDef_5 W p T w) →
      ht (aux_sym_4971 W) ≤ log p ^ 3 ∨
        (∑ w ∈ S, (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W * (aux_sym_4971 W - 1728))) : ℝ) *
          log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (aux_sym_4971 W) / 5000 + log p ^ 3

def weierstrassNumberFieldFinrankDef_73 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    auxDef_12270 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ weierstrassMatrixZmodDef_4 W p →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + log p ^ 2

def auxDef_9099 : Prop :=
  weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → weierstrassNumberFieldFinrankDef_77 → weierstrassGaloisNumberFieldDef_2 →
    AuxNs599 → weierstrassNumberFieldFinrankDef_28 → weierstrassNumberFieldFinrankDef_22 → weierstrassNumberFieldFinrankDef_31 → weierstrassNumberFieldFinrankDef_73 →
      weierstrassNumberFieldFinrankDef_50

end AuxNs3019
