import Proofs.PolynomialRings.TowerConstantsMvpolyPolyAbs
import Proofs.ArtinGalois.CoreArithmeticNs3692DiscrFinrankLog

section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 _root_.AbcStatement Arithmetic2.Variants.ExplicitInequalities.Torsion2 CountingFieldsBounds.CoreArithmeticNs3692

def fiveExponentialsConstant (d g : ℕ) : ℕ := tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)

def CountsFiveExponentials : Prop := UnramifiedOutsideWith fiveExponentialsConstant ∧
  DiscriminantMultiplicityWith fiveExponentialsConstant ∧ NearlyLinearWith fiveExponentialsConstant ∧ MalleUpperWith fiveExponentialsConstant ∧
      ClassGroupTorsionWith fun d l g => fiveExponentialsConstant ((d + 1) * l) g

def coreArithmeticDef_2012 (n c g : ℕ) : ℕ := tower 4 (10 ^ 7 * (2 ^ (n + 4) ^ 4 * (c + g + 1)) ^ 6)

def CombinatoricsGraphNs642 : Prop :=
  CombinatoricsGraphNs890 → IsMvpolyPolyExistsPred62 → IsMvpolyPolyCoeffLtPred4 → IsMvpolyPolyExpLePred10 →
      CoreArithmeticNs3692.IsExpCardNormExistsPred2 coreArithmeticDef_2012

def CoreArithmeticNs2376 : Prop := (∀ d g, linearRecurrenceDef_246 (CoreArithmeticNs3692.wittSubspaceDef_190 CoreArithmeticNs3692.artinGaloisDef_848
    coreArithmeticDef_2012) d g ≤
  fiveExponentialsConstant d g) ∧ ∀ d l g, sumDef_232 fiveExponentialsConstant d l g ≤ fiveExponentialsConstant ((d + 1) * l) g

end ExplicitBounds.CountingFieldsBounds.TowerConstants
