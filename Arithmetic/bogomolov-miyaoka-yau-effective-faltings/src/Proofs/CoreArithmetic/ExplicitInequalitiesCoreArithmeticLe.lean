module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2198

@[expose] public section

namespace Arithmetic2.V.Bounded2.ExplicitInequalities

open AbcStatement NumberField Height Module Arithmetic2.V.EffectiveForm

def IsCoreArithmeticLePred24 : Prop :=
  IsPolynomialRingsLePred138 → ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → CoreArithmeticNs3170 (coreArithmeticDef_2678 G) ∧ ∀ b, G b ≤ coreArithmeticDef_2678 G b

def IsCoreArithmeticLePred72 : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → MatrixLinearNs1126 G (wittSubspaceDef_390 G) → MatrixLinearNs1126 H (wittSubspaceDef_390 H)

def AbelianHeightsNs174 : Prop := Lang.AbelianHeightsNs174

def ArtinGaloisNs442 : Prop := Lang.ArtinGaloisNs442

def IsCoreArithmeticEqPred2392 : Prop := Lang.IsCoreArithmeticEqPred2392

end Arithmetic2.V.Bounded2.ExplicitInequalities
