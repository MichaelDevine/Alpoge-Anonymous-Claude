module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open MvPolynomial

variable (k : ℕ)

def MvpolyPolyStruct318 : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (MvpolyPolyStruct318 k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (MvpolyPolyStruct318 k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (MvpolyPolyStruct318 k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def matrixLinearDef_734 : Module.Basis (Fin k) (MvpolyPolyStruct318 k) Ω[MvpolyPolyStruct318 k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def schemesCurvesDef_206 :
    Module.Basis (Fin k) (MvpolyPolyStruct318 k) (Derivation ℚ (MvpolyPolyStruct318 k) (MvpolyPolyStruct318 k)) :=
  (matrixLinearDef_734 k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (MvpolyPolyStruct318 k))

theorem mvpoly_poly_eq_lem_2206 (i j : Fin k) :
    schemesCurvesDef_206 k j (algebraMap (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, schemesCurvesDef_206 k j y = (matrixLinearDef_734 k).dualBasis j (KaehlerDifferential.D ℚ (MvpolyPolyStruct318 k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (MvpolyPolyStruct318 k) (algebraMap (MvPolynomial (Fin k) ℚ) (MvpolyPolyStruct318 k) (X i)) =
      matrixLinearDef_734 k i := by
    rw [matrixLinearDef_734, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end Arithmetic2.V.PolynomialRingsNs496
