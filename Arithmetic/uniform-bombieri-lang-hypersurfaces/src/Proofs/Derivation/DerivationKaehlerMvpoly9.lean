module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open MvPolynomial

variable (k : ℕ)

def mvpolyLocalizationDef_6 : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (mvpolyLocalizationDef_6 k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (mvpolyLocalizationDef_6 k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (mvpolyLocalizationDef_6 k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def auxDef_6680 : Module.Basis (Fin k) (mvpolyLocalizationDef_6 k) Ω[mvpolyLocalizationDef_6 k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def aux_decl_570 :
    Module.Basis (Fin k) (mvpolyLocalizationDef_6 k) (Derivation ℚ (mvpolyLocalizationDef_6 k) (mvpolyLocalizationDef_6 k)) :=
  (auxDef_6680 k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (mvpolyLocalizationDef_6 k))

theorem mvpoly_alg_hom_eq_lem_61 (i j : Fin k) :
    aux_decl_570 k j (algebraMap (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, aux_decl_570 k j y = (auxDef_6680 k).dualBasis j (KaehlerDifferential.D ℚ (mvpolyLocalizationDef_6 k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (mvpolyLocalizationDef_6 k) (algebraMap (MvPolynomial (Fin k) ℚ) (mvpolyLocalizationDef_6 k) (X i)) =
      auxDef_6680 k i := by
    rw [auxDef_6680, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end aux_sym_5167.V.AuxNs1561
