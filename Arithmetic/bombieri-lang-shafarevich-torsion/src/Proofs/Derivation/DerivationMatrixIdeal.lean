module
public import Proofs.Derivation.DerivationMatrixAlgHom3
public import Proofs.Matrix.MatrixDetLinearMap12
public import Proofs.Derivation.DerivationLinearMapLocalizationEq
public import Proofs.Localization.LocalizationAlgHom
public import Proofs.Measure.MeasureDerivationKaehler2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

abbrev auxDef_9557 (g : ℕ) : Type := AuxNs2370 (auxDef_10433 g)

instance : Algebra ℂ (auxDef_9557 g) := AuxNs2370.algHomDef_11 ℂ (auxDef_10433 g)

instance : IsScalarTower ℂ (auxDef_10433 g) (auxDef_9557 g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (auxDef_9557 g) := charZero_of_injective_algebraMap (algebraMap ℂ (auxDef_9557 g)).injective

def algHomComplexDef_19 (g : ℕ) : aux_sym_765 g →ₐ[ℂ] auxDef_9557 g :=
  (IsScalarTower.toAlgHom ℂ (auxDef_10433 g) (auxDef_9557 g)).comp (algHomComplexDef_21 g)

theorem aux_injective_lem_72 : Function.Injective (algHomComplexDef_19 g) :=
  (IsFractionRing.injective (auxDef_10433 g) (auxDef_9557 g)).comp aux_injective_lem_58

def localizationRingHomDef_4 (g : ℕ) : FractionRing (aux_sym_765 g) →+* auxDef_9557 g :=
  IsFractionRing.lift (g := (algHomComplexDef_19 g).toRingHom) aux_injective_lem_72

def algHomDef_256 (M : ℕ) (c : aux_sym_10374 g M) : auxDef_9557 g :=
  algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_6720 M c)

theorem aux_ne_zero_lem_680 (M : ℕ) (c : aux_sym_10374 g M) : algHomDef_256 M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (aux_ne_zero_lem_1014 M c)

def derivationComplexDef_9 (j : Fin g) : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g) :=
  (derivation_alg_hom_eq_of_localization_lem_2 (nonZeroDivisors (auxDef_10433 g)) (aux_sym_7453 j)).choose

@[simp]
theorem alg_hom_lem_183 (j : Fin g) (F : auxDef_10433 g) :
    derivationComplexDef_9 j (algebraMap (auxDef_10433 g) (auxDef_9557 g) F) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (aux_sym_7453 j F) :=
  (derivation_alg_hom_eq_of_localization_lem_2 (nonZeroDivisors (auxDef_10433 g)) (aux_sym_7453 j)).choose_spec F

def auxDef_640 (M : ℕ) (e : aux_sym_10374 g M) (j : Fin g) : auxDef_9557 g :=
  algHomComplexDef_19 g (auxDef_13853 g * multisetDef_2 {j} M e)

def auxDef_5615 (g c : ℕ) : auxDef_9557 g := c * algHomComplexDef_19 g (auxDef_13853 g ^ 2)

structure AuxNs4417 (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (auxDef_9557 g)] where
  injective : Function.Injective (algebraMap B (auxDef_9557 g))
  mem_range : ∀ b : B, algebraMap B (auxDef_9557 g) b ∈ (localizationRingHomDef_4 g).range
  aux_sym_2710 : IsUnit (2 : B)
  root : B
  alg_hom_complex_fld : algebraMap B (auxDef_9557 g) root = algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M)
  null : aux_sym_10374 g M → B
  alg_hom_fld_14 : ∀ a, algebraMap B (auxDef_9557 g) (null a) = algHomComplexDef_19 g (aux_sym_3115 M a)
  minor : (Fin g → aux_sym_10374 g M) → B
  alg_hom_fld_9 : ∀ E, algebraMap B (auxDef_9557 g) (minor E) = c * algHomComplexDef_19 g (matrixDetDef_33 M E)
  aux_sym_2128 : Ideal.span (Set.range minor) = ⊤
  ideal_fld_2 : ∀ s, Ideal.span (null '' {a | auxDef_4810 a s}) = ⊤

end aux_sym_5167.aux_sym_6953
