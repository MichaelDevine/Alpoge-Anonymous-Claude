module
public import Proofs.CoreArithmetic.FieldMatrix8

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

abbrev toF {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι 𝔽 :=
  t.map (algebraMap O 𝔽)

abbrev toCoreArithmeticNs16 {O : Type} [CommRing O] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι O :=
  t.map (Int.castRingHom O)

structure TensorLiouvilleNs6 (𝔽 O : Type) [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    (M : ConvexMeasureNs826.{0} 𝔽) (P : Nat.Primes) (𝔓 : Ideal O) where
  inj : Function.Injective (algebraMap O 𝔽)
  convex_measure_eq_lem_1214 : M.mass_2 = 1
  T : Closed2
  val_fld_5954 : CoreArithmeticNs3730.{0} O
  iso : ∀ (κ : Type) [Fintype κ], val_fld_5954.toCoreArithmeticNs170.Sub κ ≃o T.Sub κ
  prop_fld_112 : ∀ {κ : Type} [Fintype κ] (A B : val_fld_5954.toCoreArithmeticNs170.Sub κ), T.rel (iso κ A) (iso κ B) = val_fld_5954.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : val_fld_5954.toCoreArithmeticNs170.Sub κ),
    iso κ' (A.map (toCoreArithmeticNs16 t)) = (iso κ A).map t
  matrix_fld_22 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso κ (B.tensorLiouvilleDef_10 (toCoreArithmeticNs16 t)) = (iso κ' B).tensorLiouvilleDef_10 t
  prop_fld_232 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : val_fld_5954.toCoreArithmeticNs170.Sub κ) (B : val_fld_5954.toCoreArithmeticNs170.Sub κ'),
    iso (κ ⊕ κ') (A.convex_measure_eq_lem_4092 B) = (iso κ A).convex_measure_eq_lem_4092 (iso κ' B)
  prop_fld_2064 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T.C κ'
  prop_fld_2102 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ, ∀ S' ∈ T.C κ',
    S ⊓ iso κ (((iso κ').symm S').tensorLiouvilleDef_10 t) ∈ T.C κ
  matrix_linear_mem_of_submodule_lem_156 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    T.tensorPower r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T.tensorPower r S)).map t)
  prop_fld_140 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T.C κ,
    ∀ S' ∈ T.C κ', T.tensorPower r (S ⊓ iso κ (((iso κ').symm S').tensorLiouvilleDef_10 t)) =
      T.tensorPower r S ⊓ iso κ (((iso κ').symm (T.tensorPower r S')).tensorLiouvilleDef_10 t)
  prop_fld_2112 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T.o.pow κ)).map t) ≤ T.o.pow κ'
  val : O → ℕ
  matrix_linear_prop_lem_254 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  val_fld_5942 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T.tensorPower (val a : ℝ) S
  IsPolynomialRingsExistsPred102 : ∀ {κ : Type} [Fintype κ], M.Sub κ →o T.Sub κ
  prop_fld_224 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 S) ∧ T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 S) = ConvexMeasureNs826.matrixLinearDef_900 S
  prop_fld_1888 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    IsPolynomialRingsExistsPred102 (S.convex_measure_eq_lem_4092 S' : M.Sub (κ ⊕ κ')) = (IsPolynomialRingsExistsPred102 S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 S')
  core_arithmetic_eq_of_matrix_prime_lem_12 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ'),
    IsPolynomialRingsExistsPred102 (S ⊓ S'.tensorLiouvilleDef_10 (toF t)) = IsPolynomialRingsExistsPred102 S ⊓ iso κ (((iso κ').symm (IsPolynomialRingsExistsPred102 S')).tensorLiouvilleDef_10 t)
  convex_measure_eq_of_matrix_lem_88 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    iso κ' (((iso κ).symm (IsPolynomialRingsExistsPred102 S)).map t) ≤ IsPolynomialRingsExistsPred102 (S.map (toF t))

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

def polynomial_rings_le_of_nat_deg_lem (t : Matrix κ' κ O) (S : B.T.Sub κ) : B.T.Sub κ' := B.iso κ' (((B.iso κ).symm S).map t)

def core_arithmetic_eq_of_prime_lem_4 (t : Matrix κ' κ O) (S : B.T.Sub κ') : B.T.Sub κ := B.iso κ (((B.iso κ').symm S).tensorLiouvilleDef_10 t)

def norm_iff_lem : Place (M.Sub Unit) :=
  Place.convexMeasureDef_302 B.T B.convex_measure_eq_lem_1214 B.IsPolynomialRingsExistsPred102 (fun S => (B.prop_fld_224 S).1) (fun S => (B.prop_fld_224 S).2)

def tau_2 (t : Matrix κ' κ O) (S : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.IsPolynomialRingsExistsPred102 (S.map (toF t))) (B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 S))

def matrixPrimeDef_8 (S S' : M.Sub κ) : ℝ≥0∞ := B.T.rel (B.IsPolynomialRingsExistsPred102 (S ⊔ S')) (B.IsPolynomialRingsExistsPred102 S ⊔ B.IsPolynomialRingsExistsPred102 S')

end TensorLiouvilleNs6

structure CoreArithmeticNs2216 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : ConvexMeasureNs826.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓) (ι : O →+* PrimeZmodPrimeStruct P)
    (R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)) where
  ker : RingHom.ker ι = 𝔓
  val_fld_6486 : R.mass_2 = 1
  red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.toCoreArithmeticNs170.Sub κ
  convex_measure_eq_lem_6836 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (M := R) (red S) = ConvexMeasureNs826.matrixLinearDef_900 S
  witt_subspace_eq_lem_2762 : red (⊤ : M.Sub Unit) = ⊤
  matrix_linear_eq_of_finrank_lem_2 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : M.Sub κ) (S' : M.Sub κ'),
    red (S.convex_measure_eq_lem_4092 S' : M.Sub (κ ⊕ κ')) = (red S).convex_measure_eq_lem_4092 (red S')
  convex_measure_le_of_matrix_lem_34 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    (red S).map (t.map ι) ≤ red (S.map (toF t))
  prop_fld_1956 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    R.rel (red (S.map (toF t))) ((red S).map (t.map ι)) ≤ B.tau_2 t S
  prop_fld_2214 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
    ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((red S).map (t.map ι)) = B.T.artinGaloisDef_56 (B.polynomial_rings_le_of_nat_deg_lem t (B.IsPolynomialRingsExistsPred102 S))

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def primeDef_126 (y : M.F) : R.F := FilteredRingGrading.convex_measure_prop_lem_10 (Z.red (κ := Unit)) (fun S => Z.convex_measure_eq_lem_6836 S) Z.witt_subspace_eq_lem_2762 y

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
