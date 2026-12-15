module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureNs1244
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

abbrev PrimeZmodPrimeStruct (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (PrimeZmodPrimeStruct P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (PrimeZmodPrimeStruct P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (PrimeZmodPrimeStruct P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure MatrixLinearNs110 extends ConvexMeasureNs210 ℚ where
  prod : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toConvexMeasureNs210.ConvexMeasureNs104 S' ∧ ConvexMeasureNs2062.convexMeasureDef_34 S S' < ε
  pl : Nat.Primes → Place (M.Sub Unit)
  prop_fld_412 : ∀ ℓ, (pl ℓ).B = Set.univ
  coeffAbsSumDef : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    CoreArithmeticNs170.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.tensorPower (padicValInt ℓ q) S
  IsPolynomialRingsExistsPred102 : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toCoreArithmeticNs170.Sub ι
  prop_fld_2220 : ∀ ℓ S, IsPolynomialRingsExistsPred102 ℓ S = (pl ℓ).IsPolynomialRingsExistsPred102 S
  prop_fld_224 : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι),
    (pl ℓ).T.ConvexMeasureNs26 (IsPolynomialRingsExistsPred102 ℓ S) ∧ (pl ℓ).T.artinGaloisDef_56 (IsPolynomialRingsExistsPred102 ℓ S) = ConvexMeasureNs826.matrixLinearDef_900 S
  prop_fld_1888 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 ℓ (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (IsPolynomialRingsExistsPred102 ℓ S).convex_measure_eq_lem_4092 (IsPolynomialRingsExistsPred102 ℓ S')
  core_arithmetic_eq_of_matrix_prime_lem_12 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    IsPolynomialRingsExistsPred102 ℓ (S ⊓ S'.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t)) = IsPolynomialRingsExistsPred102 ℓ S ⊓ (IsPolynomialRingsExistsPred102 ℓ S').tensorLiouvilleDef_10 t
  convex_measure_eq_of_matrix_lem_88 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (IsPolynomialRingsExistsPred102 ℓ S).map t ≤ IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ t))
  polynomial_rings_eq_of_mvpoly_poly_lem_238 : ∀ ℓ, (pl ℓ).T.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  prop_fld_916 : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι),
    (polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).app g (IsPolynomialRingsExistsPred102 ℓ S) = IsPolynomialRingsExistsPred102 ℓ ((act.hom g).app ι S)
  matrix_fld_18 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit)
    (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toConvexMeasureNs210.IsAbsExistsPred4) → S 0 = ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, MatrixStruct68 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 (U j)) fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (IsPolynomialRingsExistsPred102 ℓ (S (i + 1)))
        (IsPolynomialRingsExistsPred102 ℓ (S i) ⊔ CoreArithmeticNs170.Sub.suppSumDef (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (matrixDef_120 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, ConvexMeasureNs210 (PrimeZmodPrimeStruct P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  convex_measure_eq_lem_6836 : ∀ P {ι} [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := (res P).M) (red P S) = ConvexMeasureNs826.matrixLinearDef_900 S
  artin_galois_mem_lem_548 : ∀ P (x : ConvexMeasureNs406 CombinatoricsGraphNs16) a, x.CombinatoricsGraphNs34 → red P ((F x).step a) = ((res P).F x).step a
  convex_measure_eq_zero_lem_36 : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  matrix_linear_eq_of_finrank_lem_2 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.convex_measure_eq_lem_4092 S' : M.Sub (ι ⊕ κ)) = (red P S).convex_measure_eq_lem_4092 (red P S')
  convex_measure_le_of_matrix_lem_34 : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (matrixMatrixDef_262 _ t) ≤ red P (S.map (matrixMatrixDef_262 ℚ t)) ∧
    (res P).M.rel (red P (S.map (matrixMatrixDef_262 ℚ t))) ((red P S).map (matrixMatrixDef_262 _ t)) ≤
      (pl P).T.rel (IsPolynomialRingsExistsPred102 P (S.map (matrixMatrixDef_262 ℚ t))) ((IsPolynomialRingsExistsPred102 P S).map t)

namespace MatrixLinearNs110
variable (A : MatrixLinearNs110) {ι κ : Type} [Fintype ι] [Fintype κ]
def matrixMatrixPrimeDef_2 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 ℚ t))) ((A.IsPolynomialRingsExistsPred102 ℓ S).map t)).toReal
def tau_2 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.matrixMatrixPrimeDef_2 ℓ t S
theorem witt_subspace_eq_of_prime_lem_12 (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ((A.res P).mass.trans (A.mass.symm.trans (A.convex_measure_eq_lem_6836 P ⊤).symm)).le
def primeDef_126 (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (L' := (A.res P).M.Sub Unit) (A.red P) (A.convex_measure_eq_lem_6836 P) (A.witt_subspace_eq_of_prime_lem_12 P) y
def ConvexMeasureReductionNs2 (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toConvexMeasureNs210.ConvexMeasureNs104 (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toConvexMeasureNs1682.X
instance (ℓ : Nat.Primes) : MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) (A.X ℓ) := (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convexMeasureDef_44
instance (ℓ : Nat.Primes) : IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) (A.X ℓ) := ⟨(A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_5640⟩
theorem witt_subspace_eq_lem_2598 (ℓ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : A.X ℓ) :
    (A.pl ℓ).convex_measure_eq_lem_7024 (g • n) = (A.pl ℓ).convex_measure_eq_lem_7024 n ∧ g • (Chain2.o : A.X ℓ) = Chain2.o :=
  ⟨(A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_7024 g n.pt.2, (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_6376 g⟩
theorem witt_subspace_eq_zero_of_prime_lem_2 (ℓ : Nat.Primes) : (A.pl ℓ).T.MatrixLinearNs ℓ :=
  A.coeffAbsSumDef ℓ
theorem prime_eq_zero_lem_10 (y : A.M.F) (h : ∀ g : SchemesCurvesNs400 CombinatoricsGraphNs16, A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y = y) : y.matrix_linear_eq_lem_3254 = 0 :=
  A.toConvexMeasureNs210.prime_eq_zero_lem_10 A.prod (A.dense Unit) y h
def primePrimeDef_18 (ℓ : Nat.Primes) : ConvexMeasureNs1244 A.M (A.pl ℓ).T :=
  ⟨A.IsPolynomialRingsExistsPred102 ℓ, A.prop_fld_224 ℓ, A.prop_fld_1888 ℓ, A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ, A.convex_measure_eq_of_matrix_lem_88 ℓ⟩
theorem witt_subspace_eq_of_prime_lem_82 (P : Nat.Primes) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (h : x.CombinatoricsGraphNs34) : A.primeDef_126 P (A.F x) = (A.res P).F x :=
  FilteredRingGrading.ext (funext fun a => A.artin_galois_mem_lem_548 P x a h)
private theorem witt_subspace_eq_lem_2392 (ℓ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).val_fld_6074 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convexMeasureDef_598 g ((A.pl ℓ).val_fld_6074 y) := by
  have lub := (A.pl ℓ).prop_fld_572 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y)
    ((hy.image _).subset (Set.range_comp _ y.step).le)
  have IsPolynomialRingsExistsPred102 : ∀ S, (A.pl ℓ).IsPolynomialRingsExistsPred102 ((A.act.hom g).app Unit S) = (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).app g ((A.pl ℓ).IsPolynomialRingsExistsPred102 S) :=
    fun S => by rw [← A.prop_fld_2220, ← A.prop_fld_2220, A.prop_fld_916]
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_2926, IsPolynomialRingsExistsPred102] at lub
  have pure := fun S => ((A.pl ℓ).pure S).1
  refine Chain2.ext (Subtype.ext ((A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_6054 g
    (fun β => (A.pl ℓ).T.submodule_lt_lem_10 _ _ (pure _)) ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 y).pt.2)
    ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 _).pt.2) ((A.pl ℓ).prop_fld_572 y hy) ?_))
  simp only [(A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).tensorPower g _ _ (pure _)]
  exact lub
theorem convex_measure_eq_lem_3856 (ℓ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).nu_2 (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y) = g • (A.pl ℓ).nu_2 y ∧
    (A.pl ℓ).b (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) (g • n) = (A.pl ℓ).b z n := by
  have h := (A.pl ℓ).convex_measure_eq_of_cont_lem_46 _ ((A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ).convex_measure_eq_lem_5640 g) _
    (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).continuous (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g)
    (fun y => by simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureNs210.convex_measure_eq_lem_1200, ConvexMeasureNs210.convex_measure_eq_lem_6816])
    fun _ => A.witt_subspace_eq_lem_2392 ℓ g
  exact ⟨(h y n).1, (h z n).2⟩
end MatrixLinearNs110

end PlacedTensorLiouville
