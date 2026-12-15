module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart62
public import Proofs.ArtinGalois.PlacedTensorLiouvilleArtinGaloisMatrix
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart52
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs226Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleZmodZmodPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

section h_step_hyp_5840
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem convex_measure_eq_of_matrix_lem_72 {ι κ : Type} (t : Matrix κ ι ℤ) : (matrixMatrixDef_262 K t).map (algebraMap K K') = matrixMatrixDef_262 K' t := by
  ext k i
  simp

namespace ConvexMeasureNs826.BaseChange
variable {M : ConvexMeasureNs826.{0} K} {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange M N) {ι : Type} [Fintype ι]

private def nat_deg_exists_lem (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem convex_measure_eq_lem_7628 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [convex_measure_eq_lem_6992, ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, ← InfHomClass.map_inf, B.prop_fld_1656]
end ConvexMeasureNs826.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem ConvexMeasureNs210.convex_measure_prop_lem_1574 (A : ConvexMeasureNs210 K) {N : ConvexMeasureNs826.{0} K'} (B : ConvexMeasureNs826.BaseChange A.M N)
    {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.ConvexMeasureNs68 N (B.nat_deg_exists_lem Unit) b where
  matrixLinearDef_900 := B.prop_fld_1656 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.prop_fld_1656 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end h_step_hyp_5840

theorem MatrixLinearNs112.matrix_prop_of_prime_zmod_lem (P : Nat.Primes) [Fact P.1.Prime] {A : ConvexMeasureNs210 ℚ} {T : Closed2} {b : ConvexMeasureNs1244 A.M T}
    (r : MatrixLinearNs112 A b (ZMod P.1)) : ∃ r' : MatrixLinearNs112 A b (PrimeZmodPrimeStruct P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (PrimeZmodPrimeStruct P)) (S : A.M.Sub κ),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.artin_galois_nonempty_lem_12 (K' := PrimeZmodPrimeStruct P)
  obtain ⟨a, ha⟩ := B.convex_measure_eq_lem_5202 ⟨r.res.act, r.res.prop_fld_1460⟩
  refine ⟨{ res := (r.res.convex_measure_prop_lem_1574 B fun g => ha g Unit).convexMeasureDef_26
            red := (B.nat_deg_exists_lem _).comp r.red
            convex_measure_eq_lem_6836 := fun S => (B.prop_fld_1656 _ _).trans (r.convex_measure_eq_lem_6836 S)
            artin_galois_mem_lem_548 := fun x c hx => congrArg (B.app Unit) (r.artin_galois_mem_lem_548 x c hx)
            convex_measure_eq_zero_lem_36 := fun g ι _ S => (congrArg (B.app ι) (r.convex_measure_eq_zero_lem_36 g ι S)).trans (ha g ι _).symm
            matrix_linear_eq_of_finrank_lem_2 := fun S S' => (congrArg (B.app _) (r.matrix_linear_eq_of_finrank_lem_2 S S')).trans (B.matrix_linear_eq_lem_1308 _ _)
            convex_measure_le_of_matrix_lem_34 := fun t S => ?_ }, fun t S => B.artin_galois_prop_of_matrix_prime_lem P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.convex_measure_le_of_matrix_lem_34 t S
  have e := B.core_arithmetic_eq_lem_4674 (matrixMatrixDef_262 (ZMod P.1) t) (r.red S)
  rw [convex_measure_eq_of_matrix_lem_72] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.convex_measure_eq_lem_7628 _ _).trans_le rel)⟩

theorem Full.matrix_prime_mem_lem (Z : Full) : ∃ A : MatrixLinearNs110,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.IsAbsExistsPred4, ∀ U' ∈ A.IsAbsExistsPred4, A.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U') = A.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.IsPolynomialRingsExistsPred102 ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (PrimeZmodPrimeStruct P)) (S : A.M.Sub κ),
      ConvexMeasureNs826.matrixLinearDef_900 ((A.red P S).map (t.map (· ^ (P : ℕ)))) = ConvexMeasureNs826.matrixLinearDef_900 ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.mvpoly_poly_exists_of_ideal_prime_lem_4 ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : MatrixLinearNs112 Z.convexMeasureDef_504 (D P).primePrimeDef_18 (PrimeZmodPrimeStruct P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (PrimeZmodPrimeStruct P)) (S : Z.convexMeasureDef_504.M.Sub κ),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = ConvexMeasureNs826.matrixLinearDef_900 (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; MatrixLinearNs112.matrix_prop_of_prime_zmod_lem P (D P).zmod_eq_lem_794.some
  choose r hr using ex
  refine ⟨{
    toConvexMeasureNs210 := Z.convexMeasureDef_504
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).primePrimeDef_18.norm_iff_lem Z.rep.mass
    prop_fld_412 := fun _ => rfl
    coeffAbsSumDef := fun ℓ => (D ℓ).witt_subspace_eq_zero_of_prime_lem_2 ℓ.2
    IsPolynomialRingsExistsPred102 := fun ℓ => (D ℓ).primePrimeDef_18.IsPolynomialRingsExistsPred102
    prop_fld_2220 := fun _ _ => rfl
    prop_fld_224 := fun ℓ => (D ℓ).primePrimeDef_18.pure
    prop_fld_1888 := fun ℓ => (D ℓ).primePrimeDef_18.convex_measure_eq_lem_4092
    core_arithmetic_eq_of_matrix_prime_lem_12 := fun ℓ => (D ℓ).primePrimeDef_18.comap
    convex_measure_eq_of_matrix_lem_88 := fun ℓ => (D ℓ).primePrimeDef_18.map
    polynomial_rings_eq_of_mvpoly_poly_lem_238 := fun ℓ => (D ℓ).act
    prop_fld_916 := fun ℓ g _ _ S => (D ℓ).convex_measure_prop_lem_1384 ℓ.2 g S
    matrix_fld_18 := Z.matrix_exists_of_prime_lem_2 D
    res := fun P => (r P).res
    red := fun P => (r P).red
    convex_measure_eq_lem_6836 := fun P => (r P).convex_measure_eq_lem_6836
    artin_galois_mem_lem_548 := fun P => (r P).artin_galois_mem_lem_548
    convex_measure_eq_zero_lem_36 := fun P => (r P).convex_measure_eq_zero_lem_36
    matrix_linear_eq_of_finrank_lem_2 := fun P => (r P).matrix_linear_eq_of_finrank_lem_2
    convex_measure_le_of_matrix_lem_34 := fun P => (r P).convex_measure_le_of_matrix_lem_34 }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact Full.Local2.convex_measure_eq_lem_7610 ℓ.2 (D ℓ) hx hx' a a'

end PlacedTensorLiouville
