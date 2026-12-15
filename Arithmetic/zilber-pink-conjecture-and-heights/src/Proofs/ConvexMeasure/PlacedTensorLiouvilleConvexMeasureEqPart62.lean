module
public import Proofs.ConvexMeasure.PlacedTensorLiouvillePolynomialRingsExistsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart67
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixExistsPrimePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticExistsPart4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

theorem ConvexMeasureNs1244.convex_measure_eq_of_cont_lem_38 {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T) (hm : M.mass_2 = 1) :
    ∃ val_fld_6074 : M.F → T.X, Continuous val_fld_6074 ∧ ∀ y : M.F, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.tensorPower (-β) (b.IsPolynomialRingsExistsPred102 (y.step β))) (val_fld_6074 y).pt.1 := by
  exact T.convex_measure_eq_of_cont_lem_38 (𝔏 := M.Sub Unit) hm b.IsPolynomialRingsExistsPred102 (fun S => (b.pure S).1) fun S => (b.pure S).2

def ConvexMeasureNs1244.norm_iff_lem {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} (b : ConvexMeasureNs1244 M T) (hm : M.mass_2 = 1) : Place (M.Sub Unit) where
  T := T
  convex_measure_eq_lem_1214 := hm
  IsPolynomialRingsExistsPred102 := b.IsPolynomialRingsExistsPred102
  pure S := (b.pure S).1
  prop_fld_762 S := (b.pure S).2
  B := Set.univ
  convex_measure_eq_of_closed_lem := haveI : Nonempty T.X := ⟨(b.convex_measure_eq_of_cont_lem_38 hm).choose 0⟩; ConvexMeasureNs650.convex_measure_eq_lem
  val_fld_6074 := (b.convex_measure_eq_of_cont_lem_38 hm).choose
  core_arithmetic_le_lem_4640 _ := trivial
  cont_fld := (b.convex_measure_eq_of_cont_lem_38 hm).choose_spec.1
  prop_fld_572 := (b.convex_measure_eq_of_cont_lem_38 hm).choose_spec.2

theorem Full.prime_eq_lem_162 (Z : Full) : Nonempty MatrixLinearNs110 := by
  let D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ := fun ℓ => (Z.mvpoly_poly_exists_of_ideal_prime_lem_4 ℓ.2).some
  let R : ∀ P : Nat.Primes, MatrixLinearNs112 Z.convexMeasureDef_504 (D P).primePrimeDef_18 (PrimeZmodPrimeStruct P) :=
    fun P => (Full.Local2.core_arithmetic_exists_of_prime_lem_12 P (D P)).some
  have hm : Z.M.mass_2 = 1 := Z.convexMeasureDef_504.mass
  exact ⟨{ Z.convexMeasureDef_504 with
    prod := Z.prod
    dense := fun ι _ S ε hε => by
      have h : S ∈ Z.M.ConvexMeasureGenNs (convex_measure_le_lem_1932 ConvexMeasureNs406.CombinatoricsGraphNs34 Z.F) ι := (Z.gen ι).symm ▸ Set.mem_univ S
      exact h ε hε
    pl := fun ℓ => (D ℓ).primePrimeDef_18.norm_iff_lem hm
    prop_fld_412 := fun _ => rfl
    coeffAbsSumDef := fun ℓ => Full.Local2.witt_subspace_eq_zero_of_prime_lem_2 ℓ.2 (D ℓ)
    IsPolynomialRingsExistsPred102 := fun ℓ => (D ℓ).primePrimeDef_18.IsPolynomialRingsExistsPred102
    prop_fld_2220 := fun _ _ => rfl
    prop_fld_224 := fun ℓ _ _ S => (D ℓ).primePrimeDef_18.pure S
    prop_fld_1888 := fun ℓ _ _ _ _ => (D ℓ).primePrimeDef_18.convex_measure_eq_lem_4092
    core_arithmetic_eq_of_matrix_prime_lem_12 := fun ℓ _ _ _ _ => (D ℓ).primePrimeDef_18.comap
    convex_measure_eq_of_matrix_lem_88 := fun ℓ _ _ _ _ => (D ℓ).primePrimeDef_18.map
    polynomial_rings_eq_of_mvpoly_poly_lem_238 := fun ℓ => (D ℓ).act
    prop_fld_916 := fun ℓ g ι _ S => Full.Local2.convex_measure_prop_lem_1384 ℓ.2 (D ℓ) g S
    matrix_fld_18 := Z.matrix_exists_of_prime_lem_2 D
    res := fun P => (R P).res
    red := fun P => (R P).red
    convex_measure_eq_lem_6836 := fun P => (R P).convex_measure_eq_lem_6836
    artin_galois_mem_lem_548 := fun P => (R P).artin_galois_mem_lem_548
    convex_measure_eq_zero_lem_36 := fun P => (R P).convex_measure_eq_zero_lem_36
    matrix_linear_eq_of_finrank_lem_2 := fun P => (R P).matrix_linear_eq_of_finrank_lem_2
    convex_measure_le_of_matrix_lem_34 := fun P => (R P).convex_measure_le_of_matrix_lem_34 }⟩

theorem convex_measure_eq_lem_6288 (m : ArtinGaloisNs80) : Nonempty MatrixLinearNs110 :=
  let ⟨n⟩ := m.convexMeasureDef_792.polynomial_rings_exists_of_matrix_lem
  let ⟨p⟩ := n.convex_measure_eq_lem_3538
  let ⟨z⟩ := p.convex_measure_eq_lem_7066
  z.prime_eq_lem_162

end PlacedTensorLiouville
