import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.ArtinGalois.AllDegreesFormMatrixEq708

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville

theorem matrix_prop_of_prime_lem_4 (A : MatrixLinearNs110) (P : Nat.Primes) :
    ∃ r : MatrixLinearNs112 A.toConvexMeasureNs210 (A.primePrimeDef_18 P) (PrimeZmodPrimeStruct P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (PrimeZmodPrimeStruct P)) (S : A.M.Sub ι),
      ConvexMeasureNs826.matrixLinearDef_900 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = ConvexMeasureNs826.matrixLinearDef_900 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := matrix_prop_lem_4 (K' := PrimeZmodPrimeStruct P) (matrixLinearDef_1594 (ZMod P) (primeDef_140 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def primeDef_184 (A : MatrixLinearNs110) (P : Nat.Primes) : MatrixLinearNs112 A.toConvexMeasureNs210 (A.primePrimeDef_18 P) (PrimeZmodPrimeStruct P) :=
  (matrix_prop_of_prime_lem_4 A P).choose

noncomputable def _root_.PlacedTensorLiouville.MatrixLinearNs110.coreArithmeticDef_2676 (A : MatrixLinearNs110) : MatrixLinearNs110 :=
  { A with
    res := fun P => (primeDef_184 A P).res
    red := fun P => (primeDef_184 A P).red
    convex_measure_eq_lem_6836 := fun P => (primeDef_184 A P).convex_measure_eq_lem_6836
    artin_galois_mem_lem_548 := fun P => (primeDef_184 A P).artin_galois_mem_lem_548
    convex_measure_eq_zero_lem_36 := fun P => (primeDef_184 A P).convex_measure_eq_zero_lem_36
    matrix_linear_eq_of_finrank_lem_2 := fun P => (primeDef_184 A P).matrix_linear_eq_of_finrank_lem_2
    convex_measure_le_of_matrix_lem_34 := fun P => (primeDef_184 A P).convex_measure_le_of_matrix_lem_34 }

theorem core_arithmetic_eq_lem_10430 (A : MatrixLinearNs110) : IsMatrixPrimeEqPred4 A.coreArithmeticDef_2676 :=
  fun P _ _ _ _ t S => (matrix_prop_of_prime_lem_4 A P).choose_spec t S

def _root_.PlacedTensorLiouville.ConvexMeasureNs62.coreArithmeticDef_2676 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) : ConvexMeasureNs62 A.coreArithmeticDef_2676 :=
  { d with }

theorem core_arithmetic_eq_lem_12924 : IsMatrixExistsPred256 := fun ⟨A⟩ => ⟨A.coreArithmeticDef_2676, core_arithmetic_eq_lem_10430 A⟩

end Arithmetic2.AllDegreesForm
