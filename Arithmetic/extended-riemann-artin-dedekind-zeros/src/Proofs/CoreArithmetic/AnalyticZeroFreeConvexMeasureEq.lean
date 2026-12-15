module

public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeEqPred92
public import Proofs.ConvexMeasure.CoreArithmeticNs2030ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2030CoreArithmeticNs924

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

theorem convex_measure_eq_lem_1334 {A : MatrixLinearNs110} (h : IsPrimeMemPred4 A) (ℓ : Nat.Primes) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34)
    (hx' : x'.CombinatoricsGraphNs34) : dist ((A.pl ℓ).nu_2 (A.F x)) ((A.pl ℓ).nu_2 (A.F x')) = dist (A.F x).matrix_linear_eq_lem_3254 (A.F x').matrix_linear_eq_lem_3254 := by
  have hex : ∀ {a b : A.M.F}, CoreArithmeticNs2030.CoreArithmeticNs924 A a → CoreArithmeticNs2030.CoreArithmeticNs924 A b → ∀ c c',
      (A.pl ℓ).IsPolynomialRingsExistsPred102 (a.step c ⊔ b.step c') = (A.pl ℓ).IsPolynomialRingsExistsPred102 (a.step c) ⊔ (A.pl ℓ).IsPolynomialRingsExistsPred102 (b.step c') := by
    intro a b ha hb c c'
    have e := h ℓ _ (ha c) _ (hb c')
    simpa only [A.prop_fld_2220] using e
  have ha : CoreArithmeticNs2030.CoreArithmeticNs924 A (A.F x).matrix_linear_eq_lem_3254 := fun c => CoreArithmeticNs2030.core_arithmetic_eq_lem_10240 hx _
  have hb : CoreArithmeticNs2030.CoreArithmeticNs924 A (A.F x').matrix_linear_eq_lem_3254 := fun c => CoreArithmeticNs2030.core_arithmetic_eq_lem_10240 hx' _
  show dist ((A.pl ℓ).val_fld_6074 (A.F x).matrix_linear_eq_lem_3254) ((A.pl ℓ).val_fld_6074 (A.F x').matrix_linear_eq_lem_3254) = _
  have IsSumZmodLePred8 : ∀ y z : A.M.F, dist ((A.pl ℓ).val_fld_6074 y) ((A.pl ℓ).val_fld_6074 z) ≤ dist y z := fun y z => by
    simpa using (A.pl ℓ).closed_abs_le_lem_6.dist_le_mul y z
  refine le_antisymm (IsSumZmodLePred8 _ _) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨a', fa, pa, artin_galois_eq_lem_276⟩ := CoreArithmeticNs2030.convex_measure_exists_lem_16 (A.pl ℓ).convex_measure_eq_lem_1214 ha (ε := ε / 4) (by positivity)
  obtain ⟨b', fb, pb, cont_sum_eq_lem_2⟩ := CoreArithmeticNs2030.convex_measure_exists_lem_16 (A.pl ℓ).convex_measure_eq_lem_1214 hb (ε := ε / 4) (by positivity)
  have e := CoreArithmeticNs2030.convex_measure_eq_lem_7638 (A.pl ℓ) fa fb (hex pa pb)
  have l1 := IsSumZmodLePred8 (A.F x).matrix_linear_eq_lem_3254 a'
  have sqrtNormIntegralDef := IsSumZmodLePred8 (A.F x').matrix_linear_eq_lem_3254 b'
  have t1 := dist_triangle4 (A.F x).matrix_linear_eq_lem_3254 a' b' (A.F x').matrix_linear_eq_lem_3254
  have t2 := dist_triangle4 ((A.pl ℓ).val_fld_6074 a') ((A.pl ℓ).val_fld_6074 (A.F x).matrix_linear_eq_lem_3254) ((A.pl ℓ).val_fld_6074 (A.F x').matrix_linear_eq_lem_3254)
    ((A.pl ℓ).val_fld_6074 b')
  have c1 := dist_comm ((A.pl ℓ).val_fld_6074 a') ((A.pl ℓ).val_fld_6074 (A.F x).matrix_linear_eq_lem_3254)
  have c2 := dist_comm b' (A.F x').matrix_linear_eq_lem_3254
  linarith

end AnalyticZeroFree
