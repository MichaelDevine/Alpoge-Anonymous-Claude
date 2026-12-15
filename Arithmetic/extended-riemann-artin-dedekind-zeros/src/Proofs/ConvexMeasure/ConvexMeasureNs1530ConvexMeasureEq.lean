module
public import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem convex_measure_eq_of_zmod_lem_340 {m N : ℕ} [NeZero N] {E : towerBound → Unit × Fin (m + 1) → ZMod N} (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs1134 fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_eq_lem_4042 hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem convex_measure_prop_of_prime_zmod_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (r m k n : ℕ) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : IsConvexMeasureLePred118 δ x fun E => core_arithmetic_prop_lem_1546 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o α) ⊞₂
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    IsConvexMeasureLePred118 δ x (primeZmodDef_16 (w := w) r m k n g i₀ kl val_fld_1420 P) := by
  intro E E' hE
  have h_exp_le_hyp_114 : MatrixLinearNs1134 E' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hE
  rw [convex_measure_prop_of_prime_zmod_lem_24 r m k n g i₀ kl val_fld_1420 P hP hmn E' (convex_measure_eq_of_zmod_lem_340 h_exp_le_hyp_114)]
  exact h E E' hE

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
