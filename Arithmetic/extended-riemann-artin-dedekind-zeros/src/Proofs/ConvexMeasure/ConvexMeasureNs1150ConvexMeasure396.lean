module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs2002ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs568MatrixPrimeAbs
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasureEq
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1150

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

def convexMeasureDef_396 (m : ℕ) (R : Type) : (Fin (m + 1) → R) ≃ (Unit × Fin (m + 1) → R) where
  toFun v x := v x.2
  invFun u i := u ((), i)
  left_inv _ := rfl
  right_inv _ := funext fun _ => rfl

theorem convex_measure_prop_of_prime_zmod_lem_50 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {P : Nat.Primes} [Fact (P : ℕ).Prime] {n m : ℕ} {δ : ℝ}
    {X Y : (towerBound → Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : IsConvexMeasureLePred118 δ (fun E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => X fun o i => E o ((), i))
      (fun E => Y fun o i => E o ((), i))) : IsConvexMeasureLePred118 δ X Y := by
  intro E E' hU
  have hU' := PolynomialRingsNs52.convex_measure_eq_lem_5558
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((convexMeasureDef_396 m (ZMod ((P : ℕ) ^ n))).prodCongr (convexMeasureDef_396 m (ZMod ((P : ℕ) ^ n))))) _ hU
  have key := h (fun o => convexMeasureDef_396 m (ZMod ((P : ℕ) ^ n)) (E o)) (fun o => convexMeasureDef_396 m (ZMod ((P : ℕ) ^ n)) (E' o)) hU'
  exact key

end ArtinDedekindLSeries.Full.ConvexMeasureNs1150

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs2016
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

theorem convex_measure_prop_of_prime_lem_28 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {n : ℕ} {ϖ : ℝ≥0} {g : CoreArithmeticNs2422} {f : ℕ → ℕ} {r m k i₀ kl val_fld_1420 : ℕ}
    (artin_galois_eq_lem_782 : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (h_poly_hyp_56 : r < (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated.CoreArithmeticNs2290 P n ϖ (absSumZmodDef g f)) (h_step_hyp_34514 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + val_fld_1420)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : IsConvexMeasureLePred118 δ (primeZmodDef_58 n ϖ m k g f P) (primeZmodDef_16 (w := w) r m k n g i₀ kl val_fld_1420 P)) :
    IsConvexMeasureLePred118 (√(4 * δ * √(primeSumPrimeDef P n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)))))
      (primeZmodDef_14 (w := w) n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f))) P)
      (fun E => primeZmodDef_58 n ϖ m k g f P (zmodPrimeZmodDef_6 k m E)) := by
  have h' : IsConvexMeasureLePred118 δ (fun E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) =>
      IsSaturated.core_arithmetic_eq_lem_134 (w.sys P h7) n ϖ m k (absSumZmodDef g f) fun o i => E o ((), i))
      (fun E => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (matrixLinearDef_962 r m k n g i₀ kl val_fld_1420) fun o i => E o ((), i)) := by
    intro E E' hU
    have key := h E E' hU
    simp only [primeZmodDef_58, primeZmodDef_16, dif_pos h7] at key
    exact key
  have hD := ConvexMeasureNs2002.convex_measure_prop_of_prime_lem_26 (w := w) artin_galois_eq_lem_782 hrn h7 hn hϖ hB h_step_hyp_34514 hδ (ConvexMeasureNs1150.convex_measure_prop_of_prime_zmod_lem_50 h')
  have hC := ConvexMeasureNs568.convex_measure_prop_of_prime_zmod_lem_54 (w := w) artin_galois_eq_lem_782 h7 h_poly_hyp_56 (IsSaturated.convex_measure_eq_lem_3920 hB) hD
  simp only [primeZmodDef_58, dif_pos h7]
  exact hC

end ArtinDedekindLSeries.Full.ConvexMeasureNs2016
