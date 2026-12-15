module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure614
public import Proofs.ConvexMeasure.ConvexMeasureNs170ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_eq_lem_22696 {r n : ℕ} : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem prime_prop_of_zmod_lem {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → AbsAbsStruct r) (ha : ∀ φ, IsConvexMeasureEqPred56 n (a φ)) (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 E) (v : Node2) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    norm_integral_eq_of_measurable_lem ((w.core P).convexMeasureDef_4 (CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E v)) ^ 2 = ∑ φ, primeSumPrimeDef (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with h_step_hyp_32496
  have h_closed_hyp_24 : MatrixLinearNs1134 fun o φ => Z φ o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨h_step_hyp_21332, h_step_hyp_14122⟩ := convex_measure_iff_lem_316.1 h_closed_hyp_24
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : AbsAbsStruct r, IsConvexMeasureEqPred56 n b ∧ y = IsAbsZmodPropPred8 S n b (Z φ) v}
  have h0 : ∀ φ, IsAbsZmodPropPred8 S n (0 : AbsAbsStruct r) (Z φ) v = 0 := by
    intro φ
    have h := convex_measure_eq_lem_6202 S (core_arithmetic_eq_lem_22696 (r := r) (n := n)) (0 : ℝ≥0) (h_step_hyp_21332 φ) v
    have h' : ((0 : ℝ≥0) • (0 : AbsAbsStruct r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, ConvexMeasureConeNs22 (K φ) := by
    intro φ
    refine ⟨⟨0, core_arithmetic_eq_lem_22696, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => AnalyticZeroFree.ConvexMeasureNs1094.convex_measure_eq_lem_4182 (hb i) c, (convex_measure_eq_lem_6202 S hb c (h_step_hyp_21332 φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => AnalyticZeroFree.ConvexMeasureNs170.convex_measure_eq_lem_3072 (hb i) (hb' i), (convex_measure_eq_lem_5826 S hb hb' (h_step_hyp_21332 φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, ConvexMeasureConeNs14 y ∧ ConvexMeasureConeNs2 (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨abs_eq_lem_548 S hb (h_step_hyp_21332 φ) v, abs_eq_lem_228 S hb (h_step_hyp_21332 φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := ConvexMeasureNs72.convex_measure_eq_lem_6748 (Loc.coreArithmeticDef_34 h_step_hyp_14122.1)
  have h_step_hyp_52886 : ConvexMeasureConeNs2 (fun _ : towerBound => ()) (0 : (w.core P).W'.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  obtain ⟨-, hd, -, -⟩ := sum_eq_lem_2354 (W := (w.core P).W') h_step_hyp_14122 hind hK hN
    (x := fun φ => IsAbsZmodPropPred8 S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) h_step_hyp_52886 h_step_hyp_52886
  have polynomial_rings_eq_lem_496 : (core_arithmetic_prop_lem_1546 Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold core_arithmetic_prop_lem_1546
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2852]
  simp only [convex_measure_eq_lem_2852, polynomial_rings_eq_lem_496, dist_self] at hd
  have hT : CoreArithmeticNs32.primeZmodDef_48 (w := w) P n a E v = core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsAbsZmodPropPred8 S n (a φ) (Z φ) v := by
    unfold CoreArithmeticNs32.primeZmodDef_48
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← convex_measure_eq_zero_lem_266, ((w.core P).convex_measure_eq_lem_6734 _ _).1, convex_measure_eq_zero_lem_266, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change norm_integral_eq_of_measurable_lem _ ^ 2 = _
  rw [← convex_measure_eq_zero_lem_266]
  exact convex_measure_eq_lem_1360 S (ha φ) (ha φ) (h_step_hyp_21332 φ) v

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1198
