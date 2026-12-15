module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Add
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3062
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_eq_zero_lem_508 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, convex_measure_eq_lem_2852, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact convex_measure_eq_lem_5090 _ _
        · simp only [ha', hab, or_false, if_false]
          exact convex_measure_eq_lem_5090 _ _
      · rw [hz i List.mem_cons_self hia hib, convex_measure_eq_lem_2438]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem artin_galois_eq_lem_3066 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : core_arithmetic_prop_lem_1546 Finset.univ u = u a ⊞₂ u b := by
  unfold core_arithmetic_prop_lem_1546
  rw [artin_galois_eq_zero_lem_508 u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_6 (W : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    W.cone_2 P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.sum_le_of_matrix_abs_lem_4 P ∅ _ _ (by simp) hE]
  simp [core_arithmetic_prop_lem_1546]

theorem artin_galois_eq_zero_lem_938 {g : CoreArithmeticNs2422} (σ : L ≃ₐ[ℚ] L) (A B : WittSubspaceNs8 g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (artinGaloisDef_316 σ A B τ).convex_measure_eq_lem_2594 = 0 := by
  funext m μ
  simp [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_316, h1, hσ]

theorem artin_galois_eq_lem_7650 (g : CoreArithmeticNs2422) {Lp : ℕ} (scheme_eq_lem_284 : TowerConstants g Lp) (iA artinGaloisDef_970 : ℕ) :
    (artinGaloisDef_316 (1 : L ≃ₐ[ℚ] L) (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) 1).convex_measure_eq_lem_2594 =
      (g.convexMeasureDef_346 iA artinGaloisDef_970).convex_measure_eq_lem_2594 + (scheme_eq_lem_284.convexMeasureDef_840 iA).convex_measure_eq_lem_2594 := by
  funext m μ
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_316, CoreArithmeticNs2422.convexMeasureDef_346, TowerConstants.convexMeasureDef_840, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < artinGaloisDef_970) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem artin_galois_eq_of_prime_zmod_lem_8 (P : Nat.Primes) (n : ℕ) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (scheme_eq_lem_284 : TowerConstants g Lp)
    (iA artinGaloisDef_970 : ℕ) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K) (hA : ConvexMeasureNs1910 n (g.sumDef_520 iA artinGaloisDef_970))
    (hB : ConvexMeasureNs1910 n (scheme_eq_lem_284.IsSumLtPred4 iA)) (E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, MatrixLinearNs1134 (E i)) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594 (E i)) =
      w.combinatoricsGraphDef_32.cone_2 P n (g.sumDef_520 iA artinGaloisDef_970) (E ((), 1)) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P n (scheme_eq_lem_284.IsSumLtPred4 iA) (E ((), σ)) := by
  classical
  have h_step_hyp_53404 : iA ≤ g.K := h_step_hyp_3272.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [ConvexMeasureNs878.convex_measure_eq_lem_1656 (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 1 (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) 1).convex_measure_eq_lem_2594 (E ((), 1)) = _
      rw [artin_galois_eq_lem_7650, CoreArithmeticNs2422.convex_measure_eq_lem_6636 g htA, TowerConstants.convex_measure_eq_lem_3608 scheme_eq_lem_284 h_step_hyp_53404]
      have hsum : g.sumDef_520 iA artinGaloisDef_970 + scheme_eq_lem_284.IsSumLtPred4 iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.sumDef_520 iA artinGaloisDef_970, scheme_eq_lem_284.IsSumLtPred4 iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.combinatoricsGraphDef_32.sum_le_of_matrix_abs_lem_4 P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        ConvexMeasureNs878.convex_measure_eq_lem_4176]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 1 (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594 (E i) = 0
      rw [artin_galois_eq_zero_lem_938 _ _ _ h1 h1]
      exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_6 _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [artin_galois_eq_lem_3066 _ hab fun i h1 h2 => ?_]
    · have e1 : (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) 1).convex_measure_eq_lem_2594 = (g.convexMeasureDef_346 iA artinGaloisDef_970).convex_measure_eq_lem_2594 := by
        funext m μ
        simp [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_316, CoreArithmeticNs2422.convexMeasureDef_346, Ne.symm hσ]
      have e2 : (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) σ).convex_measure_eq_lem_2594 = (scheme_eq_lem_284.convexMeasureDef_840 iA).convex_measure_eq_lem_2594 := by
        funext m μ
        simp [WittSubspaceNs8.convex_measure_eq_lem_2594, artinGaloisDef_316, TowerConstants.convexMeasureDef_840, hσ]
      show w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) 1).convex_measure_eq_lem_2594 (E ((), 1)) ⊞₂
          w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) σ).convex_measure_eq_lem_2594 (E ((), σ)) = _
      rw [e1, e2, CoreArithmeticNs2422.convex_measure_eq_lem_6636 g htA, TowerConstants.convex_measure_eq_lem_3608 scheme_eq_lem_284 h_step_hyp_53404]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.combinatoricsGraphDef_32.cone_2 P n (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594 (E i) = 0
      rw [artin_galois_eq_zero_lem_938 _ _ _ ha hb]
      exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_6 _ P n (hE i)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3062
