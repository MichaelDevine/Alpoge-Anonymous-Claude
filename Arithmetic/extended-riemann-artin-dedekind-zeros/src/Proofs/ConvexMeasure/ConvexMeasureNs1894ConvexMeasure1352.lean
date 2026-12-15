module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs732AbsSubset10
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488
open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs732

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_prop_lem_1352 {κ : Type} {Γ : Type} {V : towerBound → Γ} (x : κ → W.M.F) (hx : ∀ k, ConvexMeasureConeNs2 V (x k))
    (l : List κ) : ConvexMeasureConeNs2 V ((l.map x).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (closed_abs_eq_lem_2 V).1.zero
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact convex_measure_mem_lem_420 (hx k) ih

theorem convex_measure_eq_of_measurable_disjoint_lem_4 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω)) {κ : Type} (s : Finset κ) (I : κ → Set ℝ)
    (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I) (t m : κ → AbsAbsStruct r)
    (ht : ∀ k, IsConvexMeasureEqPred56 n (t k)) (hm : ∀ k, IsConvexMeasureEqPred56 n (m k)) (h_mem_hyp_1378 : ∀ k, IsZmodEqZeroPred (I k) (t k))
    (h_ne_zero_hyp_884 : ∀ k, IsZmodEqZeroPred (I k) (m k)) (u : κ → Node2) :
    core_arithmetic_prop_lem_1546 s (fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)) ⊞₂ core_arithmetic_prop_lem_1546 s (fun k => IsAbsZmodPropPred8 S n (m k) Z₁ (u k)) =
      core_arithmetic_prop_lem_1546 s fun k => IsAbsZmodPropPred8 S n (t k) Z (u k) ⊞₂ IsAbsZmodPropPred8 S n (m k) Z₁ (u k) := by
  classical
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_40950, hind⟩ := convex_measure_iff_lem_102.1 h_step_hyp_56712
  have hoff : ∀ (l : List κ) (k : κ), k ∉ l → k ∈ s → (∀ j ∈ l, j ∈ s) → ∀ j ∈ l, IsZmodEqZeroPred (I k)ᶜ (t j) := by
    intro l k artin_galois_exists_lem_838 matrix_linear_exists_of_surj_lem hs j hj i a μ hμ
    have hjk : j ≠ k := fun h => artin_galois_exists_lem_838 (h ▸ hj)
    have hd : Disjoint (I j) (I k) := hdis (Finset.mem_coe.2 (hs j hj)) (Finset.mem_coe.2 matrix_linear_exists_of_surj_lem) hjk
    exact h_mem_hyp_1378 j i a μ fun h_log_height_le_hyp_6 => Set.disjoint_left.1 hd h_log_height_le_hyp_6 (by simpa using hμ)
  have hN : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      ConvexMeasureConeNs14 ((l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ _ q _; simp
    | cons k l ih =>
      intro hnd hs
      have h_step_hyp_410 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      simp only [List.map_cons, List.foldr_cons]
      exact convex_measure_prop_of_measurable_lem_20 S hW IsConvexMeasureExistsPred82 (hI k) ⟨t k, u k, ht k, h_mem_hyp_1378 k, rfl⟩
        (convex_measure_eq_zero_lem_668 S t ht u (I k)ᶜ l (hoff l k h_step_hyp_410.1 (hs k (by simp)) hs')) (ih h_step_hyp_410.2 hs')
  have h_eq_hyp_1326 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      (l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 ⊞₂
          (l.map fun k => IsAbsZmodPropPred8 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 =
        (l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k) ⊞₂ IsAbsZmodPropPred8 S n (m k) Z₁ (u k)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons k l ih =>
      intro hnd hs
      have h_step_hyp_410 := List.nodup_cons.1 hnd
      have hs' : ∀ j ∈ l, j ∈ s := fun j hj => hs j (by simp [hj])
      have h_le_hyp_9864 : ConvexMeasureConeNs14 (((k :: l).map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := hN _ hnd hs
      simp only [List.map_cons, List.foldr_cons] at h_le_hyp_9864 ⊢
      rw [← ih h_step_hyp_410.2 hs']
      exact (convex_measure_eq_lem_7626 hind (abs_eq_lem_548 S (ht k) IsConvexMeasureExistsPred82 (u k)) (hN l h_step_hyp_410.2 hs') h_le_hyp_9864 (abs_eq_lem_228 S (ht k) IsConvexMeasureExistsPred82 (u k))
        (convex_measure_prop_lem_1352 _ (fun j => abs_eq_lem_228 S (ht j) IsConvexMeasureExistsPred82 (u j)) l) (abs_eq_lem_228 S (hm k) h_step_hyp_40950 (u k))
        (convex_measure_prop_lem_1352 _ (fun j => abs_eq_lem_228 S (hm j) h_step_hyp_40950 (u j)) l)).2.2.symm
  simp only [core_arithmetic_prop_lem_1546]
  exact h_eq_hyp_1326 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894
