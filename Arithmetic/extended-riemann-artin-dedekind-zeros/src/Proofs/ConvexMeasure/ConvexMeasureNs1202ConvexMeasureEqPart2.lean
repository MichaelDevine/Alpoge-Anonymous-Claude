module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem convex_measure_eq_lem_1666 (A : MatrixLinearNs110) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}
    (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) {ι : Type} (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ absDef_476 A (h_eq_hyp_9606 k)) (t : List ι) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => ((t.map fun l => u l k).foldr (· ⊞₂ ·) 0)) =
      (t.map fun l => core_arithmetic_prop_lem_1546 Finset.univ (u l)).foldr (· ⊞₂ ·) 0 := by
  induction t with
  | nil => simpa using convex_measure_eq_zero_lem_840 (s := (Finset.univ : Finset κ)) (u := fun _ => (0 : A.M.F)) (fun _ _ => rfl)
  | cons a t ih =>
    have hmem : ∀ k, (t.map fun l => u l k).foldr (· ⊞₂ ·) 0 ∈ absDef_476 A (h_eq_hyp_9606 k) := by
      intro k
      clear ih
      induction t with
      | nil => exact (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).zero
      | cons b t ih' => exact (core_arithmetic_mem_lem_642 A (h_eq_hyp_9606 k)).box _ (hu b k) _ ih'
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih, ← (sum_eq_lem_1954 A hX (fun k => hu a k) hmem).2]

private theorem convex_measure_eq_lem_6950 (A : MatrixLinearNs110) {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k}
    (hX : CombinatoricsGraphNs454 h_eq_hyp_9606) {ι : Type} [Fintype ι] (u : ι → κ → A.M.F) (hu : ∀ l k, u l k ∈ absDef_476 A (h_eq_hyp_9606 k)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun k => core_arithmetic_prop_lem_1546 Finset.univ fun l => u l k) =
      core_arithmetic_prop_lem_1546 Finset.univ fun l => core_arithmetic_prop_lem_1546 Finset.univ (u l) := by
  exact convex_measure_eq_lem_1666 A hX u hu _

theorem convex_measure_eq_of_zmod_lem_30 {sc sc' : CoreArithmeticNs3364} (N L : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} {b : σ → Fin L → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (h_mem_hyp_2728 : ∀ α l, w.ConvexMeasureNs1206 sc' (q α) (b α l)) (c : ℝ≥0)
    (matrix_eq_zero_lem_168 : ∀ α (V : towerBound → ZMod (q α)), (J α).Y V = core_arithmetic_prop_lem_1546 Finset.univ fun l => c • (h_mem_hyp_2728 α l).Y V)
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (hX : MatrixLinearNs1134 (fun ω k => X k ω)) :
    w.zmodDef_132 N J X = core_arithmetic_prop_lem_1546 Finset.univ fun l => c • w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X := by
  obtain ⟨hU, hI⟩ := convex_measure_iff_lem_316.1 hX
  have hmem : ∀ (l : Fin L) (k : σ × Fin N), c • (h_mem_hyp_2728 k.1 l).Y (X k) ∈ absDef_476 w.A (X k) := fun l k =>
    (core_arithmetic_mem_lem_642 w.A (X k)).smul c _ ⟨(h_mem_hyp_2728 k.1 l).fix _ (hU k), (h_mem_hyp_2728 k.1 l).mean _ (hU k)⟩
  have e1 : w.zmodDef_132 N J X = core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => core_arithmetic_prop_lem_1546 Finset.univ fun l => c • (h_mem_hyp_2728 k.1 l).Y (X k) :=
    convex_measure_eq_lem_5068 fun k _ => matrix_eq_zero_lem_168 k.1 (X k)
  rw [e1, convex_measure_eq_lem_6950 w.A hI (fun l k => c • (h_mem_hyp_2728 k.1 l).Y (X k)) hmem]
  refine convex_measure_eq_lem_5068 fun l _ => ?_
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmodDef_132 AnalyticZeroFree.CombinatoricsGraphNs232.IsZmodEqPred2
  rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]

theorem convex_measure_prop_of_sum_zmod_lem_2 {sc sc' : CoreArithmeticNs3364} (N : ℕ) {a a' : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (J' : ∀ α, w.ConvexMeasureNs1206 sc' (q α) (a' α)) (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1))
    (hX : MatrixLinearNs1134 (fun ω k => X k ω)) :
    dist (w.zmodDef_132 N J X) (w.zmodDef_132 N J' X) ^ 2 = ∑ k : σ × Fin N, dist ((J k.1).Y (X k)) ((J' k.1).Y (X k)) ^ 2 := by
  obtain ⟨hU, hI⟩ := convex_measure_iff_lem_316.1 hX
  exact sum_eq_lem_2044 w.A hI _ _ (fun k => ⟨(J k.1).fix _ (hU k), (J k.1).mean _ (hU k)⟩)
    (fun k => ⟨(J' k.1).fix _ (hU k), (J' k.1).mean _ (hU k)⟩)

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
