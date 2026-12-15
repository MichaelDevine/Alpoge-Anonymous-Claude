module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

def poly_tot_deg_mem_of_mvpoly_lem (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  core_arithmetic_prop_lem_1546 s fun j => if j ∈ A then u j else 0

theorem convex_measure_eq_lem_2542 (l : List σ) (v : σ → X) (z : X) (core_arithmetic_eq_lem_15176 : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [core_arithmetic_eq_lem_15176 a List.mem_cons_self, ih fun j hj => core_arithmetic_eq_lem_15176 j (List.mem_cons_of_mem a hj), convex_measure_eq_lem_2438]

theorem convex_measure_eq_lem_7142 (s : Finset σ) (u : σ → X) (n : ℕ) :
    poly_tot_deg_mem_of_mvpoly_lem s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold poly_tot_deg_mem_of_mvpoly_lem core_arithmetic_prop_lem_1546
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, convex_measure_eq_lem_2542]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem convex_measure_prop_lem_1704 (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (core_arithmetic_exists_lem_630 : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] (u : σ → Y),
        poly_tot_deg_mem_of_mvpoly_lem s u (insert k A) = u k ⊞₂ poly_tot_deg_mem_of_mvpoly_lem s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have h_step_hyp_410 : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at h_step_hyp_410
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 h_step_hyp_410).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have matrix_linear_exists_of_surj_lem : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have h_mem_hyp_2722 : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [h_mem_hyp_2722]
      refine core_arithmetic_exists_lem_630 _ _ hsub matrix_linear_exists_of_surj_lem hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← h_mem_hyp_2722, convex_measure_eq_lem_7142, convex_measure_eq_lem_7142, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem witt_subspace_eq_lem_2930 (s : Finset σ) (u : σ → X) : poly_tot_deg_mem_of_mvpoly_lem s u ∅ = 0 := by
  unfold poly_tot_deg_mem_of_mvpoly_lem core_arithmetic_prop_lem_1546
  exact convex_measure_eq_lem_2542 _ _ _ fun j _ => by simp

theorem sum_le_lem_166 (s : Finset σ) (u : σ → X) : poly_tot_deg_mem_of_mvpoly_lem s u s = core_arithmetic_prop_lem_1546 s u := by
  unfold poly_tot_deg_mem_of_mvpoly_lem
  exact convex_measure_eq_lem_5068 fun i hi => by simp [hi]

theorem sum_le_lem_294 (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, tensorLiouvilleDef_126 z (u j) ≤ tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) := by
  rw [← sum_le_lem_166 s u]
  refine convex_measure_prop_lem_1704 s (fun A => ∑ j ∈ A, tensorLiouvilleDef_126 z (u j) ≤ tensorLiouvilleDef_126 z (poly_tot_deg_mem_of_mvpoly_lem s u A)) ?_ ?_
  · simp [witt_subspace_eq_lem_2930]
  · intro A k _ _ h_step_hyp_62032 coreArithmeticDef_2274 hQ
    show ∑ j ∈ insert k A, tensorLiouvilleDef_126 z (u j) ≤ tensorLiouvilleDef_126 z (poly_tot_deg_mem_of_mvpoly_lem s u (insert k A))
    rw [Finset.sum_insert h_step_hyp_62032, coreArithmeticDef_2274 X u]
    linarith [convex_measure_le_lem_3684 z (u k) (poly_tot_deg_mem_of_mvpoly_lem s u A)]

theorem sum_le_lem_1180 (s : Finset σ) (u v : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← sum_le_lem_166 s u, ← sum_le_lem_166 s v]
  refine convex_measure_prop_lem_1704 s (fun A => dist (poly_tot_deg_mem_of_mvpoly_lem s u A) (poly_tot_deg_mem_of_mvpoly_lem s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [witt_subspace_eq_lem_2930]
  · intro A k _ _ h_step_hyp_62032 coreArithmeticDef_2274 hQ
    show dist (poly_tot_deg_mem_of_mvpoly_lem s u (insert k A)) (poly_tot_deg_mem_of_mvpoly_lem s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert h_step_hyp_62032, coreArithmeticDef_2274 X u, coreArithmeticDef_2274 X v]
    linarith [convex_measure_eq_lem_7224 (u k) (poly_tot_deg_mem_of_mvpoly_lem s u A) (v k) (poly_tot_deg_mem_of_mvpoly_lem s v A)]

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs6

end
