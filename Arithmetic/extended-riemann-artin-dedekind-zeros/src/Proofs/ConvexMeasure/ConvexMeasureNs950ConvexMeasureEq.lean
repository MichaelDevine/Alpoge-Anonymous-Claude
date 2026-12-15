module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs2170SumEqDisjoint
public import Proofs.ConvexMeasure.ConvexMeasureNs2170ConvexMeasure384
public import Proofs.ConvexMeasure.ConvexMeasureNs2170ExpProdEq
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
public import Proofs.CoreArithmetic.ConvexMeasureNs182DisjointExists10Part2
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEq394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_6782 (g : convexMeasureDef_312) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [PlacedTensorLiouville.ConvexMeasureNs210.convex_measure_eq_lem_14, PlacedTensorLiouville.ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact (w.A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq a b

theorem combinatorics_graph_prop_lem_390 {Δ : Type} {g : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : CombinatoricsGraphNs702 g I I') {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) : DependsOn (convex_measure_eq_lem_1760 g Z) (I' : Set CombinatoricsGraphNs16) := by
  obtain ⟨τ, hτ, -, h_step_hyp_6472, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply IsConvexMeasureExistsPred82
  intro n hn
  rw [CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152, CombinatoricsGraphNs104.combinatorics_graph_eq_lem_5152]
  apply hω
  rw [← h_step_hyp_6472, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

theorem convex_measure_eq_of_abs_lem {σ : Type} (u : σ → w.A.M.F) {R : ℝ} (h : ∀ i, ConvexMeasureExactNs (u i) R) :
    ∀ l : List σ, ConvexMeasureExactNs ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R)
  | [] => by simpa using (IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350).range
  | a :: l => by
    have := ConvexMeasureExactNs.box (h a) (convex_measure_eq_of_abs_lem u h l)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    convert this using 1
    push_cast
    ring

theorem artin_galois_prop_lem_2560 {σ : Type} (u : σ → w.A.M.F) (h : ∀ i, (u i).integrable_integral_eq_of_tendsto_lem = 0) :
    ∀ l : List σ, ((l.map u).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0
  | [] => by
    simp only [List.map_nil, List.foldr_nil]
    exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | a :: l => by
    simp only [List.map_cons, List.foldr_cons]
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h a, artin_galois_prop_lem_2560 u h l, add_zero]

theorem convex_measure_prop_of_disjoint_lem_8 {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} {N : ℕ} {X : towerBound → (Fin N → Γ)}
    (hX : MatrixLinearNs1134 X) {J : Fin N → Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Pairwise fun i j => Disjoint (J i) (J j))
    (h_le_hyp_6646 : ∀ i, DependsOn (fun ω => X ω i) (J i : Set CombinatoricsGraphNs16)) {u : Fin N → w.A.M.F}
    (hu : ∀ i, IsRat w.d (u i) R D)
    (hw : ∀ i a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F (J i)) Unit ((u i).step a))
    (hd : ∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) :
    ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ u) (N * R) ∧ (core_arithmetic_prop_lem_1546 Finset.univ u).integrable_integral_eq_of_tendsto_lem = 0 ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ u) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(core_arithmetic_prop_lem_1546 Finset.univ u).schemes_curves_eq_lem_2 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2 := by
  have hU := (convex_measure_iff_lem_316 (E := fun i ω => X ω i)).1 hX
  refine ⟨?_, artin_galois_prop_lem_2560 u (fun i => (hu i).mean) _, ?_,
    ConvexMeasureNs2170.exp_prod_eq_of_disjoint_lem matrix_eq_zero_lem_168 (fun i => (hu i).fin) (fun i => (hu i).range) hw⟩
  · have := convex_measure_eq_of_abs_lem u (fun i => (hu i).range) (Finset.univ : Finset (Fin N)).toList
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hx : ∀ i, ConvexMeasureConeNs26 (J i) (u i) ∧ (u i).integrable_integral_eq_of_tendsto_lem = 0 :=
      fun i => ⟨convex_measure_prop_lem_890 fun a => ConvexMeasureNs826.convex_measure_mem_lem_376 (hw i a), (hu i).mean⟩
    have hx' : ∀ i, ConvexMeasureConeNs26 (J i) (y.Y fun ω => X ω i) ∧ (y.Y fun ω => X ω i).integrable_integral_eq_of_tendsto_lem = 0 := fun i =>
      ⟨ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (fun g hg => y.fix _ (hU.1 i) g hg) (h_le_hyp_6646 i), y.mean _ (hU.1 i)⟩
    have hb := ConvexMeasureNs2170.sum_eq_of_disjoint_lem_2 matrix_eq_zero_lem_168 hx hx'
    change dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => y.Y fun ω => X ω α) ≤ _
    have hsum : ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ N * o ^ 2 := by
      calc ∑ i, dist (u i) (y.Y fun ω => X ω i) ^ 2 ≤ ∑ _i : Fin N, o ^ 2 :=
            Finset.sum_le_sum fun i _ => by gcongr; exact hd i
        _ = N * o ^ 2 := by simp
    have hle : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => y.Y fun ω => X ω α) ≤
        Real.sqrt N * |o| := by
      calc _ ≤ |dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun α => y.Y fun ω => X ω α)| := le_abs_self _
        _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
        _ = Real.sqrt N * |o| := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq_eq_abs]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using hle
    · rwa [abs_of_nonneg (dist_nonneg.trans (hd ⟨0, hN⟩))] at hle

theorem card_eq_lem_300 {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o) (N : ℕ)
    (X₀ : towerBound → (Fin N → Γ)) (h_step_hyp_40824 : MatrixLinearNs1134 X₀) :
    ∃ X : towerBound → (Fin N → Γ), MatrixLinearNs1134 X ∧ ∃ u : Fin N → w.A.M.F,
      (∀ i, IsRat w.d (u i) R D) ∧ (∀ i, dist (u i) (y.Y fun ω => X ω i) ≤ o) ∧
      (∀ i, norm_integral_eq_of_measurable_lem (u i) ≤ coreArithmeticDef_414 y + o) ∧ ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ u) (N * R) ∧
      (core_arithmetic_prop_lem_1546 Finset.univ u).integrable_integral_eq_of_tendsto_lem = 0 ∧
      dist (core_arithmetic_prop_lem_1546 Finset.univ u) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y).Y X) ≤ Real.sqrt N * o ∧
      ∀ s : ℝ, ∫ t, Real.exp (s * t) ∂(core_arithmetic_prop_lem_1546 Finset.univ u).schemes_curves_eq_lem_2 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain ⟨hR, hm, hd, h_exp_integral_hyp⟩ := convex_measure_prop_of_disjoint_lem_8 (y := y) (R := R) (D := D) (o := o) h_step_hyp_40824
      (J := fun i => i.elim0) (by intro i; exact i.elim0) (fun i => i.elim0) (u := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨X₀, h_step_hyp_40824, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hR, hm, hd, h_exp_integral_hyp⟩
  · have hU := (convex_measure_iff_lem_316 (E := fun i ω => X₀ ω i)).1 h_step_hyp_40824
    have hX₁ : MatrixLinearNs1134 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
    obtain ⟨u₀, h_ne_zero_hyp_810, hd₀⟩ := h _ hX₁
    obtain ⟨I, hI⟩ := h_ne_zero_hyp_810.fin.convex_measure_exists_lem_58
    obtain ⟨I₂, hI₂⟩ := hX₁.1
    obtain ⟨σ, J, hσ, -, matrix_eq_zero_lem_168⟩ := ConvexMeasureNs182.disjoint_exists_lem_10 (I ∪ I₂) ∅
    have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
    have IsConvexMeasureExistsPred82 : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' h' =>
      hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
    have h_le_hyp_6646 : ∀ i : Fin N, DependsOn (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set CombinatoricsGraphNs16) :=
      fun i => combinatorics_graph_prop_lem_390 (hσ i) IsConvexMeasureExistsPred82
    have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => matrix_eq_zero_lem_168 (Fin.val_injective.ne hij)
    have hX : MatrixLinearNs1134 fun ω (i : Fin N) => convex_measure_eq_lem_1760 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
      (convex_measure_iff_lem_316 (E := fun (i : Fin N) => convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
        ⟨fun i => hX₁.convex_measure_eq_lem_1760 (σ i), CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 h_le_hyp_6646 hJ'⟩
    have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (convex_measure_eq_lem_1760 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
      rw [← y.eqv (σ i) _ hX₁, convex_measure_eq_lem_6782]
      exact hd₀
    obtain ⟨hR, hm, hd, h_exp_integral_hyp⟩ := convex_measure_prop_of_disjoint_lem_8 hX hJ' h_le_hyp_6646 (u := fun i => σ i • u₀)
      (fun i => IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_ne_zero_hyp_810 (σ i)) (fun i => ConvexMeasureNs2170.convex_measure_prop_lem_384 (hσ i) hw₀) hdist
    refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_ne_zero_hyp_810 (σ i), hdist, fun i => ?_, hR, hm, hd, h_exp_integral_hyp⟩
    have h0 : norm_integral_eq_of_measurable_lem (σ i • u₀) = norm_integral_eq_of_measurable_lem u₀ := by
      have e := convex_measure_eq_lem_6782 (w := w) (σ i) u₀ 0
      rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_972] at e
      simpa only [norm_integral_eq_of_measurable_lem] using e
    rw [h0, PolynomialRingsNs52.matrix_linear_exists_lem_1344 y _ hX₁]
    simp only [norm_integral_eq_of_measurable_lem]
    linarith [dist_triangle u₀ (y.Y fun ω => X₀ ω ⟨0, hN⟩) 0]

end ArtinDedekindLSeries.ConvexMeasureNs950
