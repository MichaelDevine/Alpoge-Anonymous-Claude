module

public import Proofs.CombinatoricsGraph.ConvexMeasureNs2240CombinatoricsGraphEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2240
open ConvexMeasureNs406 CoreArithmeticNs3666

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : WittSubspaceNs1120 N ρ κ}

theorem convex_measure_le_lem_3046 (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (on : s.ArtinGaloisNs2186 I) (η : ℝ≥0) :
    convexMeasureDef_412 m.F (up η I s) ≤ convexMeasureDef_412 m.F s := by
  have mean := (m.rep.integral_eq_lem_234 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (convex_measure_lt_lem_286 (I := I) le_rfl)).1
  have h_eq_hyp_5032 := convex_measure_eq_lem_6142 m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2438, ← fun i => m.convex_measure_eq_lem_320 (hs.1 i) (on i)] at h_eq_hyp_5032
  rwa [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]

structure CoreArithmeticNs3494 (h_step_hyp_9558 : ℝ) (I : Finset N) {κ : Type} (x : κ → ConvexMeasureNs406 N) : Prop where
  nonneg : 0 ≤ h_step_hyp_9558
  on : ∀ i, (x i).ConvexMeasureNs1992 I
  chain : ∀ ϱ, h_step_hyp_9558 ≤ ϱ → ∀ i, ((x i).lift ϱ I).Chain2

theorem convex_measure_exists_lem_96 {κ : Type} [Finite κ] {x : κ → ConvexMeasureNs406 N} (on : ∀ i, (x i).ConvexMeasureNs1992 I) : ∃ h_step_hyp_9558, CoreArithmeticNs3494 h_step_hyp_9558 I x :=
  let ⟨h_step_hyp_9558, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).convex_measure_eq_lem_2282))
  ⟨h_step_hyp_9558, (h h_step_hyp_9558 le_rfl).1, on, fun ϱ h_lt_hyp_82 => (h ϱ h_lt_hyp_82).2⟩

theorem convex_measure_eq_lem_1888 {h_step_hyp_9558 : ℝ} (h : CoreArithmeticNs3494 h_step_hyp_9558 I s.x) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v) :
    AntitoneOn (fun ϱ => convexMeasureDef_412 m.F (up ϱ I s)) (Set.Ici h_step_hyp_9558) := fun ϱ h_lt_hyp_82 σ _ le => by
  have h_eq_hyp_5032 := convex_measure_le_lem_3046 m (s := up ϱ I s) ⟨h.chain ϱ h_lt_hyp_82, core_arithmetic_eq_lem_15176⟩ (fun i => (h.on i).lift (h.nonneg.trans h_lt_hyp_82))
    (σ - ϱ).toNNReal
  simpa only [WittSubspaceNs1120.convexMeasureDef_724, fun i => (h.on i).convex_measure_eq_lem_108, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using h_eq_hyp_5032

variable {m} {f : MatrixStruct66 N}

theorem convex_measure_exists_lem_396 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {h_step_hyp_9558 : ℝ} (h : CoreArithmeticNs3494 h_step_hyp_9558 I s.x) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v) :
    ∃ a b, ∀ ϱ, h_step_hyp_9558 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id core_arithmetic_eq_lem_15176
  refine ⟨∑ j, s.β (c j), convexMeasureDef_412 m.F (up h_step_hyp_9558 I s), fun ϱ h_lt_hyp_82 => ?_⟩
  have valid : (up ϱ I s).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 := ⟨h.chain ϱ h_lt_hyp_82, core_arithmetic_eq_lem_15176⟩
  exact ⟨hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1090 _ c valid hc,
    (hf.le _ valid).trans (convex_measure_eq_lem_1888 m h core_arithmetic_eq_lem_15176 Set.self_mem_Ici h_lt_hyp_82 h_lt_hyp_82)⟩

theorem convex_measure_eq_lem_4148 (m : ConvexMeasureNs2058 N) : ConvexMeasureNs1900 atTop (convexMeasureDef_412 m.F) (IsTendstoExistsPred12 atTop (convexMeasureDef_412 m.F)) := by
  refine combinatorics_graph_prop_of_tendsto_lem le_rfl m.convex_measure_eq_lem_1852.witt_subspace_eq_of_mvpoly_poly_lem_350 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_hyp_9558, h⟩ := convex_measure_exists_lem_96 on
  obtain ⟨a, b, polynomial_rings_prop_of_finrank_lem⟩ := convex_measure_exists_lem_396 m.convex_measure_eq_lem_1852.sum_eq_lem_44 h hs.2
  have anti : Antitone fun ϱ => convexMeasureDef_412 m.F (up (max ϱ h_step_hyp_9558) I s) := fun ϱ σ le =>
    convex_measure_eq_lem_1888 m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (polynomial_rings_prop_of_finrank_lem _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82
    rw [max_eq_left h_lt_hyp_82]

theorem convex_measure_prop_lem_274 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    ConvexMeasureNs1900 𝒰 f (IsTendstoExistsPred12 𝒰 f) := by
  refine combinatorics_graph_prop_of_tendsto_lem h𝒰 hf.witt_subspace_eq_of_mvpoly_poly_lem_350 fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_hyp_9558, h⟩ := convex_measure_exists_lem_96 on
  obtain ⟨a, b, polynomial_rings_prop_of_finrank_lem⟩ := convex_measure_exists_lem_396 hf h hs.2
  exact ⟨_, tendsto_eq_lem_214 𝒰 (h𝒰 ((eventually_ge_atTop h_step_hyp_9558).mono fun ϱ h_lt_hyp_82 =>
    abs_le_max_abs_abs (polynomial_rings_prop_of_finrank_lem ϱ h_lt_hyp_82).1 (polynomial_rings_prop_of_finrank_lem ϱ h_lt_hyp_82).2))⟩

namespace ConvexMeasureNs1900
variable {J J' : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N} (lim : ConvexMeasureNs1900 atTop J J') (h : IsModel ConvexMeasureNs406.Chain2 J Δ)
include lim h

theorem tensorLiouvilleDef_6 {ξ : ℝ} (hξ : 0 < ξ) (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) : J' (s.tensorLiouvilleDef_6 ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  have log_eventually_lem_8 := (lim.tendsto (s := s.tensorLiouvilleDef_6 ξ) ⟨fun i => convex_measure_eq_lem_7592.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).tensorLiouvilleDef_6 hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (log_eventually_lem_8.congr' ((disjoint_eventually_lem hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, WittSubspaceNs1120.tensorLiouvilleDef_6, WittSubspaceNs1120.convexMeasureDef_724, convex_measure_eq_lem_1484 hξ]

theorem convex_eq_lem (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) : ConvexOn ℝ Set.univ fun β => J' (s.convexMeasureDef_232 β) := by
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  have core_arithmetic_eq_lem_4396 := fun β => lim.tendsto (s := s.convexMeasureDef_232 β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (core_arithmetic_eq_lem_4396 _) (((core_arithmetic_eq_lem_4396 β).const_smul a).add ((core_arithmetic_eq_lem_4396 β').const_smul b))
    ((disjoint_eventually_lem hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem mvpoly_poly_eq_lem_28 {x x' : ConvexMeasureNs406 N} (hc : CombinatoricsGraphNs962 I x x') (ϑ : ℝ) :
    J' (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (integralDef_16 I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (convex_measure_eq_lem_7456 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (abs_eq_lem_1536 hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.convex_measure_eq_lem_2282, hc.2.1.convex_measure_eq_lem_2282, eventually_ge_atTop 0] with ϱ ch ch' h_lt_hyp_82
  rw [combinatorics_graph_eq_lem_2188, h.pair I _ _ ϑ ch ch' (hc.lift h_lt_hyp_82).1, (hc.lift h_lt_hyp_82).2]
end ConvexMeasureNs1900

theorem convex_measure_eq_lem_6120 (m : ConvexMeasureNs2058 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsModel CombinatoricsGraphNs34 (IsTendstoExistsPred12 atTop (convexMeasureDef_412 m.F)) fun ℓ => IsTendstoExistsPred12 𝒰 (m.Δ ℓ) :=
  have lim := convex_measure_eq_lem_4148 m
  have h_step_hyp_11538 : ConvexMeasureNs1900 𝒰 (convexMeasureDef_412 m.F) (IsTendstoExistsPred12 atTop (convexMeasureDef_412 m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { witt_subspace_eq_of_mvpoly_poly_lem_350 := lim.witt_subspace_eq_of_mvpoly_poly_lem_350 le_rfl m.convex_measure_eq_lem_1852.witt_subspace_eq_of_mvpoly_poly_lem_350
    convex_measure_prop_of_prime_lem := h_step_hyp_11538.convex_measure_prop_of_prime_lem h𝒰 m.convex_measure_prop_of_prime_lem fun _ hℓ => convex_measure_prop_lem_274 (m.convex_measure_eq_lem_1852.convex_measure_eq_of_prime_lem_4 hℓ) h𝒰
    unit := fun _ i q hq => lim.combinatorics_graph_eq_lem_4342 le_rfl fun s => m.convex_measure_eq_lem_1852.unit s i q hq
    scale := fun _ _ hξ hs => lim.tensorLiouvilleDef_6 m.convex_measure_eq_lem_1852 hξ hs
    convex := fun _ hs => lim.convex_eq_lem m.convex_measure_eq_lem_1852 hs
    pair := fun _ _ _ ϑ _ _ hc => lim.mvpoly_poly_eq_lem_28 m.convex_measure_eq_lem_1852 hc ϑ }

end PlacedTensorLiouville.ConvexMeasureNs2240
