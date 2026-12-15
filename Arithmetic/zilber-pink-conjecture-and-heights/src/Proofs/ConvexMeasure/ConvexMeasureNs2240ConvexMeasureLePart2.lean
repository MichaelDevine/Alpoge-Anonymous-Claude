module
public import Proofs.TensorLiouville.ConvexMeasureNs2240CombinatoricsGraphEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2240
open ConvexMeasureNs406 CoreArithmeticNs3666

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (m : ConvexMeasureNs2058 N) {ρ κ : Type} [Fintype ρ]
  [DecidableEq ρ] [Fintype κ] {I : Finset N} {s : WittSubspaceNs1120 N ρ κ}

theorem convex_measure_le_lem_3046 (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) (on : s.ArtinGaloisNs2186 I) (η : ℝ≥0) :
    convexMeasureDef_412 m.F (up η I s) ≤ convexMeasureDef_412 m.F s := by
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  simp only [up, WittSubspaceNs1120.convexMeasureDef_724, fun i => m.convex_measure_eq_lem_320 (hs.1 i) (on i) η]
  refine (card_le_lem_308 m.mass hs.2 _ _ _).trans_eq ?_
  simp [FilteredRingGrading.integral_le_lem_12, (m.rep.integral_eq_lem_234 convex_measure_eq_lem_2768 m.convex_measure_eq_lem_1852 (convex_measure_lt_lem_286 (I := I) le_rfl)).1]

structure CoreArithmeticNs3494 (h_step_hyp_9558 : ℝ) (I : Finset N) {κ : Type} (x : κ → ConvexMeasureNs406 N) : Prop where
  nonneg : 0 ≤ h_step_hyp_9558
  on : ∀ i, (x i).ConvexMeasureNs1992 I
  chain : ∀ ϱ, h_step_hyp_9558 ≤ ϱ → ∀ i, ((x i).lift ϱ I).Chain2

theorem convex_measure_exists_lem_96 {κ : Type} [Finite κ] {x : κ → ConvexMeasureNs406 N} (on : ∀ i, (x i).ConvexMeasureNs1992 I) :
    ∃ h_step_hyp_9558, CoreArithmeticNs3494 h_step_hyp_9558 I x := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_all.2 fun i => (on i).convex_measure_eq_lem_2282)
  exact ⟨max a 0, le_max_right _ _, on, fun ϱ h_lt_hyp_82 => ha ϱ ((le_max_left _ _).trans h_lt_hyp_82)⟩

theorem convex_measure_eq_lem_1888 {h_step_hyp_9558 : ℝ} (h : CoreArithmeticNs3494 h_step_hyp_9558 I s.x) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v) :
    AntitoneOn (fun ϱ => convexMeasureDef_412 m.F (up ϱ I s)) (Set.Ici h_step_hyp_9558) := by
  intro a ha b _ hab
  have hb : up b I s = up (b - a).toNNReal I (up a I s) := by
    simp only [up, WittSubspaceNs1120.convexMeasureDef_724, (h.on _).convex_measure_eq_lem_108, Real.coe_toNNReal _ (sub_nonneg.2 hab),
      add_sub_cancel]
  simp only [hb]
  exact convex_measure_le_lem_3046 m (s := up a I s) ⟨h.chain a ha, core_arithmetic_eq_lem_15176⟩
    (fun i => (h.on i).lift (h.nonneg.trans ha)) _

variable {m} {f : MatrixStruct66 N}

theorem convex_measure_exists_lem_396 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {h_step_hyp_9558 : ℝ} (h : CoreArithmeticNs3494 h_step_hyp_9558 I s.x)
    (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v) :
    ∃ a b, ∀ ϱ, h_step_hyp_9558 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using core_arithmetic_eq_lem_15176
  refine ⟨∑ j, s.β (c j), convexMeasureDef_412 m.F (up h_step_hyp_9558 I s), fun ϱ h_lt_hyp_82 => ?_⟩
  have zmodDef_48 : (up ϱ I s).CoreArithmeticModelNs ConvexMeasureNs406.Chain2 := ⟨h.chain ϱ h_lt_hyp_82, fun j => ⟨c j, hc j⟩⟩
  exact ⟨hf.witt_subspace_eq_of_mvpoly_poly_lem_350.sum_le_lem_1090 _ c zmodDef_48 hc, (hf.le _ zmodDef_48).trans
    (convex_measure_eq_lem_1888 m h (fun j => ⟨c j, hc j⟩) le_rfl h_lt_hyp_82 h_lt_hyp_82)⟩

theorem convex_measure_eq_lem_4148 (m : ConvexMeasureNs2058 N) :
    ConvexMeasureNs1900 atTop (convexMeasureDef_412 m.F) (IsTendstoExistsPred12 atTop (convexMeasureDef_412 m.F)) := by
  refine combinatorics_graph_prop_of_tendsto_lem le_rfl m.convex_measure_eq_lem_1852.witt_subspace_eq_of_mvpoly_poly_lem_350 fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_hyp_9558, h⟩ := convex_measure_exists_lem_96 (I := I) on
  obtain ⟨a, _, hab⟩ := convex_measure_exists_lem_396 m.convex_measure_eq_lem_1852.sum_eq_lem_44 h hs.2
  let g := fun ϱ => convexMeasureDef_412 m.F (up (max ϱ h_step_hyp_9558) I s)
  refine ⟨_, (tendsto_atTop_ciInf (f := g) (fun a b hab' => convex_measure_eq_lem_1888 m h hs.2
    (le_max_right _ _) (le_max_right _ _) (max_le_max hab' le_rfl))
    ⟨a, Set.forall_mem_range.2 fun _ => (hab _ (le_max_right _ _)).1⟩).congr' ?_⟩
  filter_upwards [eventually_ge_atTop h_step_hyp_9558] with ϱ h_lt_hyp_82
  simp [g, max_eq_left h_lt_hyp_82]

theorem convex_measure_prop_lem_274 (hf : CoreArithmeticModelNs2 ConvexMeasureNs406.Chain2 (convexMeasureDef_412 m.F) f) {𝒰 : Ultrafilter ℝ}
    (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    ConvexMeasureNs1900 𝒰 f (IsTendstoExistsPred12 𝒰 f) := by
  refine combinatorics_graph_prop_of_tendsto_lem h𝒰 hf.witt_subspace_eq_of_mvpoly_poly_lem_350 fun {ρ κ _ _ _ s I} hs on => ?_
  obtain ⟨h_step_hyp_9558, h⟩ := convex_measure_exists_lem_96 (I := I) on
  obtain ⟨a, b, hab⟩ := convex_measure_exists_lem_396 hf h hs.2
  exact (isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun ϱ => f (up ϱ I s))
    (le_principal_iff.2 (((eventually_ge_atTop h_step_hyp_9558).filter_mono h𝒰).mono hab))).imp
    fun _ => And.right

namespace ConvexMeasureNs1900
variable {J J' : MatrixStruct66 N} {Δ : ℕ → MatrixStruct66 N} (lim : ConvexMeasureNs1900 atTop J J')
  (h : IsModel ConvexMeasureNs406.Chain2 J Δ)
include lim h

theorem tensorLiouvilleDef_6 {ξ : ℝ} (hξ : 0 < ξ) (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) : J' (s.tensorLiouvilleDef_6 ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  have hs' : (s.tensorLiouvilleDef_6 ξ).CoreArithmeticModelNs CombinatoricsGraphNs34 := ⟨fun i => convex_measure_eq_lem_7592.scale (hs.1 i) hξ, hs.2⟩
  have e : ∀ ϱ, up (ξ * ϱ) I (s.tensorLiouvilleDef_6 ξ) = (up ϱ I s).tensorLiouvilleDef_6 ξ := fun ϱ => by
    simp only [up, WittSubspaceNs1120.convexMeasureDef_724, WittSubspaceNs1120.tensorLiouvilleDef_6, convex_measure_eq_lem_1484 hξ]
  refine tendsto_nhds_unique ((lim.tendsto hs' fun i => (on i).tensorLiouvilleDef_6 hξ).comp
    (tendsto_id.const_mul_atTop hξ)) (((lim.tendsto hs on).const_mul ξ).congr' ?_)
  filter_upwards [disjoint_eventually_lem hs on] with ϱ core_arithmetic_eq_lem_15176
  simp only [Function.comp_apply, id, e, h.scale _ _ hξ core_arithmetic_eq_lem_15176]

theorem convex_eq_lem (hs : s.CoreArithmeticModelNs CombinatoricsGraphNs34) : ConvexOn ℝ Set.univ fun β => J' (s.convexMeasureDef_232 β) := by
  obtain ⟨I, on⟩ := convex_measure_exists_lem_58 hs
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  have t := fun β => lim.tendsto (s := s.convexMeasureDef_232 β) hs on
  refine le_of_tendsto_of_tendsto (t _) (((t β).const_mul a).add ((t β').const_mul b)) ?_
  filter_upwards [disjoint_eventually_lem hs on] with ϱ core_arithmetic_eq_lem_15176
  exact (h.convex (up ϱ I s) core_arithmetic_eq_lem_15176).2 trivial trivial ha hb hab

theorem mvpoly_poly_eq_lem_28 {x x' : ConvexMeasureNs406 N} (hc : CombinatoricsGraphNs962 I x x') (ϑ : ℝ) :
    J' (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (integralDef_16 I x x') ϑ := by
  have t := lim.tendsto (convex_measure_eq_lem_7456 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (abs_eq_lem_1536 hc.1 hc.2.1 ϑ)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
  filter_upwards [hc.1.convex_measure_eq_lem_2282, hc.2.1.convex_measure_eq_lem_2282, eventually_ge_atTop 0]
    with ϱ h1 h2 h0
  have hl := hc.lift h0
  rw [combinatorics_graph_eq_lem_2188, h.pair I _ _ ϑ h1 h2 hl.1, hl.2]
end ConvexMeasureNs1900

theorem convex_measure_eq_lem_6120 (m : ConvexMeasureNs2058 N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsModel CombinatoricsGraphNs34 (IsTendstoExistsPred12 atTop (convexMeasureDef_412 m.F)) fun ℓ => IsTendstoExistsPred12 𝒰 (m.Δ ℓ) :=
  have lim := convex_measure_eq_lem_4148 m
  { witt_subspace_eq_of_mvpoly_poly_lem_350 := lim.witt_subspace_eq_of_mvpoly_poly_lem_350 le_rfl m.convex_measure_eq_lem_1852.witt_subspace_eq_of_mvpoly_poly_lem_350
    convex_measure_prop_of_prime_lem := (⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩ : ConvexMeasureNs1900 𝒰 _ _).convex_measure_prop_of_prime_lem h𝒰 m.convex_measure_prop_of_prime_lem
      fun _ hℓ => convex_measure_prop_lem_274 (m.convex_measure_eq_lem_1852.convex_measure_eq_of_prime_lem_4 hℓ) h𝒰
    unit := fun _ i q hq => lim.combinatorics_graph_eq_lem_4342 le_rfl fun t => m.convex_measure_eq_lem_1852.unit t i q hq
    scale := fun _ _ => lim.tensorLiouvilleDef_6 m.convex_measure_eq_lem_1852
    convex := fun _ => lim.convex_eq_lem m.convex_measure_eq_lem_1852
    pair := fun _ _ _ ϑ _ _ hc => lim.mvpoly_poly_eq_lem_28 m.convex_measure_eq_lem_1852 hc ϑ }

end PlacedTensorLiouville.ConvexMeasureNs2240
