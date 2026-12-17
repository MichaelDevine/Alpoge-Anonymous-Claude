module

public import Proofs.Convex.ConvexMeasureIntegralEq

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1410

def aux_sym_7087 (δ : ℝ) (K K' : Set AuxNs119) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_lem_15 {K : Set AuxNs119} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set AuxNs119, Convex ℝ K' ∧ aux_sym_7087 δ K K' ∧ aux_sym_7087 δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_step_55426⟩ := h1 q hq
  obtain ⟨r, hr, h_step_12771⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem convex_eventually_subset_lem {ι : Type} (𝒰 : Ultrafilter ι) {L : Set AuxNs119} (hL : IsCompact L) (aux_sym_9807 : ι → Set AuxNs119)
    (h : ∀ i, (aux_sym_9807 i).Nonempty ∧ IsCompact (aux_sym_9807 i) ∧ Convex ℝ (aux_sym_9807 i) ∧ aux_sym_9807 i ⊆ L) :
    ∃ K : Set AuxNs119, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), aux_sym_7087 δ K (aux_sym_9807 i) ∧ aux_sym_7087 δ (aux_sym_9807 i) K := by
  let C : ι → NonemptyCompacts AuxNs119 := fun i => ⟨⟨aux_sym_9807 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have h_step_42453 : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), aux_sym_7087 δ K (aux_sym_9807 i) ∧ aux_sym_7087 δ (aux_sym_9807 i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set AuxNs119)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex_lem_15 K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, h_step_42453⟩
  obtain ⟨i, hi⟩ := (h_step_42453 δ hδ).exists
  exact ⟨aux_sym_9807 i, (h i).2.2.1, hi⟩

def aux_sym_50 (c : AuxNs119) (τ : ℝ) (p : AuxNs119) : AuxNs119 := (1 - τ) • p + τ • c

open Pointwise in
theorem aux_eq_lem_7358 {K : Set AuxNs119} (hK : Bornology.IsBounded K) (aux_sym_8036 : K.Nonempty) (c : AuxNs119) {τ : ℝ} (hτ : τ ≤ 1) :
    aux_sym_8658 (aux_sym_50 c τ '' K) = (1 - τ) * aux_sym_8658 K := by
  have e : aux_sym_50 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, aux_eq_lem_8675 (hK.smul₀ _) Bornology.isBounded_singleton aux_sym_8036.smul_set (Set.singleton_nonempty _),
    aux_eq_lem_11049 hK (sub_nonneg.2 hτ), aux_eq_zero_lem_1794, add_zero]

private theorem convex_norm_lt_lem {K : Set AuxNs119} (aux_sym_8036 : K.Nonempty) : ∃ (S : Set AuxNs119) (c : AuxNs119) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_step_26873, hind⟩ := exists_affineIndependent ℝ AuxNs119 K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, h_step_26873, affineSpan_nonempty]
    exact aux_sym_8036
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_step_26873]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem convex_finset_le_of_compact_lem {K : Set AuxNs119} (aux_sym_8036 : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset AuxNs119, S.Nonempty ∧ (S : Set AuxNs119) ⊆ K ∧
      aux_sym_50 c τ '' K ⊆ convexHull ℝ (S : Set AuxNs119) := by
  obtain ⟨S₀, c, r, h_step_22435, h_step_11691, hc₀, hr, hball⟩ := convex_norm_lt_lem aux_sym_8036
  refine ⟨c, convexHull_min h_step_11691 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, aux_sym_1206, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have h_step_18200 : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(h_step_22435.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := h_step_18200 _ aux_sym_8036.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨h_step_11691, aux_sym_1206⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := h_step_18200 p hp
    rw [Set.Finite.coe_toFinset]
    have h_step_41736 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (aux_sym_1206 hq) _ h_step_41736)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [aux_sym_50, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end aux_sym_4249.AuxNs65.AuxNs1410
