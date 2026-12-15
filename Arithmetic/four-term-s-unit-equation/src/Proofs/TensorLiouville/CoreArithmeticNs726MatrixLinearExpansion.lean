module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726

def MatrixLinearExpansionNs (δ : ℝ) (K K' : Set EuclideanPlaneR2) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_prop_of_closed_lem {K : Set EuclideanPlaneR2} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set EuclideanPlaneR2, Convex ℝ K' ∧ MatrixLinearExpansionNs δ K K' ∧ MatrixLinearExpansionNs δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_step_hyp_62604⟩ := h1 q hq
  obtain ⟨r, hr, h_eq_hyp_2206⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem compact_convex_eventually_lem {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlaneR2} (hL : IsCompact L) (coreArithmeticDef_2592 : ι → Set EuclideanPlaneR2)
    (h : ∀ i, (coreArithmeticDef_2592 i).Nonempty ∧ IsCompact (coreArithmeticDef_2592 i) ∧ Convex ℝ (coreArithmeticDef_2592 i) ∧ coreArithmeticDef_2592 i ⊆ L) :
    ∃ K : Set EuclideanPlaneR2, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), MatrixLinearExpansionNs δ K (coreArithmeticDef_2592 i) ∧ MatrixLinearExpansionNs δ (coreArithmeticDef_2592 i) K := by
  let C : ι → NonemptyCompacts EuclideanPlaneR2 := fun i => ⟨⟨coreArithmeticDef_2592 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have h_step_hyp_47996 : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), MatrixLinearExpansionNs δ K (coreArithmeticDef_2592 i) ∧ MatrixLinearExpansionNs δ (coreArithmeticDef_2592 i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set EuclideanPlaneR2)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex_prop_of_closed_lem K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, h_step_hyp_47996⟩
  obtain ⟨i, hi⟩ := (h_step_hyp_47996 δ hδ).exists
  exact ⟨coreArithmeticDef_2592 i, (h i).2.2.1, hi⟩

def submoduleSubmoduleDef (c : EuclideanPlaneR2) (τ : ℝ) (p : EuclideanPlaneR2) : EuclideanPlaneR2 := (1 - τ) • p + τ • c

open Pointwise in
theorem tensor_liouville_eq_lem_434 {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) (coeff_ne_zero_of_val_lem : K.Nonempty) (c : EuclideanPlaneR2) {τ : ℝ} (hτ : τ ≤ 1) :
    integralDef_36 (submoduleSubmoduleDef c τ '' K) = (1 - τ) * integralDef_36 K := by
  have e : submoduleSubmoduleDef c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, convex_measure_eq_lem_3910 (hK.smul₀ _) Bornology.isBounded_singleton coeff_ne_zero_of_val_lem.smul_set (Set.singleton_nonempty _),
    convex_measure_eq_lem_4994 hK (sub_nonneg.2 hτ), convex_measure_eq_zero_lem_936, add_zero]

private theorem norm_lt_lem_86 {K : Set EuclideanPlaneR2} (coeff_ne_zero_of_val_lem : K.Nonempty) : ∃ (S : Set EuclideanPlaneR2) (c : EuclideanPlaneR2) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_mem_hyp_2074, hind⟩ := exists_affineIndependent ℝ EuclideanPlaneR2 K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, h_mem_hyp_2074, affineSpan_nonempty]
    exact coeff_ne_zero_of_val_lem
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_mem_hyp_2074]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem tensor_liouville_subset_of_compact_convex_lem {K : Set EuclideanPlaneR2} (coeff_ne_zero_of_val_lem : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlaneR2, S.Nonempty ∧ (S : Set EuclideanPlaneR2) ⊆ K ∧
      submoduleSubmoduleDef c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlaneR2) := by
  obtain ⟨S₀, c, r, h_step_hyp_25364, h_eq_hyp_2056, hc₀, hr, hball⟩ := norm_lt_lem_86 coeff_ne_zero_of_val_lem
  refine ⟨c, convexHull_min h_eq_hyp_2056 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, val_fld_532, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have h_exists_hyp_160 : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(h_step_hyp_25364.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := h_exists_hyp_160 _ coeff_ne_zero_of_val_lem.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨h_eq_hyp_2056, val_fld_532⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := h_exists_hyp_160 p hp
    rw [Set.Finite.coe_toFinset]
    have h_step_hyp_47216 : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (val_fld_532 hq) _ h_step_hyp_47216)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [submoduleSubmoduleDef, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
