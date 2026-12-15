module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2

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
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_step_hyp_62604⟩ := h1 q hq
  obtain ⟨z, hz, h_diff_hyp_86⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left h_step_hyp_62604 hb]⟩

theorem compact_convex_eventually_lem {ι : Type} (𝒰 : Ultrafilter ι) {L : Set EuclideanPlaneR2} (hL : IsCompact L)
    (coreArithmeticDef_2592 : ι → Set EuclideanPlaneR2)
    (h : ∀ i, (coreArithmeticDef_2592 i).Nonempty ∧ IsCompact (coreArithmeticDef_2592 i) ∧ Convex ℝ (coreArithmeticDef_2592 i) ∧ coreArithmeticDef_2592 i ⊆ L) :
    ∃ K : Set EuclideanPlaneR2, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), MatrixLinearExpansionNs δ K (coreArithmeticDef_2592 i) ∧ MatrixLinearExpansionNs δ (coreArithmeticDef_2592 i) K := by
  let f : ι → NonemptyCompacts EuclideanPlaneR2 := fun i => ⟨⟨coreArithmeticDef_2592 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, val_fld_4704, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), MatrixLinearExpansionNs δ C (coreArithmeticDef_2592 i) ∧ MatrixLinearExpansionNs δ (coreArithmeticDef_2592 i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (coreArithmeticDef_2592 i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, convex_prop_of_closed_lem C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨coreArithmeticDef_2592 i, (h i).2.2.1, hi⟩, val_fld_4704⟩, key⟩

def submoduleSubmoduleDef (c : EuclideanPlaneR2) (τ : ℝ) (p : EuclideanPlaneR2) : EuclideanPlaneR2 := (1 - τ) • p + τ • c

open Pointwise in
theorem tensor_liouville_eq_lem_434 {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) (coeff_ne_zero_of_val_lem : K.Nonempty) (c : EuclideanPlaneR2)
    {τ : ℝ} (hτ : τ ≤ 1) :
    integralDef_36 (submoduleSubmoduleDef c τ '' K) = (1 - τ) * integralDef_36 K := by
  have h_step_hyp_6472 : submoduleSubmoduleDef c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [h_step_hyp_6472, convex_measure_eq_lem_3910 (hK.smul₀ _) Bornology.isBounded_singleton coeff_ne_zero_of_val_lem.smul_set
    (Set.singleton_nonempty _), convex_measure_eq_lem_4994 hK (by linarith), convex_measure_eq_zero_lem_936, add_zero]

private theorem norm_lt_lem_86 {K : Set EuclideanPlaneR2} (coeff_ne_zero_of_val_lem : K.Nonempty) : ∃ (S : Set EuclideanPlaneR2) (c : EuclideanPlaneR2) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_mem_hyp_2074, hind⟩ := exists_affineIndependent ℝ EuclideanPlaneR2 K
  have h_nonempty_hyp_44 : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := coeff_ne_zero_of_val_lem
    simpa [← h_mem_hyp_2074, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 h_nonempty_hyp_44.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_mem_hyp_2074]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem tensor_liouville_subset_of_compact_convex_lem {K : Set EuclideanPlaneR2} (coeff_ne_zero_of_val_lem : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset EuclideanPlaneR2, S.Nonempty ∧ (S : Set EuclideanPlaneR2) ⊆ K ∧
      submoduleSubmoduleDef c τ '' K ⊆ convexHull ℝ (S : Set EuclideanPlaneR2) := by
  obtain ⟨S₀, c, r, h_eq_hyp_2056, h_step_hyp_39468, hc₀, hr, hS⟩ := norm_lt_lem_86 coeff_ne_zero_of_val_lem
  refine ⟨c, convexHull_min h_step_hyp_39468 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, val_fld_532, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ h_eq_hyp_2056.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset val_fld_532 h_step_hyp_39468, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have h_step_hyp_61398 : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (val_fld_532 hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : submoduleSubmoduleDef c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [submoduleSubmoduleDef, smul_add, smul_smul, h_step_hyp_61398, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
