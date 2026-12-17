module

public import Proofs.Convex.ConvexMeasureIntegralEq2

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
  obtain ⟨K', hK', h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', h_step_55426⟩ := h1 q hq
  obtain ⟨z, hz, h_step_43703⟩ := h2 _ (hK' hp' hq' ha hb hab)
  have hd := dist_add_add_le (a • p) (b • q) (a • p') (b • q')
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hd
  have hT := dist_triangle (a • p + b • q) (a • p' + b • q') z
  obtain rfl : b = 1 - a := by linarith
  exact ⟨z, hz, by nlinarith [mul_le_mul_of_nonneg_left hpp ha, mul_le_mul_of_nonneg_left h_step_55426 hb]⟩

theorem convex_eventually_subset_lem {ι : Type} (𝒰 : Ultrafilter ι) {L : Set AuxNs119} (hL : IsCompact L)
    (aux_sym_9807 : ι → Set AuxNs119)
    (h : ∀ i, (aux_sym_9807 i).Nonempty ∧ IsCompact (aux_sym_9807 i) ∧ Convex ℝ (aux_sym_9807 i) ∧ aux_sym_9807 i ⊆ L) :
    ∃ K : Set AuxNs119, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), aux_sym_7087 δ K (aux_sym_9807 i) ∧ aux_sym_7087 δ (aux_sym_9807 i) K := by
  let f : ι → NonemptyCompacts AuxNs119 := fun i => ⟨⟨aux_sym_9807 i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨C, aux_sym_7773, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds
    (𝒰.map f) (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => (h i).2.2.2)))
  have key : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), aux_sym_7087 δ C (aux_sym_9807 i) ∧ aux_sym_7087 δ (aux_sym_9807 i) C := by
    intro δ hδ
    filter_upwards [hlim (Metric.ball_mem_nhds C hδ)] with i hi
    have hd : Metric.hausdorffDist (aux_sym_9807 i) C < δ := hi
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (h i).1 C.nonempty
      (h i).2.1.isBounded C.isCompact.isBounded
    exact ⟨fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt' hp hd fin).imp
      fun q h => ⟨h.1, (dist_comm p q).trans_le h.2.le⟩,
      fun p hp => (Metric.exists_dist_lt_of_hausdorffDist_lt hp hd fin).imp
        fun q h => ⟨h.1, h.2.le⟩⟩
  exact ⟨C, ⟨C.nonempty, C.isCompact, convex_lem_15 C.isCompact.isClosed fun δ hδ =>
    let ⟨i, hi⟩ := (key δ hδ).exists; ⟨aux_sym_9807 i, (h i).2.2.1, hi⟩, aux_sym_7773⟩, key⟩

def aux_sym_50 (c : AuxNs119) (τ : ℝ) (p : AuxNs119) : AuxNs119 := (1 - τ) • p + τ • c

open Pointwise in
theorem aux_eq_lem_7358 {K : Set AuxNs119} (hK : Bornology.IsBounded K) (aux_sym_8036 : K.Nonempty) (c : AuxNs119)
    {τ : ℝ} (hτ : τ ≤ 1) :
    aux_sym_8658 (aux_sym_50 c τ '' K) = (1 - τ) * aux_sym_8658 K := by
  have h_step_5657 : aux_sym_50 c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]; rfl
  rw [h_step_5657, aux_eq_lem_8675 (hK.smul₀ _) Bornology.isBounded_singleton aux_sym_8036.smul_set
    (Set.singleton_nonempty _), aux_eq_lem_11049 hK (by linarith), aux_eq_zero_lem_1794, add_zero]

private theorem convex_norm_lt_lem {K : Set AuxNs119} (aux_sym_8036 : K.Nonempty) : ∃ (S : Set AuxNs119) (c : AuxNs119) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, h_step_26873, hind⟩ := exists_affineIndependent ℝ AuxNs119 K
  have h_step_50788 : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => by
    obtain ⟨p, hp⟩ := aux_sym_8036
    simpa [← h_step_26873, h] using subset_affineSpan ℝ K hp
  obtain ⟨c, hc⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ S)).2 h_step_50788.convexHull
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have hKA : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, h_step_26873]; exact subset_affineSpan ℝ K
  refine ⟨S, y, r, (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance, hSK,
    by have := interior_subset hy; exact this, hr, fun p hp q hq t ht => ?_⟩
  exact hball (a := ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hKA hp) (hKA hq) y.2⟩)
    (by simpa [Subtype.dist_eq, dist_eq_norm] using ht)

theorem convex_finset_le_of_compact_lem {K : Set AuxNs119} (aux_sym_8036 : K.Nonempty) (hK : IsCompact K)
    (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset AuxNs119, S.Nonempty ∧ (S : Set AuxNs119) ⊆ K ∧
      aux_sym_50 c τ '' K ⊆ convexHull ℝ (S : Set AuxNs119) := by
  obtain ⟨S₀, c, r, h_step_11691, h_step_34872, hc₀, hr, hS⟩ := convex_norm_lt_lem aux_sym_8036
  refine ⟨c, convexHull_min h_step_34872 hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, aux_sym_1206, hN, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  refine ⟨hN.toFinset ∪ h_step_11691.toFinset, by simpa using Or.inr (convexHull_nonempty_iff.1 ⟨c, hc₀⟩),
    by simpa using Set.union_subset aux_sym_1206 h_step_34872, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpq
  have ht : 0 ≤ (1 - τ) / τ := div_nonneg (by linarith) hτ.le
  have h_step_54331 : τ * ((1 - τ) / τ) = 1 - τ := by field_simp
  have hw := hS p hp q (aux_sym_1206 hq) ((1 - τ) / τ) (by
    rw [norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_left hpq.le ht, mul_pos hτ hr,
      (by field_simp : (1 - τ) / τ * (τ * r) = (1 - τ) * r)])
  have heq : aux_sym_50 c τ p = (1 - τ) • q + τ • (((1 - τ) / τ) • (p - q) + c) := by
    rw [aux_sym_50, smul_add, smul_smul, h_step_54331, smul_sub]; abel
  rw [heq]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hq]))
    (convexHull_mono (by simp) hw) (by linarith) hτ.le
    (by ring)

end aux_sym_4249.AuxNs65.AuxNs1410
