module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.ConvexMeasureNs184

variable {P : Type} (G : LogPlacedTensorCost P) (ι : EuclideanPlaneR2 → P) (c : EuclideanPlaneR2)

noncomputable def convexMeasureDef_242 : LogPlacedTensorCost EuclideanPlaneR2 := G.tensorLiouvilleDef_10 fun p => ι (c + p)

noncomputable def IsAbsLtPred40 (s : ℝ) : LogPlacedTensorCost EuclideanPlaneR2 :=
  ((convexMeasureDef_242 G ι c).tensorLiouvilleDef_10 fun p => s • p).tensorLiouvilleDef_6 |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem convex_measure_eq_lem_7100 {s : ℝ} (hs : 0 < s) (x : CoreArithmeticNs444 EuclideanPlaneR2) :
    (IsAbsLtPred40 G ι c s).val x = s⁻¹ * (convexMeasureDef_242 G ι c).val (core_arithmetic_eq_lem_4396 x.T fun v => s • x.y v) := by
  rw [IsAbsLtPred40, LogPlacedTensorCost.tensor_liouville_le_lem_36, abs_of_pos hs]
  rfl

theorem convex_measure_lt_lem_246 {O : TensorLiouvilleNs156} (h : G.TensorLiouvilleNs16 O) (s : ℝ) : (IsAbsLtPred40 G ι c s).TensorLiouvilleNs16 O :=
  LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 h _) _) _ _

theorem convex_measure_eq_lem_3100 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : CoreArithmeticNs444 EuclideanPlaneR2) :
    (IsAbsLtPred40 G ι c s).val (core_arithmetic_eq_lem_4396 x.T fun v => t • x.y v) = t * (IsAbsLtPred40 G ι c (s * t)).val x := by
  rw [convex_measure_eq_lem_7100 G ι c hs, convex_measure_eq_lem_7100 G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set EuclideanPlaneR2}

theorem cont_mem_lem (hc : H ∈ 𝓝 c) (p : EuclideanPlaneR2) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem convex_measure_le_of_convex_lem_8 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : CoreArithmeticNs444 EuclideanPlaneR2) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (convexMeasureDef_242 G ι c).val (core_arithmetic_eq_lem_4396 x.T fun v => r • x.y v) ≤ r * (convexMeasureDef_242 G ι c).val x := by
  have h := G.core_arithmetic_eq_lem_300 x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.matrix_linear_prop_lem_2592 x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem convex_measure_le_of_convex_lem_10 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : CoreArithmeticNs444 EuclideanPlaneR2) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (IsAbsLtPred40 G ι c r).val x ≤ (convexMeasureDef_242 G ι c).val x := by
  rw [convex_measure_eq_lem_7100 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact convex_measure_le_of_convex_lem_8 G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem tendsto_exists_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : CoreArithmeticNs444 EuclideanPlaneR2) : ∃ a, Tendsto (fun s => (IsAbsLtPred40 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => cont_mem_lem hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact LogPlacedTensorCost.tensor_liouville_le_lem_6 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := convex_measure_le_of_convex_lem_10 G hH (mem_of_mem_nhds hc) hι (core_arithmetic_eq_lem_4396 x.T fun v => t • x.y v) (hmem ht) hr
  rw [convex_measure_eq_lem_3100 G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (IsAbsLtPred40 G ι c s).val x ≤ (IsAbsLtPred40 G ι c t).val x
  rwa [convex_measure_eq_lem_7100 G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem convex_measure_eq_lem_6162 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : EuclideanPlaneR2) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (IsAbsLtPred40 G ι c s).d p q = dist p q := by
  filter_upwards [cont_mem_lem hc p, cont_mem_lem hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [IsAbsLtPred40, convexMeasureDef_242, LogPlacedTensorCost.tensor_liouville_le_lem_176, LogPlacedTensorCost.tensor_liouville_eq_lem_166, LogPlacedTensorCost.tensor_liouville_eq_lem_166, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem convex_measure_prop_of_tendsto_lem_6 (F : Flat) (h : ∀ x, Tendsto (fun s => (IsAbsLtPred40 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.WittSubspaceNs908 := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.matrix_linear_prop_lem_2592 x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (convex_measure_eq_lem_3100 G ι c hs ht x).symm

theorem convex_measure_le_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.WittSubspaceNs908 ∧ (∀ O, G.TensorLiouvilleNs16 O → F.TensorLiouvilleNs16 O) ∧
      ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, c + x.y v ∈ H) → F.val x ≤ (convexMeasureDef_242 G ι c).val x := by
  choose f hf using tendsto_exists_of_convex_lem G hH hc hι
  obtain ⟨F, rfl, absDef_164⟩ := LogPlacedTensorCost.tensor_liouville_eventually_of_tendsto_lem (IsAbsLtPred40 G ι c) f hf
  have h_step_hyp_32714 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (LogPlacedTensorCost.tendsto_eq_lem_152 hf p q)
      (tendsto_const_nhds.congr' ((convex_measure_eq_lem_6162 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, h_step_hyp_32714⟩, convex_measure_prop_of_tendsto_lem_6 G _ hf, fun O hO => absDef_164 O (.of_forall (convex_measure_lt_lem_246 G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact convex_measure_le_of_convex_lem_10 G hH (mem_of_mem_nhds hc) hι x hx hs

end PlacedTensorLiouville.ConvexMeasureNs184
