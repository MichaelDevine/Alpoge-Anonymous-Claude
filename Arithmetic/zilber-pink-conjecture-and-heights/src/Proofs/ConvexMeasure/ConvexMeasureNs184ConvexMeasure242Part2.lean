module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.ConvexMeasureNs184

variable {P : Type} (G : LogPlacedTensorCost P) (ι : EuclideanPlaneR2 → P) (c : EuclideanPlaneR2)

noncomputable def convexMeasureDef_242 : LogPlacedTensorCost EuclideanPlaneR2 := G.tensorLiouvilleDef_10 fun p => ι (c + p)

noncomputable def IsAbsLtPred40 (s : ℝ) : LogPlacedTensorCost EuclideanPlaneR2 :=
  ((convexMeasureDef_242 G ι c).tensorLiouvilleDef_10 fun p => s • p).tensorLiouvilleDef_6 |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem convex_measure_eq_lem_7100 {s : ℝ} (hs : 0 < s) (x : CoreArithmeticNs444 EuclideanPlaneR2) :
    (IsAbsLtPred40 G ι c s).val x = s⁻¹ * (convexMeasureDef_242 G ι c).val (core_arithmetic_eq_lem_4396 x.T fun v => s • x.y v) := by
  rw [IsAbsLtPred40, LogPlacedTensorCost.tensor_liouville_le_lem_36, abs_of_pos hs]; rfl

theorem convex_measure_eq_lem_3100 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : CoreArithmeticNs444 EuclideanPlaneR2) :
    (IsAbsLtPred40 G ι c s).val (core_arithmetic_eq_lem_4396 x.T fun v => t • x.y v) = t * (IsAbsLtPred40 G ι c (s * t)).val x := by
  simp only [convex_measure_eq_lem_7100 G ι c hs, convex_measure_eq_lem_7100 G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set EuclideanPlaneR2}

theorem cont_mem_lem (hc : H ∈ 𝓝 c) (p : EuclideanPlaneR2) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem convex_measure_le_of_convex_lem_10 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : CoreArithmeticNs444 EuclideanPlaneR2) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (IsAbsLtPred40 G ι c r).val x ≤ (convexMeasureDef_242 G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.core_arithmetic_eq_lem_300 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.matrix_linear_prop_lem_2592 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [convex_measure_eq_lem_7100 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem tendsto_exists_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : CoreArithmeticNs444 EuclideanPlaneR2) : ∃ a, Tendsto (fun s => (IsAbsLtPred40 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => cont_mem_lem hc (x.y v))
  have mono : MonotoneOn (fun s => (IsAbsLtPred40 G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := convex_measure_le_of_convex_lem_10 G hH (mem_of_mem_nhds hc) hι (core_arithmetic_eq_lem_4396 x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [convex_measure_eq_lem_3100 G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [convex_measure_eq_lem_7100 G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (IsAbsLtPred40 G ι c s).tensor_liouville_le_lem_6 x⟩⟩

theorem convex_measure_eq_lem_6162 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : EuclideanPlaneR2) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (IsAbsLtPred40 G ι c s).d p q = dist p q := by
  filter_upwards [cont_mem_lem hc p, cont_mem_lem hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [IsAbsLtPred40, LogPlacedTensorCost.tensor_liouville_le_lem_176, convexMeasureDef_242, LogPlacedTensorCost.tensor_liouville_eq_lem_166, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem convex_measure_prop_of_tendsto_lem_6 (F : Flat)
    (h : ∀ x, Tendsto (fun s => (IsAbsLtPred40 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.WittSubspaceNs908 := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.matrix_linear_prop_lem_2592 x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (core_arithmetic_eq_lem_4396 x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (convex_measure_eq_lem_3100 G ι c hs ht x).symm

theorem convex_measure_le_of_convex_lem (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.WittSubspaceNs908 ∧ (∀ O, G.TensorLiouvilleNs16 O → F.TensorLiouvilleNs16 O) ∧
      ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, c + x.y v ∈ H) → F.val x ≤ (convexMeasureDef_242 G ι c).val x := by
  choose f hf using tendsto_exists_of_convex_lem G hH hc hι
  obtain ⟨F, rfl, hF⟩ := LogPlacedTensorCost.tensor_liouville_eventually_of_tendsto_lem (IsAbsLtPred40 G ι c) f hf
  have prop_fld_1792 : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (LogPlacedTensorCost.tendsto_eq_lem_152 hf p q)
    (tendsto_const_nhds.congr' ((convex_measure_eq_lem_6162 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, prop_fld_1792⟩, convex_measure_prop_of_tendsto_lem_6 G ⟨F, prop_fld_1792⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact convex_measure_le_of_convex_lem_10 G hH (mem_of_mem_nhds hc) hι x hx hr

end PlacedTensorLiouville.ConvexMeasureNs184
