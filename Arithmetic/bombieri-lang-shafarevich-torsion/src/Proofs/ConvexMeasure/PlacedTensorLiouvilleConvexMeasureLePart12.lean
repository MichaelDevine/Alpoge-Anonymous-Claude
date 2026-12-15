module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpec
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSum
import Proofs.ConvexMeasure.ConvexMeasureNs184ConvexMeasure242

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem LogPlacedTensorCost.convex_measure_le_of_convex_lem_6 {P : Type} (G : LogPlacedTensorCost P) (ι : EuclideanPlaneR2 → P) (H : Set EuclideanPlaneR2) (hH : Convex ℝ H) (c : EuclideanPlaneR2) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.WittSubspaceNs908 ∧ (∀ O, G.TensorLiouvilleNs16 O → F.TensorLiouvilleNs16 O) ∧
      ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, c + x.y v ∈ H) → F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } :=
  ConvexMeasureNs184.convex_measure_le_of_convex_lem G hH hc hι

private theorem convex_measure_le_of_convex_lem_2 {f : EuclideanPlaneR2 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ} (hB : ∀ p, f p ≤ B)
    (a b : EuclideanPlaneR2) : f a ≤ f b := by
  have hlim : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  have h := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b))) (sub_nonneg.2 hr.2) hr.1.le (sub_add_cancel ..)
  rw [smul_add, smul_inv_smul₀ hr.1.ne', show (1 - r) • b + (r • b + (a - b)) = a by module] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB _) hr.1.le))

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr; exact LogPlacedTensorCost.ext h

theorem convex_measure_eq_of_convex_lem (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlaneR2 => F.val (core_arithmetic_eq_lem_4396 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a r ha hr matrix_linear_eq_zero_lem_1486 => ?_⟩
  obtain rfl : a = 1 - r := eq_sub_of_add_eq matrix_linear_eq_zero_lem_1486
  refine F.core_arithmetic_eq_lem_300 T y y' _ ⟨hr, sub_nonneg.1 ha⟩ fun v => ?_
  rw [F.prop_fld_1792, F.prop_fld_1792, F.prop_fld_1792, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show y v - ((1 - r) • y v + r • y' v) = r • (y v - y' v) by module,
    show (1 - r) • y v + r • y' v - y' v = (1 - r) • (y v - y' v) by module, norm_smul, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg ha]
  exact ⟨rfl, rfl⟩

theorem matrix_linear_prop_lem_16 (x : CoreArithmeticNs444 EuclideanPlaneR2) (c : EuclideanPlaneR2) : F.val { x with y := fun v => x.y v + c } = F.val x := by
  have hconv : ConvexOn ℝ Set.univ fun c : EuclideanPlaneR2 => F.val (core_arithmetic_eq_lem_4396 x.T fun v => x.y v + c) :=
    ⟨convex_univ, fun p _ q _ a r ha hr matrix_linear_eq_zero_lem_1486 => by
      have h := (F.convex_measure_eq_of_convex_lem x.T).2 (Set.mem_univ fun v => x.y v + p) (Set.mem_univ fun v => x.y v + q) ha hr matrix_linear_eq_zero_lem_1486
      have hy : (a • fun v => x.y v + p) + (r • fun v => x.y v + q) = fun v => x.y v + (a • p + r • q) := by
        obtain rfl : a = 1 - r := eq_sub_of_add_eq matrix_linear_eq_zero_lem_1486
        funext v
        simp only [Pi.add_apply, Pi.smul_apply]
        module
      rwa [hy] at h⟩
  have hbdd : ∀ c : EuclideanPlaneR2, F.val (core_arithmetic_eq_lem_4396 x.T fun v => x.y v + c) ≤ (∑ v, ‖x.y v‖) * x.logCardSumDef := fun c =>
    F.tensor_liouville_le_lem_90 (x := core_arithmetic_eq_lem_4396 x.T fun v => x.y v + c) x.core_arithmetic_le_lem_844 c (sum_nonneg fun _ _ => norm_nonneg _) fun v => by
      rw [F.prop_fld_1792, dist_comm, dist_add_self_left]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  simpa using le_antisymm (convex_measure_le_of_convex_lem_2 hconv hbdd c 0) (convex_measure_le_of_convex_lem_2 hconv hbdd 0 c)

theorem convex_measure_eq_of_cont_lem_2 (x : CoreArithmeticNs444 EuclideanPlaneR2) : Continuous fun G : Flat => G.val x :=
  (continuous_apply x).comp continuous_induced_dom

theorem convex_measure_eq_lem_8 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hF, -⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 (fun G : Flat => G.toLogPlacedTensorCost) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.prop_fld_1792 p q).le⟩
  have h_step_hyp_32714 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (LogPlacedTensorCost.tendsto_eq_lem_152 hF p q) (tendsto_const_nhds.congr fun G => (G.prop_fld_1792 p q).symm)
  refine ⟨⟨F, h_step_hyp_32714⟩, Set.mem_univ _, ?_⟩
  rw [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]
  exact hF

instance : CompactSpace Flat := convex_measure_eq_lem_8

theorem convex_measure_eq_lem_3302 (f : EuclideanPlaneR2 → EuclideanPlaneR2) {c : ℝ} (hc : 0 < c) (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : CoreArithmeticNs444 EuclideanPlaneR2, c * G.val x = (F.tensorLiouvilleDef_10 f).val x) ∧ ∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O :=
  ⟨⟨(F.tensorLiouvilleDef_10 f).tensorLiouvilleDef_6 c⁻¹ (inv_nonneg.2 hc.le), fun p q => by
      rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, hf, inv_mul_cancel_left₀ hc.ne']⟩,
    fun _ => mul_inv_cancel_left₀ hc.ne' _, fun _ hO => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_10 hO f) _ (inv_nonneg.2 hc.le)⟩

theorem convex_measure_eq_lem_128 : ∃ G : Flat, G.WittSubspaceNs908 ∧ G.Below F.toLogPlacedTensorCost ∧ ∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O := by
  obtain ⟨G, h1, h2, h3⟩ := F.toLogPlacedTensorCost.convex_measure_le_of_convex_lem_6 id Set.univ convex_univ 0 univ_mem fun p _ q _ => F.prop_fld_1792 p q
  exact ⟨G, h1, fun x => by simpa using h3 x fun _ => trivial, h2⟩

end Flat

theorem closed_abs_le_lem (O : TensorLiouvilleNs156) : IsClosed {F : Flat | F.TensorLiouvilleNs16 O} := by
  refine isClosed_of_closure_subset fun F hF V X Y _ _ _ _ S T y hS hT hS0 val_fld_2864 H => ?_
  have hsub : {G : Flat | G.TensorLiouvilleNs16 O} ⊆ {G | G.val (core_arithmetic_eq_lem_4396 S y) ≤ G.val (core_arithmetic_eq_lem_4396 T y)} := fun G hG => hG S T y hS hT hS0 val_fld_2864 H
  exact closure_minimal hsub (isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 _) (Flat.convex_measure_eq_of_cont_lem_2 _)) hF

theorem closed_abs_subset_lem : IsClosed {F : Flat | F.WittSubspaceNs908} := by
  refine isClosed_of_closure_subset fun F hF x t ht => ?_
  have hsub : {G : Flat | G.WittSubspaceNs908} ⊆ {G | G.val { x with y := fun v => t • x.y v } = t * G.val x} :=
    fun G hG => hG x t ht
  exact closure_minimal hsub (isClosed_eq (Flat.convex_measure_eq_of_cont_lem_2 _) ((Flat.convex_measure_eq_of_cont_lem_2 x).const_mul t)) hF

private theorem closed_abs_exists_lem_2 (F : Flat) : IsClosed {G : Flat | G.Below F.toLogPlacedTensorCost} := by
  simp only [LogPlacedTensorCost.Below, Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 x) continuous_const

theorem convex_measure_exists_of_closed_lem {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.Below F.toLogPlacedTensorCost → G = F := by
  let _ : Preorder Flat := Preorder.lift fun F => OrderDual.toDual F.val
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c hc hchain G₀ hG₀ => by
    have : Nonempty c := ⟨⟨G₀, hG₀⟩⟩
    have polynomial_rings_eq_lem_148 : ∀ G : c, IsClosed (K ∩ {G' : Flat | G'.Below G.1.toLogPlacedTensorCost}) := fun G => hK.inter (closed_abs_exists_lem_2 _)
    obtain ⟨B, hB⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun G : c => K ∩ {G' : Flat | G'.Below G.1.toLogPlacedTensorCost})
      (fun G G' : c => by
        obtain ⟨G'', hG'', h₁, h₂⟩ := hchain.directedOn G G.2 G' G'.2
        exact ⟨⟨G'', hG''⟩, fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₁ x)⟩,
          fun _ h => ⟨h.1, fun x => (h.2 x).trans (h₂ x)⟩⟩)
      (fun G => ⟨G.1, hc G.2, fun _ => le_rfl⟩) (fun G => (polynomial_rings_eq_lem_148 G).isCompact) polynomial_rings_eq_lem_148
    rw [Set.mem_iInter] at hB
    exact ⟨B, (hB ⟨G₀, hG₀⟩).1, fun G hG => (hB ⟨G, hG⟩).2⟩) F₀ hF₀
  exact ⟨F, hF.1, fun G hG h_le_hyp_14450 => Flat.ext (funext fun x => le_antisymm (h_le_hyp_14450 x) (hF.2 hG h_le_hyp_14450 x))⟩

private theorem convex_measure_prop_of_norm_lem_2 {F G : Flat} (hF : F.WittSubspaceNs908) (hG : G.WittSubspaceNs908)
    (h : ∀ l : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.Below F.toLogPlacedTensorCost := fun x => by
  have hR : 0 < 1 + ∑ v, ‖x.y v‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ v, ‖x.y v‖)⁻¹ • x.y v } fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_one₀ hR]
    exact (single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans
      (le_add_of_nonneg_left zero_le_one)
  rw [hF x _ (inv_nonneg.2 hR.le), hG x _ (inv_nonneg.2 hR.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hR)

theorem MinimalFlatLiouvilleBundle.norm_exists_lem_222 (C : MinimalFlatLiouvilleBundle) (x : CoreArithmeticNs444 EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  let I := {i : List (CoreArithmeticNs444 EuclideanPlaneR2) × ℝ // (∀ l ∈ i.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < i.2}
  let t : I → Set Flat := fun i => {G | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  have polynomial_rings_eq_lem_148 : ∀ i, IsClosed (t i) := fun i => by
    simp only [t, Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 l) continuous_const
  have hdir : Directed (· ⊇ ·) t := fun i j =>
    ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2), List.forall_mem_append.2 ⟨i.2.1, j.2.1⟩, lt_min i.2.2 j.2.2⟩,
      fun _ hG l hl => (hG l (List.mem_append_left _ hl)).trans (add_le_add le_rfl (min_le_left ..)),
      fun _ hG l hl => (hG l (List.mem_append_right _ hl)).trans (add_le_add le_rfl (min_le_right ..))⟩
  have h_step_hyp_23802 : IsClosed (C.K ∩ {G | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 x) continuous_const)
  obtain ⟨i, hi⟩ := h_step_hyp_23802.isCompact.elim_directed_family_closed t polynomial_rings_eq_lem_148 (Set.disjoint_left.2 fun G hG h_le_hyp_1668 => by
    obtain rfl := C.minimal G hG.1 (convex_measure_prop_of_norm_lem_2 (C.IsMvpolyPolySuppLePred16 _ C.mem) (C.IsMvpolyPolySuppLePred16 G hG.1) fun l hl =>
      le_of_forall_pos_le_add fun δ hδ =>
        Set.mem_iInter.1 h_le_hyp_1668 ⟨([l], δ), List.forall_mem_singleton.2 hl, hδ⟩ l (List.mem_singleton_self l))
    exact (sub_lt_self _ hε).not_ge hG.2) hdir
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => le_of_not_ge fun hx => Set.disjoint_left.1 hi ⟨hG, hx⟩ h⟩

end PlacedTensorLiouville
