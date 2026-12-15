module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleEuclideanPlaneR2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic2846Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSpecPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogCardSumPart3
import Proofs.ConvexMeasure.ConvexMeasureNs184ConvexMeasure242Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem LogPlacedTensorCost.convex_measure_le_of_convex_lem_6 {P : Type} (G : LogPlacedTensorCost P) (ι : EuclideanPlaneR2 → P) (H : Set EuclideanPlaneR2) (hH : Convex ℝ H) (c : EuclideanPlaneR2)
    (hc : H ∈ 𝓝 c)     (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.WittSubspaceNs908 ∧ (∀ O, G.TensorLiouvilleNs16 O → F.TensorLiouvilleNs16 O) ∧
      ∀ x : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, c + x.y v ∈ H) →
        F.val x ≤ G.val { x with y := fun v => ι (c + x.y v) } := by
  exact ConvexMeasureNs184.convex_measure_le_of_convex_lem G hH hc hι

private theorem convex_measure_le_of_convex_lem_2 {f : EuclideanPlaneR2 → ℝ} (hf : ConvexOn ℝ Set.univ f) {B : ℝ}
    (hB : ∀ p, f p ≤ B)     (a b : EuclideanPlaneR2) : f a ≤ f b := by
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → f a ≤ (1 - r) * f b + r * B := by
    intro r hr hr1
    have matrix_linear_exists_lem_288 : (1 - r) • b + r • (b + r⁻¹ • (a - b)) = a := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_smul, one_smul]; abel
    have := hf.2 (Set.mem_univ b) (Set.mem_univ (b + r⁻¹ • (a - b)))
      (show (0 : ℝ) ≤ 1 - r by linarith) hr.le       (sub_add_cancel 1 r)
    rw [matrix_linear_exists_lem_288, smul_eq_mul, smul_eq_mul] at this
    exact this.trans (by gcongr; exact hB _)
  have ht : Tendsto (fun r : ℝ => (1 - r) * f b + r * B) (𝓝[>] 0) (𝓝 (f b)) := by
    have : Continuous fun r : ℝ => (1 - r) * f b + r * B := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr using key r hr.1 hr.2

namespace Flat
variable (F : Flat)

@[ext] theorem ext {F G : Flat} (h : F.val = G.val) : F = G := by
  rcases F with ⟨⟨⟩⟩; rcases G with ⟨⟨⟩⟩; cases h; rfl

theorem convex_measure_eq_of_convex_lem (T : (∀ v, X v) → ℚ) : ConvexOn ℝ Set.univ fun y : V → EuclideanPlaneR2 => F.val (core_arithmetic_eq_lem_4396 T y) := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have h := F.toLogPlacedTensorCost.core_arithmetic_eq_lem_300 T y y' ((1 - b) • y + b • y') ⟨hb, by linarith⟩ fun v => by
    simp only [F.prop_fld_1792, dist_eq_norm, Pi.add_apply, Pi.smul_apply]
    constructor
    · rw [show y v - ((1 - b) • y v + b • y' v) = b • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg hb]
    · rw [show (1 - b) • y v + b • y' v - y' v = (1 - b) • (y v - y' v) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)]
  simpa only [smul_eq_mul] using h

theorem matrix_linear_prop_lem_16 (x : CoreArithmeticNs444 EuclideanPlaneR2) (c : EuclideanPlaneR2) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let φ : EuclideanPlaneR2 → ℝ := fun c => F.val { x with y := fun v => x.y v + c }
  have hφ : ConvexOn ℝ Set.univ φ :=
    ((F.convex_measure_eq_of_convex_lem x.T).translate_right x.y).comp_linearMap (LinearMap.pi fun _ => LinearMap.id)
  have hB : ∀ c, φ c ≤ (∑ v, ‖x.y v‖) * x.logCardSumDef := fun c =>
    F.tensor_liouville_le_lem_90 (x := { x with y := fun v => x.y v + c }) x.core_arithmetic_le_lem_844 c (by positivity) fun v => by
      rw [F.prop_fld_1792, dist_comm, dist_eq_norm, add_sub_cancel_right]
      exact single_le_sum (f := fun v => ‖x.y v‖) (fun _ _ => norm_nonneg _) (mem_univ v)
  have h0 : φ 0 = F.val x := by simp only [φ, add_zero]
  exact ((convex_measure_le_of_convex_lem_2 hφ hB c 0).antisymm (convex_measure_le_of_convex_lem_2 hφ hB 0 c)).trans h0

theorem convex_measure_eq_of_cont_lem_2 (x : CoreArithmeticNs444 EuclideanPlaneR2) : Continuous fun G : Flat => G.val x := by
  exact (continuous_apply x).comp continuous_induced_dom

theorem convex_measure_eq_lem_8 : CompactSpace Flat := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨F, hlim, -⟩ := LogPlacedTensorCost.tendsto_eventually_lem_12 𝒰 (fun G : Flat => G.toLogPlacedTensorCost) fun p q =>
    ⟨dist p q, .of_forall fun G => (G.prop_fld_1792 p q).le⟩
  have h_step_hyp_32714 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (LogPlacedTensorCost.tendsto_eq_lem_152 hlim p q)
      (tendsto_const_nhds.congr fun G => (G.prop_fld_1792 p q).symm)
  refine ⟨⟨F, h_step_hyp_32714⟩, Set.mem_univ _, ?_⟩
  have hi : Topology.IsInducing fun F : Flat => F.val := ⟨rfl⟩
  exact Filter.tendsto_id'.1 (hi.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 hlim))

instance : CompactSpace Flat := convex_measure_eq_lem_8

theorem convex_measure_eq_lem_3302 (f : EuclideanPlaneR2 → EuclideanPlaneR2) {c : ℝ} (hc : 0 < c)
    (hf : ∀ p q, dist (f p) (f q) = c * dist p q) :
    ∃ G : Flat, (∀ x : CoreArithmeticNs444 EuclideanPlaneR2, c * G.val x = (F.tensorLiouvilleDef_10 f).val x) ∧ ∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O := by
  refine ⟨⟨(F.tensorLiouvilleDef_10 f).tensorLiouvilleDef_6 c⁻¹ (inv_nonneg.2 hc.le), fun p q => ?_⟩, fun x => ?_,
    fun O h => LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (h.tensorLiouvilleDef_10 f) c⁻¹ (inv_nonneg.2 hc.le)⟩
  · rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792, hf, inv_mul_cancel_left₀ hc.ne']
  · exact mul_inv_cancel_left₀ hc.ne' _

theorem convex_measure_eq_lem_128 : ∃ G : Flat, G.WittSubspaceNs908 ∧ G.Below F.toLogPlacedTensorCost ∧ ∀ O, F.TensorLiouvilleNs16 O → G.TensorLiouvilleNs16 O := by
  obtain ⟨G, hG, absDef_164, hle⟩ := LogPlacedTensorCost.convex_measure_le_of_convex_lem_6 F.toLogPlacedTensorCost id Set.univ convex_univ 0 Filter.univ_mem
    fun p _ q _ => F.prop_fld_1792 p q
  exact ⟨G, hG, fun x => by simpa using hle x fun _ => Set.mem_univ _, absDef_164⟩

end Flat

theorem closed_abs_le_lem (O : TensorLiouvilleNs156) : IsClosed {F : Flat | F.TensorLiouvilleNs16 O} := by
  refine closure_subset_iff_isClosed.1 fun F hF => ?_
  simp only [Set.mem_setOf_eq]
  intro V X Y _ _ _ _ S T y hS hT hS0 val_fld_2864 h
  exact closure_minimal (t := {G : Flat | G.val (core_arithmetic_eq_lem_4396 S y) ≤ G.val (core_arithmetic_eq_lem_4396 T y)})
    (fun G (hG : G.TensorLiouvilleNs16 O) => hG S T y hS hT hS0 val_fld_2864 h)
    (isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 _) (Flat.convex_measure_eq_of_cont_lem_2 _)) hF

theorem closed_abs_subset_lem : IsClosed {F : Flat | F.WittSubspaceNs908} := by
  simp only [Flat.WittSubspaceNs908, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (Flat.convex_measure_eq_of_cont_lem_2 _) (continuous_const.mul (Flat.convex_measure_eq_of_cont_lem_2 x))

private theorem closed_abs_exists_lem_2 (F : Flat) : IsClosed {G : Flat | G.Below F.toLogPlacedTensorCost} := by
  simp only [LogPlacedTensorCost.Below, Set.setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 x) continuous_const

theorem convex_measure_exists_of_closed_lem {K : Set Flat} (hK : IsClosed K) (h : K.Nonempty) :
    ∃ F ∈ K, ∀ G ∈ K, G.Below F.toLogPlacedTensorCost → G = F := by
  letI : Preorder Flat := Preorder.lift fun F : Flat => OrderDual.toDual F.val
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ K (fun c h_le_hyp_15204 hc y hy => by
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    obtain ⟨F, hF⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      ((directedOn_iff_directed.1 hc.directedOn).mono_comp _
        (g := fun z : Flat => K ∩ {G : Flat | G.Below z.toLogPlacedTensorCost})
        fun a b hab G hG => ⟨hG.1, fun x => (hG.2 x).trans (hab x)⟩)
      (fun z => ⟨z.1, h_le_hyp_15204 z.2, fun _ => le_rfl⟩) (fun z => (hK.inter (closed_abs_exists_lem_2 _)).isCompact)
      fun z => hK.inter (closed_abs_exists_lem_2 _)
    rw [Set.mem_iInter] at hF
    exact ⟨F, (hF ⟨y, hy⟩).1, fun z hz => (hF ⟨z, hz⟩).2⟩) h.some h.some_mem
  exact ⟨F, hF.prop, fun G hG h_le_hyp_14450 => Flat.ext (funext fun x => (h_le_hyp_14450 x).antisymm (hF.2 hG h_le_hyp_14450 x))⟩

private theorem convex_measure_prop_of_norm_lem_2 {F G : Flat} (hF : F.WittSubspaceNs908) (hG : G.WittSubspaceNs908)
    (h : ∀ l : CoreArithmeticNs444 EuclideanPlaneR2, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) : G.Below F.toLogPlacedTensorCost := by
  intro x
  have hs : 0 < 1 + ∑ u, ‖x.y u‖ := by positivity
  have := h { x with y := fun v => (1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v } fun v => by
    show ‖(1 + ∑ u, ‖x.y u‖)⁻¹ • x.y v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    linarith [single_le_sum (f := fun u => ‖x.y u‖) (fun _ _ => norm_nonneg _) (mem_univ v)]
  rw [hF _ _ (inv_nonneg.2 hs.le), hG _ _ (inv_nonneg.2 hs.le)] at this
  exact le_of_mul_le_mul_left this (inv_pos.2 hs)

theorem MinimalFlatLiouvilleBundle.norm_exists_lem_222 (C : MinimalFlatLiouvilleBundle) (x : CoreArithmeticNs444 EuclideanPlaneR2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (CoreArithmeticNs444 EuclideanPlaneR2)) (δ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  have IsConvexMeasureExistsPred82 : IsClosed (C.K ∩ {G : Flat | G.val x ≤ C.F.val x - ε}) :=
    C.closed.inter (isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 x) continuous_const)
  let I := {p : List (CoreArithmeticNs444 EuclideanPlaneR2) × ℝ // (∀ l ∈ p.1, ∀ v, ‖l.y v‖ ≤ 1) ∧ 0 < p.2}
  let t : I → Set Flat := fun i => {G : Flat | ∀ l ∈ i.1.1, G.val l ≤ C.F.val l + i.1.2}
  have : Nonempty I := ⟨⟨([], 1), by simp, one_pos⟩⟩
  obtain ⟨i, hi⟩ := IsConvexMeasureExistsPred82.isCompact.elim_directed_family_closed t (fun i => by
      simp only [t, Set.setOf_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (Flat.convex_measure_eq_of_cont_lem_2 l) continuous_const)
    (Set.disjoint_left.2 fun G ⟨hG, h_ne_zero_hyp_1812⟩ core_arithmetic_eq_lem_7230 => by
      have h_step_hyp_54088 : G.val x ≤ C.F.val x - ε := h_ne_zero_hyp_1812
      rw [Set.mem_iInter] at core_arithmetic_eq_lem_7230
      rw [C.minimal G hG (convex_measure_prop_of_norm_lem_2 (C.IsMvpolyPolySuppLePred16 _ C.mem) (C.IsMvpolyPolySuppLePred16 _ hG) fun l hl =>
        le_of_forall_pos_le_add fun δ hδ =>
          core_arithmetic_eq_lem_7230 ⟨([l], δ), by simpa using hl, hδ⟩ l (List.mem_singleton_self l))] at h_step_hyp_54088
      linarith)
    fun i j => ⟨⟨(i.1.1 ++ j.1.1, min i.1.2 j.1.2),
      fun l hl => (List.mem_append.1 hl).elim (i.2.1 l) (j.2.1 l), lt_min i.2.2 j.2.2⟩,
      fun G hG l hl => (hG l (List.mem_append_left _ hl)).trans (by simp),
      fun G hG l hl => (hG l (List.mem_append_right _ hl)).trans (by simp)⟩
  exact ⟨i.1.1, i.1.2, i.2.1, i.2.2, fun G hG h => not_lt.1 fun hlt =>
    Set.disjoint_left.1 hi ⟨hG, hlt.le⟩ h⟩

end PlacedTensorLiouville
