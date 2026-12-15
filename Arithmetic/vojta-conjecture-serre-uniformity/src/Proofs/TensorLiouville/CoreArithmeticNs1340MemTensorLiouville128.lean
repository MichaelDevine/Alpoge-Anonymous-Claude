module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville92
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : ConvexMeasureNs2180 B} {ε γ₀ G : ℝ} {R : Set EuclideanPlaneR2}

def tensorLiouvilleDef_128 (D : ConvexMeasureNs2180 B) (t : D.J → ℝ) : CoreArithmeticStruct218 D → EuclideanPlaneR2 := Sum.elim (fun a => D.pos a) fun j => D.mvpolyPolyDerivDef_50 j (t j)

theorem tensor_liouville_eq_lem_244 (t : D.J → ℝ) (b : B) : IsAbsLePred4 (coreArithmeticDef_2740 D) (tensorLiouvilleDef_128 D t) b = D.IsAbsSumLePred12 t b := by
  ext p
  simp [IsAbsLePred4, ConvexMeasureNs2180.IsAbsSumLePred12, coreArithmeticDef_2740, tensorLiouvilleDef_128, and_assoc]

theorem surj_lt_lem (t : D.J → ℝ) (b : B) : integralDef_36 (D.IsAbsSumLePred12 t b) = Flat.PolynomialRingsNs1990 fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_128 D t h := by
  rw [convex_measure_eq_lem_5086, ← tensor_liouville_eq_lem_244, IsAbsLePred4, Set.image_eq_range]
  rfl

theorem surj_eq_lem_30 (hD : D.CoreArithmeticNs3170 ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (coreArithmeticDef_2740 D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.combinatorics_graph_eq_lem_462 b
  rcases hc : D.val_fld_1856 a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.prop_fld_390 i)).ne'
    refine ⟨.inr j, (hD.prop_fld_188 _ _ (hD.prop_fld_1060 j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.prop_fld_188 a i hc]

section mem
variable (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

include hR in
theorem tensor_liouville_mem_lem_30 (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem abs_mem_lem_370 (j : D.J) : D.tensorLiouvilleDef_130 j ∈ R := convexHull_min (hR _) hc (hD.abs_mem_lem_370 j)

include hD hc hR in
theorem tensor_liouville_prop_of_abs_lem_2 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, tensorLiouvilleDef_128 D (fun j => t j) h ∈ R
  | .inl a => tensor_liouville_mem_lem_30 hR a
  | .inr j => hc.lineMap_mem (tensor_liouville_mem_lem_30 hR _) (abs_mem_lem_370 hD hc hR j) (t j).2

def tensorLiouvilleDef_28 (t : D.J → Set.Icc (0 : ℝ) 1) (h : CoreArithmeticStruct218 D) : R := ⟨tensorLiouvilleDef_128 D (fun j => t j) h, tensor_liouville_prop_of_abs_lem_2 hD hc hR t h⟩

def matrixLinearDef_792 (ψ : TensorLiouvilleExtNs R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) - integralDef_36 (D.IsAbsSumLePred12 (fun j => t j) b)

end mem

def sumDef_404 (D : ConvexMeasureNs2180 B) (t : D.J → ℝ) : ℝ := ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b))

def shift (D : ConvexMeasureNs2180 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (tensorLiouvilleDef_128 D t h) (tensorLiouvilleDef_128 D t' h)

theorem cont_le_lem_4 (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem cont_abs_eq_zero_lem_2 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem abs_eq_zero_lem_174 (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem abs_le_lem_1260 (t t' : D.J → ℝ) (b : B) :
    |integralDef_36 (D.IsAbsSumLePred12 t b) - integralDef_36 (D.IsAbsSumLePred12 t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (tensorLiouvilleDef_128 D t h) (tensorLiouvilleDef_128 D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (tensorLiouvilleDef_128 D t h) (tensorLiouvilleDef_128 D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [surj_lt_lem, surj_lt_lem, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨convex_measure_le_lem_110 _ _ (cont_le_lem_4 t t') fun v => h v,
    convex_measure_le_lem_110 _ _ (cont_le_lem_4 t t') fun v => dist_comm (tensorLiouvilleDef_128 D t v) _ ▸ h v⟩

theorem cont_eq_lem_250 (b : B) : Continuous fun t : D.J → ℝ => integralDef_36 (D.IsAbsSumLePred12 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => abs_le_lem_1260 t t' b) ?_
  simpa [abs_eq_zero_lem_174] using ((cont_abs_eq_zero_lem_2 t').tendsto t').const_mul Real.pi

theorem cont_sum_le_lem : Continuous (sumDef_404 D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (cont_eq_lem_250 b)

theorem convex_sum_le_lem (t : D.J → ℝ) : sumDef_404 D t ≤ ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) :=
  sum_le_sum fun b _ => sub_le_self _ (surj_lt_lem t b ▸ convex_measure_le_lem_3032 _)

variable (F : Flat) (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

theorem tensor_liouville_prop_lem_104 {ψ : TensorLiouvilleExtNs R B G} (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id) :
    ψ.SchemesCurvesNs66 (F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) id id := fun T y => hψ T y

theorem tensor_liouville_le_lem_180 (hγ : 0 < γ₀) {ψ : TensorLiouvilleExtNs R B G} (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ matrixLinearDef_792 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := surj_eq_lem_30 hD hγ b
  have : Nonempty {h // coreArithmeticDef_2740 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.tensor_liouville_le_lem_164 (tensor_liouville_prop_lem_104 F hψ) b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h
  rw [LogPlacedTensorCost.tensor_liouville_eq_lem_168, F.convex_measure_eq_lem_3028] at h1
  rw [matrixLinearDef_792, surj_lt_lem, sub_nonneg]
  exact h1

theorem tensor_liouville_le_lem_188 (hG : 0 < G) {ψ : TensorLiouvilleExtNs R B G} (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.sum_le_lem_890 hG (tensor_liouville_prop_lem_104 F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (coreArithmeticDef_2740 D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (tensorLiouvilleDef_128 D (fun j => t j) h) (tensorLiouvilleDef_128 D (fun j => t' j) h)).symm

theorem sum_le_lem_96 (hγ : 0 < γ₀) (hG : 0 < G) (T : ConvexMeasureNs1988 B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs R B G),
      ConvexMeasureNs1540 F (fun b => convexHull ℝ (D.IsAbsSumLePred12 (fun j => t j) b)) ψ → e₀ + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs R B G), ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id →
      e₀ - η + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, matrixLinearDef_792 hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := TensorLiouvilleExtNs.tendsto_eq_lem_416 hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have schemes_curves_eq_lem_3492 : ψ'.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => tensor_liouville_le_lem_180 F hD hc hR hγ (hψ n) (t n)
  have h_step_hyp_47216 : ∀ b, Tendsto (fun n => matrixLinearDef_792 hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (convex_sum_le_lem (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).tensor_liouville_le_lem_6 T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t' h) ≤
      integralDef_36 (D.IsAbsSumLePred12 (fun j => t' j) b) := fun b => by
    have h1 := ((h_step_hyp_47216 b).add (((cont_eq_lem_250 b).tendsto _).comp ht)).add
      (((cont_abs_eq_zero_lem_2 fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [abs_eq_zero_lem_174, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := tensor_liouville_le_lem_188 F hD hc hR hG (hψ n) (t n) t' b
    simp only [matrixLinearDef_792, Function.comp, sub_add_cancel]
    exact h2
  have hadm := tensor_liouville_eq_of_surj_lem F hG schemes_curves_eq_lem_3492 (surj_eq_lem_30 hD hγ) (tensorLiouvilleDef_28 hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg integralDef_36 (tensor_liouville_eq_lem_244 _ b).symm)
  have h_step_hyp_52066 : ∀ b, IsAbsLePred4 (coreArithmeticDef_2740 D) (Subtype.val ∘ tensorLiouvilleDef_28 hD hc hR t') b = D.IsAbsSumLePred12 (fun j => t' j) b :=
    tensor_liouville_eq_lem_244 _
  simp only [h_step_hyp_52066] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * sumDef_404 D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((cont_sum_le_lem.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
