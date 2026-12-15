module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville92Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLePart4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : ConvexMeasureNs2180 B} {ε γ₀ G : ℝ} {R : Set EuclideanPlaneR2}

def tensorLiouvilleDef_128 (D : ConvexMeasureNs2180 B) (t : D.J → ℝ) : CoreArithmeticStruct218 D → EuclideanPlaneR2 :=
  Sum.elim (fun a => D.pos a) fun j => D.mvpolyPolyDerivDef_50 j (t j)

theorem tensor_liouville_eq_lem_244 (t : D.J → ℝ) (b : B) : IsAbsLePred4 (coreArithmeticDef_2740 D) (tensorLiouvilleDef_128 D t) b = D.IsAbsSumLePred12 t b := by
  ext x
  simp [IsAbsLePred4, tensorLiouvilleDef_128, coreArithmeticDef_2740, ConvexMeasureNs2180.IsAbsSumLePred12, ConvexMeasureNs2180.convexMeasureDef_774, Sum.exists, and_assoc]

theorem surj_lt_lem (t : D.J → ℝ) (b : B) :
    integralDef_36 (D.IsAbsSumLePred12 t b) = Flat.PolynomialRingsNs1990 fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_128 D t h := by
  rw [convex_measure_eq_lem_5086, ← tensor_liouville_eq_lem_244, IsAbsLePred4, Set.image_eq_range]
  rfl

theorem surj_eq_lem_30 (hD : D.CoreArithmeticNs3170 ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (coreArithmeticDef_2740 D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.combinatorics_graph_eq_lem_462 b
  cases h : D.val_fld_1856 a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.prop_fld_390 i)).ne'
    exact ⟨.inr j, (hD.prop_fld_188 _ _ (hD.prop_fld_1060 j)).trans (by
      rw [hD.prop_fld_188 _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

include hR in
theorem tensor_liouville_mem_lem_30 (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem abs_mem_lem_370 (j : D.J) : D.tensorLiouvilleDef_130 j ∈ R :=
  convexHull_min (hR _) hc (hD.abs_mem_lem_370 j)

include hD hc hR in
theorem tensor_liouville_prop_of_abs_lem_2 (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, tensorLiouvilleDef_128 D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact tensor_liouville_mem_lem_30 hR a
  · exact hc.lineMap_mem (tensor_liouville_mem_lem_30 hR _) (abs_mem_lem_370 hD hc hR j) (t j).2

def tensorLiouvilleDef_28 (t : D.J → Set.Icc (0 : ℝ) 1) (h : CoreArithmeticStruct218 D) : R :=
  ⟨tensorLiouvilleDef_128 D (fun j => t j) h, tensor_liouville_prop_of_abs_lem_2 hD hc hR t h⟩

def matrixLinearDef_792 (ψ : TensorLiouvilleExtNs R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) - integralDef_36 (D.IsAbsSumLePred12 (fun j => t j) b)

end mem

def sumDef_404 (D : ConvexMeasureNs2180 B) (t : D.J → ℝ) : ℝ := ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b))

def shift (D : ConvexMeasureNs2180 B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (tensorLiouvilleDef_128 D t h) (tensorLiouvilleDef_128 D t' h)

theorem cont_abs_eq_zero_lem_2 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem abs_le_lem_1260 (t t' : D.J → ℝ) (b : B) :
    |integralDef_36 (D.IsAbsSumLePred12 t b) - integralDef_36 (D.IsAbsSumLePred12 t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (tensorLiouvilleDef_128 D t h) (tensorLiouvilleDef_128 D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [surj_lt_lem, surj_lt_lem, abs_sub_le_iff]
  constructor
  · linarith [convex_measure_le_lem_110 _ _ h0 fun h : {h // coreArithmeticDef_2740 D h = b} => hle h.1]
  · linarith [convex_measure_le_lem_110 _ _ h0 fun h : {h // coreArithmeticDef_2740 D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem cont_eq_lem_250 (b : B) : Continuous fun t : D.J → ℝ => integralDef_36 (D.IsAbsSumLePred12 t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => abs_le_lem_1260 t t' b) ?_
  simpa [shift] using ((cont_abs_eq_zero_lem_2 (D := D) t').tendsto t').const_mul Real.pi

theorem cont_sum_le_lem : Continuous (sumDef_404 D) := by
  unfold sumDef_404
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (cont_eq_lem_250 b)

theorem convex_sum_le_lem (t : D.J → ℝ) : sumDef_404 D t ≤ ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) := by
  unfold sumDef_404
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [surj_lt_lem]; exact convex_measure_le_lem_3032 _)

variable (F : Flat) (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

theorem tensor_liouville_le_lem_180 (hγ : 0 < γ₀) {ψ : TensorLiouvilleExtNs R B G} (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ matrixLinearDef_792 hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := surj_eq_lem_30 hD hγ b
  have : Nonempty {h // coreArithmeticDef_2740 D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.tensor_liouville_le_lem_164 (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h)
  rw [LogPlacedTensorCost.tensor_liouville_eq_lem_168, Flat.convex_measure_eq_lem_3028] at h1
  rw [matrixLinearDef_792, surj_lt_lem]
  exact sub_nonneg.2 h1

theorem tensor_liouville_le_lem_188 (hG : 0 < G) {ψ : TensorLiouvilleExtNs R B G} (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.sum_le_lem_890 hG (F := F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) (fun h => tensorLiouvilleDef_28 hD hc hR t' h)
  simp only [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => coreArithmeticDef_2740 D h = b)
    (by simp) fun h => dist (tensorLiouvilleDef_128 D (fun j => t j) h) (tensorLiouvilleDef_128 D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem sum_le_lem_96 (hγ : 0 < γ₀) (hG : 0 < G) (T : ConvexMeasureNs1988 B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs R B G),
      ConvexMeasureNs1540 F (fun b => convexHull ℝ (D.IsAbsSumLePred12 (fun j => t j) b)) ψ →
        e₀ + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs R B G),
      ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id →
        e₀ - η + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, matrixLinearDef_792 hD hc hR ψ t b := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  choose core_arithmetic_eq_lem_17954 h_step_hyp_50902 hψs hlt using coeff_ne_zero_of_val_lem
  set C := e₀ + κ * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) with h_step_hyp_33144
  have h_step_hyp_41356 n : 0 ≤ ∑ b, matrixLinearDef_792 hD hc hR (h_step_hyp_50902 n) (core_arithmetic_eq_lem_17954 n) b :=
    sum_nonneg fun b _ => tensor_liouville_le_lem_180 F hD hc hR hγ (hψs n) (core_arithmetic_eq_lem_17954 n) b
  have supp_coeff_le_of_mvpoly_poly_lem_80 (n : ℕ) : (n : ℝ) * ∑ b, matrixLinearDef_792 hD hc hR (h_step_hyp_50902 n) (core_arithmetic_eq_lem_17954 n) b < C := by
    linarith [hlt n, (h_step_hyp_50902 n).tensor_liouville_le_lem_6 T y, h_step_hyp_33144,
      mul_le_mul_of_nonneg_left (convex_sum_le_lem (D := D) fun j => (core_arithmetic_eq_lem_17954 n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := TensorLiouvilleExtNs.tendsto_eq_lem_416 hG 𝒰 h_step_hyp_50902
  obtain ⟨t', -, primeSpectrumIdealPrimeDef⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map core_arithmetic_eq_lem_17954 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (core_arithmetic_eq_lem_17954 n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp primeSpectrumIdealPrimeDef
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have artin_galois_le_lem_2990 b : IsAbsLePred4 (coreArithmeticDef_2740 D) (Subtype.val ∘ tensorLiouvilleDef_28 hD hc hR t') b = D.IsAbsSumLePred12 (fun j => t' j) b :=
    tensor_liouville_eq_lem_244 _ b
  have hadm := tensor_liouville_eq_of_surj_lem F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (surj_eq_lem_30 hD hγ)
    (tensorLiouvilleDef_28 hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (h_step_hyp_50902 n).I b fun a : {a // coreArithmeticDef_2740 D a = b} => tensorLiouvilleDef_28 hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // coreArithmeticDef_2740 D a = b} => tensorLiouvilleDef_28 hD hc hR t' a)) :=
      (hlim (ConvexMeasureNs1988.IsCoreArithmeticNePred26 b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((cont_eq_lem_250 b).tendsto _).comp hts')).add
      (((cont_abs_eq_zero_lem_2 (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← artin_galois_le_lem_2990] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => tensor_liouville_le_lem_180 F hD hc hR hγ (hψs n) (core_arithmetic_eq_lem_17954 n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (supp_coeff_le_of_mvpoly_poly_lem_80 n).le)
    rw [matrixLinearDef_792] at h2
    dsimp only [Function.comp_apply]
    linarith [tensor_liouville_le_lem_188 F hD hc hR hG (hψs n) (core_arithmetic_eq_lem_17954 n) t' b]
  simp only [artin_galois_le_lem_2990] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((cont_sum_le_lem.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (h_step_hyp_41356 n)]
  linarith [h t' ψ' hadm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
