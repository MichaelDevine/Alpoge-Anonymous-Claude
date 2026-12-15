import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def IsCoreArithmeticLePred472 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma matrix_linear_le_lem_1264 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) : U.convex_measure_eq_lem_7024 φ = ⨅ ε : Ioi (0 : ℝ), IsCoreArithmeticLePred472 U φ ε := rfl

omit [TopologicalSpace X] in
private lemma log_le_lem_1576 {m : ℕ} (U : MatrixLinearNs626 X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma matrix_linear_subset_lem_38 {m : ℕ} (U : MatrixLinearNs626 X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.matrix_linear_eventually_lem_2 φ ⊆ U.matrix_linear_eventually_lem_2 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma matrix_linear_prop_lem_1682 (l : CoreArithmeticNs134) {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) (c : ℝ) : U.ConvexMeasureAlgebraNs (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 m X U hU).2.2.2.2.2.2.1))

private lemma matrix_linear_le_lem_938 (l : CoreArithmeticNs134) {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hψ : U.ConvexMeasureAlgebraNs ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.matrix_linear_eventually_lem_2 φ) ≤ dim (U.matrix_linear_eventually_lem_2 ψ) := by
  have := ((l.val_fld_2340 m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (matrix_linear_subset_lem_38 U h))

private lemma core_arithmetic_le_lem_6084 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ IsCoreArithmeticLePred472 U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma matrix_linear_le_lem_1168 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hψ : U.ConvexMeasureAlgebraNs ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α))) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (ψ + ε' • U.α)))) :
    IsCoreArithmeticLePred472 U φ ε ≤ IsCoreArithmeticLePred472 U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.val_fld_2340 _ X U hU).2 _ (matrix_linear_prop_lem_1682 l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma matrix_linear_eq_lem_3794 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => IsCoreArithmeticLePred472 U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact core_arithmetic_le_lem_6084 U φ ε⟩

private lemma matrix_linear_le_lem_1906 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.convex_measure_eq_lem_7024 φ ≤ IsCoreArithmeticLePred472 U φ ε :=
  ciInf_le (matrix_linear_eq_lem_3794 U φ) ⟨ε, hε⟩

private lemma matrix_linear_le_lem_1110 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ IsCoreArithmeticLePred472 U φ ε) :
    a ≤ U.convex_measure_eq_lem_7024 φ :=
  le_ciInf fun ε => h ε ε.2

private lemma matrix_linear_le_lem_2340 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ψ : X → ℝ}
    (hψ : U.ConvexMeasureAlgebraNs ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.val_fld_2340 _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma matrix_linear_eq_lem_7060 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : IsCoreArithmeticLePred472 U (c • φ) ε = c ^ (n + 1) * IsCoreArithmeticLePred472 U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := matrix_linear_le_lem_2340 l U hU (matrix_linear_prop_lem_1682 l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have h_le_hyp_2026 : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : IsCoreArithmeticLePred472 U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) h_le_hyp_2026 (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 h_le_hyp_2026.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg h_le_hyp_2026.le hs.1))]
  unfold IsCoreArithmeticLePred472
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have h_eq_hyp_9734 : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, h_eq_hyp_9734]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma witt_subspace_eq_lem_2598 (l : CoreArithmeticNs134) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) {c : ℝ}
    (hc : 0 < c) : U.convex_measure_eq_lem_7024 (c • φ) = c ^ (n + 1) * U.convex_measure_eq_lem_7024 φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [matrix_linear_le_lem_1264, matrix_linear_le_lem_1264, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * IsCoreArithmeticLePred472 U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [matrix_linear_eq_lem_7060 l U hU hφ hc ε]
  rfl

private lemma tendsto_eq_lem_512 (U : MatrixLinearNs626 X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.convex_measure_eq_lem_7024 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.convex_measure_eq_lem_7024 φ)) := by
  have hshift : ∀ ε δ : ℝ, IsCoreArithmeticLePred472 U (φ + ε • U.α) δ = IsCoreArithmeticLePred472 U φ (ε + δ) := fun ε δ => by
    simp only [IsCoreArithmeticLePred472, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.convex_measure_eq_lem_7024 φ ≤ U.convex_measure_eq_lem_7024 (φ + ε • U.α) := fun ε hε =>
    matrix_linear_le_lem_1110 U _ fun δ hδ => (matrix_linear_le_lem_1906 U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [matrix_linear_le_lem_1264] at hb
  obtain ⟨⟨η, hη⟩, h_step_hyp_23556⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.convex_measure_eq_lem_7024 (φ + ε • U.α) ≤ IsCoreArithmeticLePred472 U (φ + ε • U.α) (η - ε) := matrix_linear_le_lem_1906 U _ (sub_pos.2 hε.2)
    _ = IsCoreArithmeticLePred472 U φ η := by rw [hshift, add_sub_cancel]
    _ < b := h_step_hyp_23556

private lemma matrix_linear_eq_lem_8074 {m : ℕ} (U : MatrixLinearNs626 X m) : U.AbelianHeightsNs8 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma matrix_linear_le_lem_2124 (l : CoreArithmeticNs134) (witt_subspace_le_lem_306 : IsMatrixLinearExistsPred442) (val_fld_2960 : IsMatrixLinearNeZeroPred8) (U : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) {φ β : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) (hβ : U.ConvexMeasureAlgebraNs β) (h_le_hyp_5088 : U.EffectiveForm β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (h_lt_hyp_1030 : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.matrix_linear_eventually_lem_2 (s • (φ + ε • U.α))) ≤ dim (U.matrix_linear_eventually_lem_2 (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, coeff_ne_zero_of_val_lem⟩ := h_le_hyp_5088
  have hS := hU.1
  have h_step_hyp_62428 : U.ConvexMeasureAlgebraNs ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := witt_subspace_le_lem_306 (n + 1) X U ((k : ℝ) • β) hS h_step_hyp_62428
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have h_norm_lt_hyp_12 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 h_lt_hyp_1030)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.ConvexMeasureAlgebraNs ψ := Submodule.smul_mem _ _ (matrix_linear_prop_lem_1682 l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) h_lt_hyp_660.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (val_fld_2960 (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (matrix_linear_eq_lem_8074 U) hψ h_step_hyp_62428 hh coeff_ne_zero_of_val_lem).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.ConvexMeasureAlgebraNs b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ h_lt_hyp_660] at hj1
    rw [div_lt_iff₀ h_lt_hyp_660] at hj2
    constructor
    · rw [le_div_iff₀ h_lt_hyp_660]; nlinarith
    · rw [div_le_iff₀ h_lt_hyp_660]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (matrix_linear_prop_lem_1682 l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (matrix_linear_le_lem_938 l U hS h_eq_hyp_1204 fun x => ?_))
  have hα := log_le_lem_1576 U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma matrix_linear_le_lem_1290 (l : CoreArithmeticNs134) (witt_subspace_le_lem_306 : IsMatrixLinearExistsPred442) (val_fld_2960 : IsMatrixLinearNeZeroPred8) (U : MatrixLinearNs626 X (n + 1))
    (hU : U.IsMatrixLinearEqPred1430) {φ β : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) (hβ : U.ConvexMeasureAlgebraNs β) (h_le_hyp_5088 : U.EffectiveForm β) {t : ℝ} (ht : 0 ≤ t) :
    U.convex_measure_eq_lem_7024 φ ≤ U.convex_measure_eq_lem_7024 (φ + t • β) := by
  refine matrix_linear_le_lem_1110 U _ fun η hη => (matrix_linear_le_lem_1906 U φ (half_pos hη)).trans ?_
  exact matrix_linear_le_lem_1168 l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (matrix_linear_le_lem_2124 l witt_subspace_le_lem_306 val_fld_2960 U hU hφ hβ h_le_hyp_5088 ht (half_lt_self hη))

private lemma compact_norm_abs_eq_zero_lem_2 {m : ℕ} (U : MatrixLinearNs626 X m) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) : U.ComplexAnalyticNs154 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma matrix_linear_eq_lem_2810 {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMatrixLinearEqPred1430) {B : X → ℝ} (hB : U.MatrixLinearNs220 B) : U.EffectiveForm B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [cont_measurable_norm_eq_lem, matrixNormSumDef, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨compact_norm_abs_eq_zero_lem_2 U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma core_arithmetic_eq_lem_10510 {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMatrixLinearEqPred1430) {φ : X → ℝ} (h : U.Le 0 φ) : U.EffectiveForm φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨compact_norm_abs_eq_zero_lem_2 U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma finrank_submodule_exists_lem_2 {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma matrix_linear_prop_lem_946 (val_fld_4584 : IsMatrixLinearFrequentlyPred4) (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) (core_arithmetic_eq_lem_15176 : 0 < U.convex_measure_eq_lem_7024 φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveForm (φ + ε • U.α) := by
  obtain ⟨k, hk, schemes_curves_mem_lem_272⟩ := (((val_fld_4584 n X U φ (U.convex_measure_eq_lem_7024 φ / 2) hU hφ).2 (half_lt_self core_arithmetic_eq_lem_15176) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := finrank_submodule_exists_lem_2 fun h0 => by
    rw [h0] at hk
    have : 0 < U.convex_measure_eq_lem_7024 φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos core_arithmetic_eq_lem_15176) (pow_pos (by exact_mod_cast schemes_curves_mem_lem_272) _)
    simp at hk
    linarith
  exact ⟨k, schemes_curves_mem_lem_272, f, hf, core_arithmetic_eq_zero_lem_46⟩

private lemma matrix_linear_prop_lem_2410 (l : CoreArithmeticNs134) (witt_subspace_le_lem_306 : IsMatrixLinearExistsPred442) {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) {c : ℝ} (hc : 0 < c) (he : U.EffectiveForm φ) {ε : ℝ} (hε : 0 < ε) : U.EffectiveForm (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨h_step_hyp_59684, hz, C, hC⟩, h0⟩ := he
  have hα : U.ConvexMeasureAlgebraNs U.α := Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 m X U hU).2.2.2.2.2.2.1
  have hχ : U.ConvexMeasureAlgebraNs ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := witt_subspace_le_lem_306 m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_hyp_14054 : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.ConvexMeasureAlgebraNs ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have h_step_hyp_2088 : U.ConvexMeasureAlgebraNs (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have zmodDef_48 : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.core_arithmetic_eq_lem_244 (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (h_step_hyp_59684 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [zmodDef_48, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := log_le_lem_1576 U y
        nlinarith
  have hfin := ((l.val_fld_2340 m X U hU).2 _ h_step_hyp_2088).2.1
  have hpos : 0 < dim (U.core_arithmetic_eq_lem_244 (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := finrank_submodule_exists_lem_2
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.core_arithmetic_eq_lem_244 (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, core_arithmetic_eq_zero_lem_46⟩
  simpa [ψ] using hf

private lemma artin_galois_prop_lem_2146 (l : CoreArithmeticNs134) {m : ℕ} (U : MatrixLinearNs626 X m) (hU : U.IsMatrixLinearEqPred1430) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) :
    ∃ c : ℕ, U.EffectiveForm ((c : ℝ) • U.α - φ) := by
  have absDef_164 := l.matrix_linear_prop_of_norm_lem_16 m X U hU.1
  obtain ⟨a, C, hC⟩ := (absDef_164.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have h_step_hyp_59684 : U.ComplexAnalyticNs154 fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((absDef_164.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨compact_norm_abs_eq_zero_lem_2 U h_step_hyp_59684, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem matrix_linear_eq_lem_6122 : IsMatrixLinearEqPred486 := by
  intro l witt_subspace_le_lem_306 val_fld_2960 val_fld_4584 n X _ U φ hU hφ
  exact ⟨matrix_linear_le_lem_1110 U φ fun ε hε => core_arithmetic_le_lem_6084 U φ ε, fun c hc => witt_subspace_eq_lem_2598 l U hU.1 hφ hc,
    tendsto_eq_lem_512 U φ, fun β hβ h_le_hyp_5088 t ht => matrix_linear_le_lem_1290 l witt_subspace_le_lem_306 val_fld_2960 U hU hφ hβ h_le_hyp_5088 ht,
    fun B hB => matrix_linear_eq_lem_2810 U hU hB, core_arithmetic_eq_lem_10510 U hU, fun core_arithmetic_eq_lem_15176 ε hε => matrix_linear_prop_lem_946 val_fld_4584 U hU.1 hφ core_arithmetic_eq_lem_15176 hε,
    fun c hc he ε hε => matrix_linear_prop_lem_2410 l witt_subspace_le_lem_306 U hU.1 hφ hc he hε, artin_galois_prop_lem_2146 l U hU hφ⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs56
