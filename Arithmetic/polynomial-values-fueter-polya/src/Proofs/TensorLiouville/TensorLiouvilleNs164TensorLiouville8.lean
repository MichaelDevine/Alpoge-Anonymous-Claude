module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExists
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplit
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLt
public import Proofs.CoreArithmetic.TensorLiouvilleNs164CoreArithmeticNs3032

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} {j : ℕ} {E E' : Finset ℝ}

private theorem tensor_liouville_prop_lem_8 (h : CombinatoricsGraphNs1042 x E) (h' : CombinatoricsGraphNs1042 x E') {e : ℝ} (he : e ∉ E') :
    CombinatoricsGraphNs1042 x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu coeff_ne_zero_of_val_lem => H u (mem_erase.2 ⟨coeff_ne_zero_of_val_lem, hu⟩)
  by_cases core_arithmetic_prop_lem_2620 : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ core_arithmetic_prop_lem_2620 else hE u hu hu'
  obtain ⟨artin_galois_eq_lem_7136, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using core_arithmetic_prop_lem_2620
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 matrix_linear_eq_zero_lem_1192).2
  have h_le_hyp_7540 : e' ≤ t := artin_galois_exists_of_submodule_matrix_lem t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs artin_galois_eq_lem_7136 fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le artin_galois_eq_lem_7136) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => artin_galois_exists_of_submodule_matrix_lem u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (artin_galois_eq_lem_7136.trans hee'.le)) h_le_hyp_7540 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (artin_galois_eq_lem_7136.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem tensor_liouville_mem_lem_36 (E : Finset ℝ) (h : CombinatoricsGraphNs1042 x E) :
    CombinatoricsGraphNs1042 x (E.filter fun e => ∀ E', CombinatoricsGraphNs1042 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases core_arithmetic_eq_lem_7230 : ∀ e ∈ E, ∀ E', CombinatoricsGraphNs1042 x E' → e ∈ E'
    · rwa [filter_true_of_mem core_arithmetic_eq_lem_7230]
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨e, heE, E', h_exp_le_hyp_114, he⟩ := core_arithmetic_eq_lem_7230
    have := ih (E.erase e) (erase_ssubset heE) (tensor_liouville_prop_lem_8 h h_exp_le_hyp_114 he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' h_exp_le_hyp_114)

theorem tensor_liouville_exists_lem_32 (h : CombinatoricsGraphNs1042 x E) : CombinatoricsGraphNs1042 x (matrix_linear_exists_lem_284 x) := by
  have h' : ∃ E, CombinatoricsGraphNs1042 x E := ⟨E, h⟩
  rw [matrix_linear_exists_lem_284, dite_eq_left h']
  exact tensor_liouville_mem_lem_36 _ h'.choose_spec

theorem tensor_liouville_subset_lem (hx : x.CombinatoricsGraphNs34) : CombinatoricsGraphNs1042 x (matrix_linear_exists_lem_284 x) := tensor_liouville_exists_lem_32 (combinatorics_graph_exists_lem_278 hx).choose_spec

theorem tensor_liouville_lt_lem_16 (h : CombinatoricsGraphNs1042 x E) : matrix_linear_exists_lem_284 x ⊆ E := by
  classical
  intro e he
  rw [matrix_linear_exists_lem_284, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem tensor_liouville_exists_lem_6 {e : ℝ} (he : e ∈ matrix_linear_exists_lem_284 x) : 0 < e := by
  by_cases h : ∃ E, CombinatoricsGraphNs1042 x E
  · exact (tensor_liouville_exists_lem_32 h.choose_spec).1 e he
  · simp [matrix_linear_exists_lem_284, dite_eq_right h] at he

theorem tensor_liouville_eq_lem_770 {t : ℝ} (ht : 0 < t) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 matrixDef_658) t = ⊤ := by
  simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F, ht.not_ge]

theorem tensor_liouville_eq_zero_lem_56 : matrix_linear_exists_lem_284 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = ∅ :=
  subset_empty.1 (tensor_liouville_lt_lem_16 ⟨by simp, fun _ _ hs hst _ => by rw [tensor_liouville_eq_lem_770 hs, tensor_liouville_eq_lem_770 (hs.trans_le hst)]⟩)

theorem tensor_liouville_eq_zero_lem_76 : integralDef_22 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 I j = 0 := by
  rw [integralDef_22, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [tensor_liouville_eq_lem_770 ht, combinatorics_graph_eq_zero_lem_554]]
  simp

private theorem tensor_liouville_prop_lem_44 (h : CombinatoricsGraphNs1042 x E) {y : ℝ} (hy : 0 < y) :
    CombinatoricsGraphNs1042 (x.tensorLiouvilleDef_6 y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem tensor_liouville_iff_lem_26 (hx : x.CombinatoricsGraphNs34) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y) ↔ e ∈ matrix_linear_exists_lem_284 x := by
  have h₁ := tensor_liouville_prop_lem_44 (tensor_liouville_subset_lem hx) hy
  have h₂ := tensor_liouville_prop_lem_44 (tensor_liouville_exists_lem_32 h₁) (inv_pos.2 hy)
  have hx' : (x.tensorLiouvilleDef_6 y).tensorLiouvilleDef_6 y⁻¹ = x := funext fun t => by
    rw [ConvexMeasureNs406.tensorLiouvilleDef_6, ConvexMeasureNs406.tensorLiouvilleDef_6, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', matrix_linear_eq_zero_lem_1192, h'⟩ := mem_image.1 (tensor_liouville_lt_lem_16 h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ matrix_linear_eq_zero_lem_1192
  · obtain ⟨e', matrix_linear_eq_zero_lem_1192, rfl⟩ := mem_image.1 (tensor_liouville_lt_lem_16 h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem tensor_liouville_eq_lem_790 {y : ℝ} (hy : 0 < y) : integralDef_22 (x.tensorLiouvilleDef_6 y) I j = y * integralDef_22 x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logDef_70 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [integralDef_22, ConvexMeasureNs406.tensorLiouvilleDef_6, div_eq_mul_inv _ y, h]
  ring

theorem tensor_liouville_exists_lem_56 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem sqrt_lt_lem_10 (j : ℕ) : 0 < absDef_16 j := by unfold absDef_16; positivity

theorem tendsto_eq_lem_562 (j : ℕ) : absDef_16 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_eq_lem_576 : Tendsto (fun j : ℕ => absDef_16 j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := sqrt_lt_lem_10 j; positivity),
    ← sq, mul_pow, tendsto_eq_lem_562]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_eq_lem_606 : Tendsto absDef_16 atTop (𝓝 0) :=
  squeeze_zero (fun j => (sqrt_lt_lem_10 j).le)
    (fun j => le_mul_of_one_le_right (sqrt_lt_lem_10 j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_eq_lem_576

theorem disjoint_abs_exists_lem {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem abs_le_of_disjoint_lem_2 (hd : Disjoint I I') (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤ C * (absDef_16 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := combinatorics_graph_le_of_disjoint_lem_2 I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ matrix_linear_exists_lem_284 x ∪ matrix_linear_exists_lem_284 x' ∪ matrix_linear_exists_lem_284 (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact tensor_liouville_exists_lem_6 he
  obtain ⟨n, e, he, h0, h_le_hyp_11748⟩ := tensor_liouville_exists_lem_56 hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [combinatorics_graph_prop_of_sum_lem_8 hp e he h0 (h_le_hyp_11748 ▸ (tensor_liouville_subset_lem hp).mono subset_union_right hE),
    combinatorics_graph_prop_of_sum_lem_8 hx.1.1 e he h0 (h_le_hyp_11748 ▸ (tensor_liouville_subset_lem hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    combinatorics_graph_prop_of_sum_lem_8 hx'.1.1 e he h0
      (h_le_hyp_11748 ▸ (tensor_liouville_subset_lem hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (sqrt_lt_lem_10 j))]
  calc _ ≤ absDef_16 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (sqrt_lt_lem_10 j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have core_arithmetic_exists_lem_630 : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg core_arithmetic_exists_lem_630, disjoint_abs_exists_lem hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_630
    _ = _ := by rw [← sum_mul]; ring

theorem tensor_liouville_eq_lem_450 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    CoreArithmeticNs3032 (tensorLiouvilleDef_180 I j x E) fun ω => Option.rec ω fun e => ω.convexMeasureDef_462 (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem euclid_sqrt_norm_le_lem_2 (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlaneR2)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem tendsto_abs_le_lem_6 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (tensorLiouvilleDef_180 I j x E).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (sqrt_lt_lem_10 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (sqrt_lt_lem_10 j).le)
  · refine (euclid_sqrt_norm_le_lem_2 _).trans_le ?_
    rw [abs_mul, abs_of_pos (sqrt_lt_lem_10 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (sqrt_lt_lem_10 j).le

theorem tendsto_eq_lem_620 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) :
    Tendsto (fun j => (tensorLiouvilleDef_174 I j x).sum_mem_of_ideal_lem_10) atTop (𝓝 0) := by
  have h := tendsto_eq_lem_606.const_mul (∑ e ∈ matrix_linear_exists_lem_284 x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => TensorLiouvilleTellNs.norm_le_lem_1004 _) (fun j => tendsto_abs_le_lem_6 (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem tensor_liouville_prop_lem_192 {e : TensorLiouvilleTellNs (CMFieldProperties I j)} {ψ} (he : CoreArithmeticNs3032 e ψ) (hd : ∀ l, e.d l = 0) (hw : e.polynomial_rings_lt_lem_158 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.WittSubspaceSystemNs :=
  ⟨core_arithmetic_prop_lem_2426 he (CoreArithmeticNs3032.polynomialRingsDef_20 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.polynomialRingsDef_20 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem abs_eq_lem_546 : (tensorLiouvilleDef_174 I j ConvexMeasureNs406.mvpoly_poly_eq_lem_20).WittSubspaceSystemNs := by
  refine tensor_liouville_prop_lem_192 (tensor_liouville_eq_lem_450 _ _ _ _) ?_ (neg_eq_zero.2 tensor_liouville_eq_zero_lem_76) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [tensor_liouville_eq_zero_lem_56] at he

theorem tensor_liouville_eq_lem_604 : (tensorLiouvilleDef_174 I j x).matrix_lt_lem.Eqv (tensorLiouvilleDef_174 I j x) := by
  have hd : ∀ l, (tensorLiouvilleDef_174 I j x).matrix_lt_lem.d l = (tensorLiouvilleDef_174 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [TensorLiouvilleTellNs.matrix_lt_lem, tensorLiouvilleDef_174, tensorLiouvilleDef_180, coreArithmeticDef_1164]
  exact ⟨core_arithmetic_prop_lem_2426 (tensor_liouville_eq_lem_450 _ _ _ _).matrix_lt_lem (tensor_liouville_eq_lem_450 _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    core_arithmetic_prop_lem_2426 (tensor_liouville_eq_lem_450 _ _ _ _) (tensor_liouville_eq_lem_450 _ _ _ _).matrix_lt_lem (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem abs_eq_lem_1264 (hx : x.CombinatoricsGraphNs34) {y : ℝ} (hy : 0 ≤ y) : (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y)).Eqv ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 0).WittSubspaceSystemNs :=
      tensor_liouville_prop_lem_192 ((tensor_liouville_eq_lem_450 _ _ _ _).tensorLiouvilleDef_6 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [IsCombinatoricsGraphLePred62, ite_eq_left le_rfl]
    exact ⟨abs_eq_lem_546.1.trans h.2, h.1.trans abs_eq_lem_546.2⟩
  rw [IsCombinatoricsGraphLePred62, ite_eq_right hy.not_ge]
  have hw : (tensorLiouvilleDef_174 I j (x.tensorLiouvilleDef_6 y)).polynomial_rings_lt_lem_158 = ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y).polynomial_rings_lt_lem_158 :=
    (congrArg Neg.neg (tensor_liouville_eq_lem_790 hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : matrix_linear_exists_lem_284 x) (e' : matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y)), y * e = e' →
      ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y).d (some e) = (tensorLiouvilleDef_174 I j (x.tensorLiouvilleDef_6 y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [TensorLiouvilleTellNs.tensorLiouvilleDef_6, tensorLiouvilleDef_174, tensorLiouvilleDef_180, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.tensorLiouvilleDef_6 y e' = x e := fun e e' h => by
    rw [← h, ConvexMeasureNs406.tensorLiouvilleDef_6, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y).d none = 0 := smul_zero y
  have down : ∀ e' : matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y), ∃ e : matrix_linear_exists_lem_284 x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (tensor_liouville_iff_lem_26 hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨core_arithmetic_prop_lem_2426 (tensor_liouville_eq_lem_450 _ _ _ _) ((tensor_liouville_eq_lem_450 _ _ _ _).tensorLiouvilleDef_6 y) ?_ ?_ hw.le,
    core_arithmetic_prop_lem_2426 ((tensor_liouville_eq_lem_450 _ _ _ _).tensorLiouvilleDef_6 y) (tensor_liouville_eq_lem_450 _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.convexMeasureDef_462 (x.tensorLiouvilleDef_6 y e') = ω'.convexMeasureDef_462 (x.tensorLiouvilleDef_6 y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (tensor_liouville_iff_lem_26 hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.convexMeasureDef_462 (x e) = ω'.convexMeasureDef_462 (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (tensor_liouville_iff_lem_26 hx hy).2 e.2⟩) (hd _ _ rfl).symm

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
