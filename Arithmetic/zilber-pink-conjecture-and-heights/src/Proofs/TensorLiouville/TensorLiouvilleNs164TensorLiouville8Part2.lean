module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiMatrixLinearExistsPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiSplitPart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLtPart2
public import Proofs.CoreArithmetic.TensorLiouvilleNs164CoreArithmeticNs3032Part2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164

variable {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} {j : ℕ} {E E' : Finset ℝ}

private theorem tensor_liouville_prop_lem_8 (h : CombinatoricsGraphNs1042 x E) (h' : CombinatoricsGraphNs1042 x E') {e : ℝ} (he : e ∉ E') :
    CombinatoricsGraphNs1042 x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, artin_galois_exists_of_submodule_matrix_lem⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨h_step_hyp_50666, hee'⟩ := mem_filter.1 matrix_linear_eq_zero_lem_1192
  have h_le_hyp_7540 : e' ≤ t := artin_galois_exists_of_submodule_matrix_lem t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (artin_galois_exists_of_submodule_matrix_lem f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) h_le_hyp_7540 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun matrix_eq_lem_1888 => matrix_eq_lem_1888.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem tensor_liouville_mem_lem_36 (E : Finset ℝ) (h : CombinatoricsGraphNs1042 x E) :
    CombinatoricsGraphNs1042 x (E.filter fun e => ∀ E', CombinatoricsGraphNs1042 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases core_arithmetic_eq_lem_7230 : ∀ e ∈ E, ∀ E', CombinatoricsGraphNs1042 x E' → e ∈ E'
    · rwa [filter_true_of_mem core_arithmetic_eq_lem_7230]
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨e, heE, E', h_exp_le_hyp_114, he⟩ := core_arithmetic_eq_lem_7230
    have := ih _ (erase_ssubset heE) (tensor_liouville_prop_lem_8 h h_exp_le_hyp_114 he)
    have coeff_ne_zero_of_val_lem : e ∉ E.filter fun e => ∀ E', CombinatoricsGraphNs1042 x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' h_exp_le_hyp_114)
    rwa [filter_erase, erase_eq_of_notMem coeff_ne_zero_of_val_lem] at this

theorem tensor_liouville_exists_lem_32 (h : CombinatoricsGraphNs1042 x E) : CombinatoricsGraphNs1042 x (matrix_linear_exists_lem_284 x) := by
  have hex : ∃ E, CombinatoricsGraphNs1042 x E := ⟨E, h⟩
  rw [matrix_linear_exists_lem_284, dite_eq_left_of_eq_true (eq_true hex)]
  exact tensor_liouville_mem_lem_36 _ hex.choose_spec

theorem tensor_liouville_subset_lem (hx : x.CombinatoricsGraphNs34) : CombinatoricsGraphNs1042 x (matrix_linear_exists_lem_284 x) :=
  tensor_liouville_exists_lem_32 (combinatorics_graph_exists_lem_278 hx).choose_spec

open Classical in
theorem tensor_liouville_lt_lem_16 (h : CombinatoricsGraphNs1042 x E) : matrix_linear_exists_lem_284 x ⊆ E := by
  intro e he
  rw [matrix_linear_exists_lem_284, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem tensor_liouville_exists_lem_6 {e : ℝ} (he : e ∈ matrix_linear_exists_lem_284 x) : 0 < e := by
  rw [matrix_linear_exists_lem_284] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem tensor_liouville_eq_lem_770 {t : ℝ} (ht : 0 < t) : (ConvexMeasureNs406.mvpoly_poly_eq_lem_20 : ConvexMeasureNs406 matrixDef_658) t = ⊤ := by
  simp [ConvexMeasureNs406.mvpoly_poly_eq_lem_20, ConvexMeasureNs406.F, not_le.2 ht]

theorem tensor_liouville_eq_zero_lem_56 : matrix_linear_exists_lem_284 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = ∅ :=
  subset_empty.1 <| tensor_liouville_lt_lem_16 ⟨by simp, fun s t hs hst _ => by
    rw [tensor_liouville_eq_lem_770 hs, tensor_liouville_eq_lem_770 (hs.trans_le hst)]⟩

theorem tensor_liouville_eq_zero_lem_76 : integralDef_22 ConvexMeasureNs406.mvpoly_poly_eq_lem_20 I j = 0 := by
  rw [integralDef_22, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [tensor_liouville_eq_lem_770 ht, combinatorics_graph_eq_zero_lem_554]]
  simp

private theorem tensor_liouville_prop_lem_44 (h : CombinatoricsGraphNs1042 x E) {y : ℝ} (hy : 0 < y) :
    CombinatoricsGraphNs1042 (x.tensorLiouvilleDef_6 y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem tensor_liouville_iff_lem_26 (hx : x.CombinatoricsGraphNs34) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y) ↔ e ∈ matrix_linear_exists_lem_284 x := by
  have hb := tensor_liouville_prop_lem_44 (tensor_liouville_subset_lem hx) hy
  have h_step_hyp_16948 : (x.tensorLiouvilleDef_6 y).tensorLiouvilleDef_6 y⁻¹ = x := by
    funext t
    simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (tensor_liouville_lt_lem_16 hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := tensor_liouville_prop_lem_44 (tensor_liouville_exists_lem_32 hb) (inv_pos.2 hy)
    rw [h_step_hyp_16948] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (tensor_liouville_lt_lem_16 hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem tensor_liouville_eq_lem_790 {y : ℝ} (hy : 0 < y) : integralDef_22 (x.tensorLiouvilleDef_6 y) I j = y * integralDef_22 x I j := by
  have := integral_comp_mul_right_Ioi (fun t => logDef_70 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [integralDef_22, ConvexMeasureNs406.tensorLiouvilleDef_6, div_eq_mul_inv, this]
  ring

theorem tensor_liouville_exists_lem_56 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem sqrt_lt_lem_10 (j : ℕ) : 0 < absDef_16 j := Real.sqrt_pos.2 (by positivity)

theorem tendsto_eq_lem_562 (j : ℕ) : absDef_16 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_eq_lem_576 : Tendsto (fun j : ℕ => absDef_16 j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := sqrt_lt_lem_10 j; positivity), mul_pow, tendsto_eq_lem_562]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendsto_eq_lem_606 : Tendsto absDef_16 atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_eq_lem_576
    (fun j => (sqrt_lt_lem_10 j).le) fun j => le_mul_of_one_le_right (sqrt_lt_lem_10 j).le (by simp)

theorem disjoint_abs_exists_lem {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [ConvexMeasureNs406.add, not_le.2 ht]

theorem abs_le_of_disjoint_lem_2 (hd : Disjoint I I') (hx : CombinatoricsGraphNs406 I x) (hx' : CombinatoricsGraphNs406 I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |integralDef_22 (x.add x') (I ∪ I') j - (integralDef_22 x I j + integralDef_22 x' I' j)| ≤
      C * (absDef_16 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := combinatorics_graph_le_of_disjoint_lem_2 I I' hd
  have hp : (x.add x').CombinatoricsGraphNs34 := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ matrix_linear_exists_lem_284 x ∪ matrix_linear_exists_lem_284 x' ∪ matrix_linear_exists_lem_284 (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact tensor_liouville_exists_lem_6 h
  obtain ⟨n, e, hmono, h0, h_step_hyp_6472⟩ := tensor_liouville_exists_lem_56 hpos
  have hb : ∀ z : ConvexMeasureNs406 matrixDef_658, z.CombinatoricsGraphNs34 → matrix_linear_exists_lem_284 z ⊆ matrix_linear_exists_lem_284 x ∪ matrix_linear_exists_lem_284 x' ∪ matrix_linear_exists_lem_284 (x.add x') →
      CombinatoricsGraphNs1042 z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    h_step_hyp_6472 ▸ (tensor_liouville_subset_lem hz).mono hs hpos
  have hxp : x.CombinatoricsGraphNs34 := ⟨I, hx.2⟩
  have h_step_hyp_49590 : x'.CombinatoricsGraphNs34 := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [combinatorics_graph_prop_of_sum_lem_8 hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    combinatorics_graph_prop_of_sum_lem_8 hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    combinatorics_graph_prop_of_sum_lem_8 h_step_hyp_49590 e hmono h0 (hb _ h_step_hyp_49590 (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := sqrt_lt_lem_10 j; positivity)]
  have core_arithmetic_exists_lem_630 : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := sqrt_lt_lem_10 j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (core_arithmetic_exists_lem_630 α), disjoint_abs_exists_lem he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (core_arithmetic_exists_lem_630 α)

theorem tensor_liouville_eq_lem_450 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    CoreArithmeticNs3032 (tensorLiouvilleDef_180 I j x E) fun ω => Option.rec ω fun e => ω.convexMeasureDef_462 (x e) := by
  refine ⟨fun ω => by simp [tensorLiouvilleDef_180], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [tensorLiouvilleDef_180, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem euclid_sqrt_norm_le_lem_2 (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlaneR2)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem tendsto_abs_le_lem_6 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (tensorLiouvilleDef_180 I j x E).sum_mem_of_ideal_lem_10 ≤ R * absDef_16 j := by
  have hw := sqrt_lt_lem_10 j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [tensorLiouvilleDef_180, mul_nonneg hR hw.le]
  · simp only [tensorLiouvilleDef_180, Option.elim_some, euclid_sqrt_norm_le_lem_2, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_eq_lem_620 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) :
    Tendsto (fun j => (tensorLiouvilleDef_174 I j x).sum_mem_of_ideal_lem_10) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ matrix_linear_exists_lem_284 x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendsto_eq_lem_606.const_mul (∑ e ∈ matrix_linear_exists_lem_284 x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => tendsto_abs_le_lem_6 hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem tensor_liouville_eq_zero_lem_88 {A : Type} {e : TensorLiouvilleTellNs A} {ψ} (he : CoreArithmeticNs3032 e ψ) (t : ℝ) : CoreArithmeticNs3032 (e.tensorLiouvilleDef_6 t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [TensorLiouvilleTellNs.tensorLiouvilleDef_6, he.wt l z]⟩

private theorem tensor_liouville_prop_lem_192 {e : TensorLiouvilleTellNs (CMFieldProperties I j)} {ψ} (he : CoreArithmeticNs3032 e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.polynomial_rings_lt_lem_158 = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.WittSubspaceSystemNs :=
  ⟨core_arithmetic_prop_lem_2426 he (CoreArithmeticNs3032.polynomialRingsDef_20 _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    core_arithmetic_prop_lem_2426 (CoreArithmeticNs3032.polynomialRingsDef_20 _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem abs_eq_lem_546 : (tensorLiouvilleDef_174 I j ConvexMeasureNs406.mvpoly_poly_eq_lem_20).WittSubspaceSystemNs := by
  refine tensor_liouville_prop_lem_192 (tensor_liouville_eq_lem_450 I j _ _) (fun l => ?_) (by simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, tensor_liouville_eq_zero_lem_76]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [tensor_liouville_eq_zero_lem_56] at he

theorem tensor_liouville_eq_lem_604 : (tensorLiouvilleDef_174 I j x).matrix_lt_lem.Eqv (tensorLiouvilleDef_174 I j x) := by
  have hd : ∀ l, coreArithmeticDef_1164 ((tensorLiouvilleDef_174 I j x).d l) = (tensorLiouvilleDef_174 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, coreArithmeticDef_1164]
  have he := tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)
  have hf : CoreArithmeticNs3032 (tensorLiouvilleDef_174 I j x).matrix_lt_lem fun ω => Option.rec ω fun e => ω.convexMeasureDef_462 (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨core_arithmetic_prop_lem_2426 hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    core_arithmetic_prop_lem_2426 he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem abs_eq_lem_1264 (hx : x.CombinatoricsGraphNs34) {y : ℝ} (hy : 0 ≤ y) :
    (tensorLiouvilleDef_174 I j (IsCombinatoricsGraphLePred62 x y)).Eqv ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y) := by
  have hs := tensor_liouville_eq_zero_lem_88 (tensor_liouville_eq_lem_450 I j x (matrix_linear_exists_lem_284 x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 0).WittSubspaceSystemNs :=
      tensor_liouville_prop_lem_192 hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 by simp [IsCombinatoricsGraphLePred62]]
    exact ⟨Relation.ReflTransGen.trans abs_eq_lem_546.1 h0.2,
      Relation.ReflTransGen.trans h0.1 abs_eq_lem_546.2⟩
  rw [show IsCombinatoricsGraphLePred62 x y = x.tensorLiouvilleDef_6 y by simp [IsCombinatoricsGraphLePred62, not_le.2 hy]]
  have hA := tensor_liouville_eq_lem_450 I j (x.tensorLiouvilleDef_6 y) (matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y))
  have hm : ∀ f ∈ matrix_linear_exists_lem_284 (x.tensorLiouvilleDef_6 y), f / y ∈ matrix_linear_exists_lem_284 x := fun f hf =>
    (tensor_liouville_iff_lem_26 hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (tensorLiouvilleDef_174 I j (x.tensorLiouvilleDef_6 y)).polynomial_rings_lt_lem_158 = ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 y).polynomial_rings_lt_lem_158 := by
    simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6, tensor_liouville_eq_lem_790 hy]
  refine ⟨core_arithmetic_prop_lem_2426 hA hs ?_ ?_ hw.le, core_arithmetic_prop_lem_2426 hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6])
    · refine Or.inr ⟨some ⟨y * e, (tensor_liouville_iff_lem_26 hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6])
    · have := h (some ⟨y * e, (tensor_liouville_iff_lem_26 hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180, TensorLiouvilleTellNs.tensorLiouvilleDef_6]; ring)
      simp only [ConvexMeasureNs406.tensorLiouvilleDef_6, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs164
