module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340

section len
variable {M : CoreArithmeticNs3872.{0} ℚ}

theorem core_arithmetic_eq_lem_17832 {A B K : M.toCoreArithmeticNs170.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.matrix_linear_eq_lem_12718, M.prop_fld_2318]
  ring

theorem matrix_sum_le_lem_8 (A B S : M.toCoreArithmeticNs170.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.convex_measure_le_lem_2974 _ (S ⊔ B) _).trans (add_le_add (M.convex_measure_le_lem_2880 A S B) ?_)
  rw [M.core_arithmetic_eq_lem_5254]

variable {A B S T : M.toCoreArithmeticNs170.Sub Unit} (W : CoreArithmeticNs106 M A B)

theorem convex_measure_eq_lem_5094 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.convex_measure_eq_lem_5094 Unit S T (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262]) (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262]) (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])
    (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])

theorem convex_measure_eq_lem_4902 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.convex_measure_eq_lem_4902 Unit S T (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262]) (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262]) (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])
    (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])

theorem convex_measure_eq_lem_254 (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using W.prop_fld_1866 Unit
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.matrixLinearDef_900, ← bot, convex_measure_eq_lem_5094 W hS hS' le_rfl (hS.trans hS')]

theorem convex_measure_eq_lem_2956 (h : B ≤ A) : mass_2 (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using W.prop_fld_1422 Unit
  rw [mass_2, ← top, convex_measure_eq_lem_254 W h le_rfl]

theorem convex_measure_le_lem_622 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← convex_measure_eq_lem_5094 W hS hS' hT hT', W.N.convex_measure_eq_zero_lem_766 h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : PolynomialRingsNs2058 E E}

section order
variable (ρ : CoreArithmeticNs1212 r)

theorem convex_measure_le_lem_212 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b a :=
  (ρ.abs_exists_lem_32 _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem convex_measure_le_lem_2166 (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [convex_measure_eq_lem_4730] using (ρ.abs_exists_lem_32 ⟨0, 0⟩ (convex_measure_eq_lem_4730 0 e) c b).1 ⟨y, hy, rfl⟩

theorem convex_measure_le_lem_1070 (e : E) (b c : ℝ) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using convex_measure_le_lem_2166 ρ e b c le_rfl

theorem convex_measure_le_lem_3028 (e : E) (b c : ℝ) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using convex_measure_le_lem_2166 ρ e b (c + b) zero_le_one

theorem convex_measure_le_lem_3350 (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩ ≤ ρ.poly_tot_deg_mem_of_mvpoly_lem e b' ⟨0, c'⟩ :=
  ρ.tensor_liouville_le_lem_94 _ _ hc hb

theorem core_arithmetic_eq_lem_926 (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.poly_tot_deg_mem_of_mvpoly_lem (y • e) (y * b) ⟨0, c⟩ = ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩ := by
  refine (ρ.abs_exists_lem_32 _ _ _ _).unique ?_
  convert ρ.abs_exists_lem_32 ⟨0, 0⟩ (convex_measure_eq_lem_4730 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [convex_measure_eq_lem_4730, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [convex_measure_eq_lem_4730, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def computable_eq_lem_18 (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem convex_measure_le_lem_2238 (e : E) (b : ℝ) : 0 ≤ computable_eq_lem_18 ρ e b := ENNReal.toReal_nonneg

abbrev ConvexMeasureNs1968 : Type 1 := CoreArithmeticNs106 ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : CoreArithmeticNs2054 r) (ρ : CoreArithmeticNs1212 r)
include h

theorem exp_norm_eq_lem_20 (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.matrix_linear_eq_lem_12718, ρ.matrix_eq_lem_2910, h.exp_norm_eq_lem, sub_zero, sub_zero]

theorem convex_measure_eq_lem_3336 : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [exp_norm_eq_lem_20 h]

theorem convex_measure_ne_lem_82 : Nonempty (ConvexMeasureNs1968 ρ) := tensor_liouville_eq_lem_190 _ _ _ le_sup_right (by simp [convex_measure_eq_lem_3336 h])

theorem core_arithmetic_ne_lem_28 (e : E) (b c : ℝ) : ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [exp_norm_eq_lem_20 h]; exact ENNReal.ofReal_ne_top) (ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_1070 ρ e b c) _)

theorem convex_measure_eq_lem_1974 (e : E) (b : ℝ) : ENNReal.ofReal (computable_eq_lem_18 ρ e b) = ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (core_arithmetic_ne_lem_28 h ρ e b 0)

theorem convex_measure_le_lem_3086 (e : E) : Antitone (computable_eq_lem_18 ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (core_arithmetic_ne_lem_28 h ρ e _ 0) (ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_3350 ρ e le_rfl hb) _)

theorem exp_norm_le_lem_36 (e : E) (b : ℝ) : computable_eq_lem_18 ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← convex_measure_eq_lem_3336 h ρ]
  exact ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_1070 ρ _ _ _) _

theorem integral_le_lem_122 (e : E) (b : ℝ) : computable_eq_lem_18 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.convex_measure_le_lem_2076 (convex_measure_le_lem_3028 ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, exp_norm_eq_lem_20 h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem convex_measure_eq_lem_4330 (e : E) (b b' : ℝ) : computable_eq_lem_18 ρ e b + computable_eq_lem_18 ρ (-e) b' =
    (ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩ ⊔ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [core_arithmetic_eq_lem_17832 (convex_measure_le_lem_212 ρ _ _ _) (convex_measure_le_lem_212 ρ _ _ _),
    ENNReal.toReal_add (core_arithmetic_ne_lem_28 h ρ _ _ _) (core_arithmetic_ne_lem_28 h ρ _ _ _), computable_eq_lem_18, computable_eq_lem_18]

theorem convex_measure_le_lem_4312 (e : E) (b : ℝ) : 1 ≤ computable_eq_lem_18 ρ e b + computable_eq_lem_18 ρ (-e) (-b) := by
  rw [convex_measure_eq_lem_4330 h, h.core_arithmetic_eq_lem_24246, convex_measure_eq_lem_3336 h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (core_arithmetic_ne_lem_28 h ρ _ _ _) (ρ.M.convex_measure_le_lem_2076 inf_le_left _))]
  simp

theorem convex_measure_le_lem_3226 (e : E) {b b' : ℝ} (hb : b' < b) : computable_eq_lem_18 ρ e b + computable_eq_lem_18 ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩ ⊓ ρ.poly_tot_deg_mem_of_mvpoly_lem (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.core_arithmetic_le_lem_220 ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [convex_measure_eq_lem_4330 h, ρ.M.convex_measure_eq_zero_lem_766 indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← convex_measure_eq_lem_3336 h ρ]
  exact ρ.M.convex_measure_le_lem_2076 (sup_le (convex_measure_le_lem_1070 ρ _ _ _) (convex_measure_le_lem_1070 ρ _ _ _)) _

theorem exp_norm_le_lem_106 (e : E) (b : ℝ) : 1 - computable_eq_lem_18 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := convex_measure_le_lem_4312 h ρ e b
  have h₂ := integral_le_lem_122 h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : ConvexMeasureNs1968 ρ)

theorem convex_measure_eq_lem_4832 : mass_2 (W.N.Sub Unit) = 1 := by rw [convex_measure_eq_lem_2956 W le_sup_right, convex_measure_eq_lem_3336 h, ENNReal.toReal_one]

omit h in
theorem convex_measure_eq_lem_1970 (e : E) (b : ℝ) : val (W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩)) = computable_eq_lem_18 ρ e b :=
  convex_measure_eq_lem_254 W (convex_measure_le_lem_212 ρ _ _ _) (convex_measure_le_lem_1070 ρ _ _ _)

omit h in
private theorem convex_measure_mem_lem_452 (e : E) : Antitone fun b => W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (convex_measure_le_lem_3350 ρ e le_rfl hb)

private theorem convex_measure_mem_lem_388 (e : E) (b : ℝ) :
    W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => convex_measure_mem_lem_452 W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b' ⟨0, 0⟩))
  rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.abs_exists_lem_446 h.matrixDef_46 _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact convex_measure_le_lem_622 W hS hS' (convex_measure_le_lem_212 ρ e b' ⟨0, 0⟩) (convex_measure_le_lem_1070 ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem tendsto_exp_norm_eq_lem (e : E) : ⨆ b, W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) = ⊤ := by
  refine CoreArithmeticExtendNs4.core_arithmetic_eq_lem_6356 ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [convex_measure_eq_lem_4832 h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (le_iSup _ b))
  rw [convex_measure_eq_lem_1970]
  linarith [exp_norm_le_lem_106 h ρ e b]

private theorem tendsto_exp_norm_eq_lem_2 (e : E) : ⨅ b, W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) = ⊥ := by
  refine CoreArithmeticExtendNs4.core_arithmetic_le_lem_3648 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (ConvexMeasureNs2062.core_arithmetic_le_lem_3852 (iInf_le _ b)) ?_
  rw [convex_measure_eq_lem_1970]
  exact integral_le_lem_122 h ρ e b

omit h in
private theorem integrable_exp_eq_lem_4 (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrable_measurable_exp_eq_lem (e : E) : IntegrableOn (fun a => a * computable_eq_lem_18 ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_exp_eq_lem_4 (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (convex_measure_le_lem_3086 h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (convex_measure_le_lem_2238 ρ e a))]
  exact mul_le_mul_of_nonneg_left (integral_le_lem_122 h ρ e a) (le_of_lt ha)

private theorem integrable_exp_norm_eq_lem_2 (e : E) : IntegrableOn (fun a => a * (1 - computable_eq_lem_18 ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrable_exp_eq_lem_4 (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((convex_measure_le_lem_3086 h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (exp_norm_le_lem_36 h ρ e a))]
  exact mul_le_mul_of_nonneg_left (exp_norm_le_lem_106 h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem abs_le_lem_2014 (e : E) : ConvexMeasureRingNs fun b => W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) where
  anti := convex_measure_mem_lem_452 W e
  left := convex_measure_mem_lem_388 h W e
  top := tendsto_exp_norm_eq_lem h W e
  bot := tendsto_exp_norm_eq_lem_2 h W e
  integrable_eq_fld := by simpa only [convex_measure_eq_lem_1970] using integrable_measurable_exp_eq_lem h e
  integrable_eq_fld_6 := by simpa only [convex_measure_eq_lem_1970, convex_measure_eq_lem_4832 h] using integrable_exp_norm_eq_lem_2 h e

def artinGaloisDef_40 (e : E) : FilteredRingGrading (W.N.Sub Unit) := FilteredRingGrading.convexMeasureDef_16 _ (abs_le_lem_2014 h W e)

theorem convex_measure_eq_lem_6170 (e : E) (b : ℝ) : (artinGaloisDef_40 h W e).step b = W.read Unit (ρ.poly_tot_deg_mem_of_mvpoly_lem e b ⟨0, 0⟩) := rfl

theorem convex_measure_eq_lem_3256 (e : E) (b : ℝ) : (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2.real (Ici b) = computable_eq_lem_18 ρ e b := by
  rw [FilteredRingGrading.convex_measure_eq_lem_1800, convex_measure_eq_lem_6170, convex_measure_eq_lem_1970]

instance (e : E) : IsProbabilityMeasure (artinGaloisDef_40 h W e).schemes_curves_eq_lem_2 :=
  isProbabilityMeasure_iff_real.2 (by rw [FilteredRingGrading.convex_measure_eq_lem_3834, convex_measure_eq_lem_4832 h])

instance (ξ η : E) : IsProbabilityMeasure (FilteredRingGrading.complex_analytic_eq_lem_698 (artinGaloisDef_40 h W ξ) (artinGaloisDef_40 h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [FilteredRingGrading.measurable_eq_lem_174, convex_measure_eq_lem_4832 h])

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs340
