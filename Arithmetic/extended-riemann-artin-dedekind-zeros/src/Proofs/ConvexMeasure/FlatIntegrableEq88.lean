module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZeroPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.Flat
open CoreArithmeticNs3666
open ConvexMeasureNs2062 (convex_measure_le_lem_460)
variable {L : Type*} [CoreArithmeticExtendNs4 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : FilteredRingGrading L} {A B : Set Ω} {S T : L}

private theorem integrable_eq_lem_88 (hx : Φ.Rep f x) : Integrable (fun ω => f ω ^ 2) ν :=
  (Φ.memLp hx).integrable_sq

private theorem core_arithmetic_le_lem_102 (hx : Φ.Rep f x) (hy : Φ.Rep g y) :
    Integrable (fun ω => f ω * g ω) ν :=
  (Φ.memLp hx).integrable_mul (Φ.memLp hy)

theorem finrank_abs_zmod_eq_lem (hx : Φ.Rep f x) : norm_integral_eq_of_measurable_lem x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← convex_measure_eq_zero_lem_266, Φ.integral_eq_lem_164 hx hx]; simp only [sq]

theorem integral_eq_lem_174 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  rw [abs_le_lem_16, finrank_abs_zmod_eq_lem hx, finrank_abs_zmod_eq_lem hy, Φ.integral_eq_lem_164 hx hy, ← integral_add (integrable_eq_lem_88 hx) (integrable_eq_lem_88 hy),
    ← integral_const_mul, ← integral_sub (f := fun ω => f ω ^ 2 + g ω ^ 2)
    ((integrable_eq_lem_88 hx).add (integrable_eq_lem_88 hy)) ((core_arithmetic_le_lem_102 hx hy).const_mul 2)]
  congr 1; funext ω; ring

theorem convex_measure_mem_lem_14 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using integral_eq_lem_174 hx hy

theorem mvpoly_poly_eq_lem_20 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => (0 : ℝ)) measurable_const MemLp.zero'
  have : norm_integral_eq_of_measurable_lem x ^ 2 = 0 := by simpa using finrank_abs_zmod_eq_lem hx
  rwa [convex_measure_iff_lem_82.1 (pow_eq_zero_iff two_ne_zero |>.1 this)] at hx

theorem integral_eq_lem_272 (Φ : Flat L ν) : ν.real univ = mass_2 L := by
  have h := convex_measure_eq_lem_3834 (0 : FilteredRingGrading L)
  rw [Φ.law (mvpoly_poly_eq_lem_20 Φ), measureReal_def, Measure.map_apply measurable_const MeasurableSet.univ,
    preimage_univ] at h
  rw [measureReal_def, h]

theorem log_card_abs_le_lem_16 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← convex_measure_eq_lem_1800, Φ.law hx, measureReal_def, measureReal_def,
    Measure.map_apply (Φ.measurable_exp_eq_of_cont_lem_2 hx) measurableSet_Ici]

theorem integral_eq_lem_160 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ t, F t ∂x.schemes_curves_eq_lem_2 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurable_exp_eq_of_cont_lem_2 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_eq_lem_170 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.schemes_curves_eq_lem_2 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx]
  exact integrable_map_measure hF.aestronglyMeasurable (Φ.measurable_exp_eq_of_cont_lem_2 hx).aemeasurable

structure PolynomialRingsNs1928 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurable_exp_eq_of_cont_lem_2 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (propIndicator S)

theorem PolynomialRingsNs1928.integral_eq_lem_164 (hS : Φ.PolynomialRingsNs1928 A S) (hx : Φ.Rep f x) : tensorLiouvilleDef_126 (propIndicator S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.integral_eq_lem_164 hS.rep hx, ← integral_indicator hS.measurable_exp_eq_of_cont_lem_2]
  congr 1; funext ω
  by_cases hω : ω ∈ A <;> simp [hω]

theorem PolynomialRingsNs1928.convex_measure_eq_lem_106 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← convex_measure_eq_lem_1918, Φ.integral_eq_lem_164 hS.rep hT.rep, ← integral_indicator_one (hS.measurable_exp_eq_of_cont_lem_2.inter hT.measurable_exp_eq_of_cont_lem_2)]
  rw [inter_indicator_one]; rfl

theorem PolynomialRingsNs1928.matrix_linear_eq_lem_226 (hS : Φ.PolynomialRingsNs1928 A S) : val S = ν.real A := by
  simpa using hS.convex_measure_eq_lem_106 hS

theorem PolynomialRingsNs1928.mono (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 <| convex_measure_le_lem_460 inf_le_left <| le_of_eq <| by
    rw [hS.convex_measure_eq_lem_106 hT, inter_eq_left.2 h, hS.matrix_linear_eq_lem_226]

variable [IsFiniteMeasure ν]
theorem convex_measure_exists_of_measurable_lem_2 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.PolynomialRingsNs1928 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have pre : ∀ a, A.indicator (1 : Ω → ℝ) ⁻¹' Ici a =
      if a ≤ 0 then univ else if a ≤ 1 then A else ∅ := fun a => by
    ext ω; by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  have hx' : x = propIndicator (x.step 1) := by
    ext a
    have core_arithmetic_eq_lem_15176 := log_card_abs_le_lem_16 hx a
    rw [pre] at core_arithmetic_eq_lem_15176
    rw [convex_measure_le_lem_1502]
    split_ifs at core_arithmetic_eq_lem_15176 ⊢ with h0 h1
    · exact convex_measure_le_lem_460 le_top (by rw [core_arithmetic_eq_lem_15176, integral_eq_lem_272 Φ]; rfl)
    · refine (convex_measure_le_lem_460 (x.anti h1) ?_).symm
      rw [core_arithmetic_eq_lem_15176, log_card_abs_le_lem_16 hx 1, pre]; norm_num
    · exact (convex_measure_le_lem_460 bot_le (by simp [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot (L := L)])).symm
  exact hx' ▸ hx

theorem PolynomialRingsNs1928.convex_measure_prop_lem_8 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : Φ.PolynomialRingsNs1928 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := convex_measure_exists_of_measurable_lem_2 Φ (hS.measurable_exp_eq_of_cont_lem_2.inter hT.measurable_exp_eq_of_cont_lem_2)
  have hle : U ≤ S ⊓ T := le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right)
  exact convex_measure_le_lem_460 hle (le_of_eq (by rw [hS.convex_measure_eq_lem_106 hT, hU.matrix_linear_eq_lem_226])) ▸ hU

theorem PolynomialRingsNs1928.abs_eq_lem_14 (hS : Φ.PolynomialRingsNs1928 A S) (hT : Φ.PolynomialRingsNs1928 B T) : Φ.PolynomialRingsNs1928 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := convex_measure_exists_of_measurable_lem_2 Φ (hS.measurable_exp_eq_of_cont_lem_2.union hT.measurable_exp_eq_of_cont_lem_2)
  have hle : S ⊔ T ≤ U := sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right)
  have core_arithmetic_eq_lem_15176 : val U ≤ val (S ⊔ T) := by
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T, measureReal_union_add_inter (μ := ν) (s := A) hT.measurable_exp_eq_of_cont_lem_2,
      hS.convex_measure_eq_lem_106 hT, hS.matrix_linear_eq_lem_226, hT.matrix_linear_eq_lem_226, hU.matrix_linear_eq_lem_226]
  exact (convex_measure_le_lem_460 hle core_arithmetic_eq_lem_15176).symm ▸ hU

private theorem convex_measure_eq_lem_2816 (x : FilteredRingGrading L) : complex_analytic_eq_lem_698 x x = x.schemes_curves_eq_lem_2.map fun t => (t, t) := by
  refine (convex_measure_eq_lem_4326 (μ := x.schemes_curves_eq_lem_2.map fun t => (t, t)) x x fun a b => ?_)
  rw [measureReal_def, Measure.map_apply (measurable_id'.prodMk measurable_id')
    (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
  have e : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext t; simp
  rw [e, convex_measure_eq_lem_1800]
  rcases le_total a b with hab | hab <;> simp [hab, x.anti hab]

private theorem integral_eq_lem_14 (hx : Φ.Rep f x) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) x = ∫ ω in f ⁻¹' Ici a, f ω ∂ν := by
  have hm : Measurable fun t : ℝ => if a ≤ t then t else 0 :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  have matrix_linear_eq_zero_lem_508 : Measurable fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst) measurable_snd measurable_const
  rw [integral_le_lem_42, convex_measure_eq_lem_2816, integral_map (measurable_id'.prodMk measurable_id').aemeasurable
    matrix_linear_eq_zero_lem_508.aestronglyMeasurable]
  dsimp only
  rw [integral_eq_lem_160 hx hm, ← integral_indicator (measurableSet_Ici.preimage (Φ.measurable_exp_eq_of_cont_lem_2 hx))]
  congr 1

theorem convex_measure_eq_lem_2988 (hx : Φ.Rep f x) (a : ℝ) : Φ.PolynomialRingsNs1928 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨U, hU⟩ := convex_measure_exists_of_measurable_lem_2 Φ (measurableSet_Ici.preimage (Φ.measurable_exp_eq_of_cont_lem_2 hx))
  have hvU : val U = val (x.step a) := by rw [hU.matrix_linear_eq_lem_226, log_card_abs_le_lem_16 hx]
  have hip := sub_eq_zero.2 ((integral_eq_lem_14 hx a).trans (hU.integral_eq_lem_164 hx).symm)
  rw [integral_le_lem_134, integral_le_lem_134,
    ← integral_sub (integrable_le_lem_4 _ x) (integrable_le_lem_4 _ x)] at hip
  have hnn : ∀ b, 0 ≤ (val (x.step a ⊓ x.step b) - if b ≤ 0 then val (x.step a) else 0) -
      (val (U ⊓ x.step b) - if b ≤ 0 then val U else 0) := fun b => by
    rw [hvU, sub_sub_sub_cancel_right, sub_nonneg]
    rcases le_or_gt b a with hb | hb
    · rw [inf_eq_left.2 (x.anti hb), ← hvU]; exact convex_measure_le_lem_2072 inf_le_left
    · rw [inf_eq_right.2 (x.anti hb.le)]; exact convex_measure_le_lem_2072 inf_le_right
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((integrable_le_lem_4 _ x).sub (integrable_le_lem_4 _ x))).1 hip
  have hle : U ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    have coeff_ne_zero_of_val_lem : (ae (volume.restrict (Ioo b a))).NeBot := by
      rw [ae_neBot]; simpa using hb
    obtain ⟨t, ht, h_step_hyp_24056⟩ := ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo b a))).and
      (ae_restrict_of_ae hae)).exists
    have e : val (U ⊓ x.step t) = val U := by
      simp only [Pi.zero_apply, hvU, sub_sub_sub_cancel_right, inf_eq_left.2 (x.anti ht.2.le)]
        at h_step_hyp_24056
      linarith
    exact (inf_eq_left.1 (convex_measure_le_lem_460 inf_le_left e.ge)).trans (x.anti ht.1.le)
  exact convex_measure_le_lem_460 hle hvU.ge ▸ hU

theorem convex_measure_eq_lem_3596 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : complex_analytic_eq_lem_698 x y = ν.map fun ω => (f ω, g ω) := by
  refine convex_measure_eq_lem_4326 x y fun a b => ?_
  rw [measureReal_def, Measure.map_apply ((Φ.measurable_exp_eq_of_cont_lem_2 hx).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hy))
    (measurableSet_Ici.prod measurableSet_Ici), mk_preimage_prod, ← measureReal_def,
    (convex_measure_eq_lem_2988 hx a).convex_measure_eq_lem_106 (convex_measure_eq_lem_2988 hy b)]

theorem integral_eq_zero_of_integrable_measurable_lem (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a ⊓ z.step b)) x)
    (sup : ∀ a b, 0 ≤ tensorLiouvilleDef_126 (propIndicator (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, tensorLiouvilleDef_126 (propIndicator (y.step a)) x = 0) (h_step_hyp_21172 : ∀ b, tensorLiouvilleDef_126 (propIndicator (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (convex_measure_eq_lem_2568 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) :
    ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hf := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_integrable_measurable_lem_2 (G := fun ω => (g ω, h ω)) (Φ.measurable_exp_eq_of_cont_lem_2 hx) hf
    ((Φ.measurable_exp_eq_of_cont_lem_2 hy).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hz)) (fun a b => ?_) hF convex_measure_eq_lem_2568
  have hA := convex_measure_eq_lem_2988 hy a
  have hB := convex_measure_eq_lem_2988 hz b
  have key : tensorLiouvilleDef_126 (propIndicator (y.step a ⊔ z.step b)) x + tensorLiouvilleDef_126 (propIndicator (y.step a ⊓ z.step b)) x
      = tensorLiouvilleDef_126 (propIndicator (y.step a)) x + tensorLiouvilleDef_126 (propIndicator (z.step b)) x := by
    rw [(hA.abs_eq_lem_14 hB).integral_eq_lem_164 hx, (hA.convex_measure_prop_lem_8 hB).integral_eq_lem_164 hx, hA.integral_eq_lem_164 hx, hB.integral_eq_lem_164 hx,
      ← integral_indicator (hA.measurable_exp_eq_of_cont_lem_2.union hB.measurable_exp_eq_of_cont_lem_2), ← integral_indicator (hA.measurable_exp_eq_of_cont_lem_2.inter hB.measurable_exp_eq_of_cont_lem_2),
      ← integral_indicator hA.measurable_exp_eq_of_cont_lem_2, ← integral_indicator hB.measurable_exp_eq_of_cont_lem_2,
      ← integral_add (hf.indicator (hA.measurable_exp_eq_of_cont_lem_2.union hB.measurable_exp_eq_of_cont_lem_2)) (hf.indicator (hA.measurable_exp_eq_of_cont_lem_2.inter hB.measurable_exp_eq_of_cont_lem_2)),
      ← integral_add (hf.indicator hA.measurable_exp_eq_of_cont_lem_2) (hf.indicator hB.measurable_exp_eq_of_cont_lem_2)]
    simp only [indicator_union_add_inter_apply]
  rw [mk_preimage_prod, ← (hA.convex_measure_prop_lem_8 hB).integral_eq_lem_164 hx]
  linarith [inf a b, sup a b, hy0 a, h_step_hyp_21172 b]

theorem measurable_integral_eq_lem_2 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) :
    IsIntegralLePred10 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  have hG := (Φ.measurable_exp_eq_of_cont_lem_2 hx).prodMk (Φ.measurable_exp_eq_of_cont_lem_2 hy)
  rw [IsIntegralLePred10, convex_measure_eq_lem_3596 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici)
    (measurable_fst.pow_const 2).aestronglyMeasurable hG.aemeasurable, mk_preimage_prod,
    preimage_univ, univ_inter]

theorem integral_eq_zero_lem_40 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) :
    IsIntegralLePred10 (c • x) y a = c ^ 2 * IsIntegralLePred10 x y a := by
  rw [measurable_integral_eq_lem_2 (Φ.smul c hx) hy, measurable_integral_eq_lem_2 hx hy, ← integral_const_mul]
  congr 1; funext ω; ring

theorem convex_measure_eq_lem_876 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) :
    IsIntegralLePred10 (x ⊞₂ y) z a = IsIntegralLePred10 x z a + IsIntegralLePred10 y z a := by
  rw [measurable_integral_eq_lem_2 (Φ.add hx hy) hz, measurable_integral_eq_lem_2 hx hz, measurable_integral_eq_lem_2 hy hz]
  simp only [add_sq', mul_assoc]
  have core_arithmetic_le_lem_4728 := (integrable_eq_lem_88 hx).restrict (s := h ⁻¹' Ici a)
  have core_arithmetic_le_lem_2850 := (integrable_eq_lem_88 hy).restrict (s := h ⁻¹' Ici a)
  rw [integral_add (f := fun ω => f ω ^ 2 + g ω ^ 2) (core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850)
    (((core_arithmetic_le_lem_102 hx hy).restrict).const_mul 2), integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, integral_const_mul, h0,
    mul_zero, add_zero]

theorem abs_le_lem_76 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(IsIntegralLePred10 x z a) - √(IsIntegralLePred10 y z a)| ≤ dist x y := by
  have hB : MeasurableSet (h ⁻¹' Ici a) := measurableSet_Ici.preimage (Φ.measurable_exp_eq_of_cont_lem_2 hz)
  obtain ⟨x', hx'⟩ := Φ.ex ((Φ.measurable_exp_eq_of_cont_lem_2 hx).indicator hB) ((Φ.memLp hx).indicator hB)
  obtain ⟨y', hy'⟩ := Φ.ex ((Φ.measurable_exp_eq_of_cont_lem_2 hy).indicator hB) ((Φ.memLp hy).indicator hB)
  have e : ∀ {k : Ω → ℝ} {w w' : FilteredRingGrading L}, Φ.Rep k w → Φ.Rep ((h ⁻¹' Ici a).indicator k) w' →
      IsIntegralLePred10 w z a = norm_integral_eq_of_measurable_lem w' ^ 2 := fun hw hw' => by
    rw [measurable_integral_eq_lem_2 hw hz, finrank_abs_zmod_eq_lem hw', ← integral_indicator hB]
    congr 1; funext ω
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω]
  have hd : dist x' y' ^ 2 ≤ dist x y ^ 2 := by
    rw [integral_eq_lem_174 hx' hy', integral_eq_lem_174 hx hy]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ h ⁻¹' Ici a <;> simp [hω, sq_nonneg]
  rw [e hx hx', e hy hy', Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  exact (abs_dist_sub_le x' y' 0).trans
    ((pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hd)

theorem integral_eq_of_integrable_measurable_lem_8 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ}
    (hc : ∀ a, IsIntegralLePred10 x y a = val (y.step a) * c) {F : ℝ → ℝ} (hF : Measurable F)
    (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν) (i₂ : Integrable (fun ω => F (g ω)) ν) :
    ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · have core_arithmetic_eq_lem_15176 : ∀ a, val (y.step a) = 0 := fun a => le_antisymm
      (by nlinarith [convex_measure_le_lem_4022 (y.step a), convex_measure_le_lem_1948 x y a, hc a]) (convex_measure_le_lem_4022 _)
    have r := integral_eq_lem_272 Φ
    rw [← (by simpa [core_arithmetic_eq_lem_15176] using tendsto_mono_eq_lem y : 0 = mass_2 L), measureReal_eq_zero_iff] at r
    simp [Measure.measure_univ_eq_zero.1 r]
  · have hg := Φ.measurable_exp_eq_of_cont_lem_2 hy
    have fin : IsFiniteMeasure (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)) :=
      isFiniteMeasure_withDensity (integrable_eq_lem_88 hx).lintegral_lt_top.ne
    have hmeas : (ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g =
        ENNReal.ofReal c • ν.map g := by
      refine Measure.ext_of_Ici _ _ fun a => ?_
      rw [Measure.map_apply hg measurableSet_Ici,
        withDensity_apply _ (measurableSet_Ici.preimage hg), Measure.smul_apply,
        Measure.map_apply hg measurableSet_Ici, smul_eq_mul,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_88 hx).integrableOn
          (Eventually.of_forall fun ω => sq_nonneg (f ω)), ← measurable_integral_eq_lem_2 hx hy, hc a, log_card_abs_le_lem_16 hy,
        ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    have e1 : ∫ t, F t ∂((ν.withDensity fun ω => ENNReal.ofReal (f ω ^ 2)).map g) =
        ∫ ω, f ω ^ 2 * F (g ω) ∂ν := by
      rw [integral_map hg.aemeasurable hF.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          ((Φ.measurable_exp_eq_of_cont_lem_2 hx).pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext ω; simp [sq_nonneg]
    rw [← e1, hmeas, integral_smul_measure, integral_map hg.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal hc0, smul_eq_mul]

end PlacedTensorLiouville.FilteredRingGrading.Flat
