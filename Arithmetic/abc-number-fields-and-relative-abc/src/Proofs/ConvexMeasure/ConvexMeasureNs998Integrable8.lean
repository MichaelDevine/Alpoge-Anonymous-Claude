module

public import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs998
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {n : T.toCoreArithmeticNs170.Sub Unit}

theorem integrable_prop_lem_8 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have h₂ : IntegrableOn f (Ici a) := (integrableOn_congr_fun h measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toCoreArithmeticNs170.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.tensorPower (-r) B)).toReal

theorem convex_measure_le_lem_2598 (A B : T.toCoreArithmeticNs170.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem convex_measure_eq_lem_2554 (A B : T.L Unit) (r : ℝ) : ConvexMeasureNs2062.rel A (ConvexMeasureNs1242.shift r B) = drop A.1 B.1 r := by
  have e : (ConvexMeasureNs1242.shift r B).1 = T.tensorPower (-r) B.1 := by rw [T.prop_fld_156, neg_neg]; rfl
  rw [drop, ← e, ← T.prop_fld_2318, ← core_arithmetic_ne_lem_10 inf_le_left]
  exact (convex_measure_eq_lem_4834 A.2 (A ⊓ ConvexMeasureNs1242.shift r B).2).symm

theorem convex_measure_eq_lem_6880 (x x' : T.toConvexMeasureNs1682.X) (r : ℝ) : Chain2.coeffAbsSumDef x x' r = drop x.pt.1 x'.pt.1 r := convex_measure_eq_lem_2554 _ _ r

theorem convex_measure_mem_lem_62 : (ConvexMeasureNs1242.base : T.L Unit).1 = T.o := CoreArithmeticNs170.Sub.matrix_mem_lem_262 T.o

variable {A A' B B' : T.toCoreArithmeticNs170.Sub Unit}

theorem convex_measure_mem_lem_10 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, convex_measure_mem_lem_46 (T.prop_fld_1106 _ hB)]

theorem convex_measure_eq_zero_lem_644 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem (T.prop_fld_1106 _ hA) (tendsto_mem_lem_8 (-r) hB))
    (T.convex_measure_le_lem_3936 A (convex_measure_le_lem_3892 (neg_le_neg h) (T.prop_fld_1106 _ hB)))

theorem convex_measure_eq_zero_lem_314 (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.tensorPower (-a) T.o) (h' : T.tensorPower b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.prop_fld_1106 _ (core_arithmetic_le_lem_4830 (T := T))
  have : A ≤ T.tensorPower (-r) B :=
    calc A ≤ T.tensorPower (-r + b) T.o := h.trans (convex_measure_le_lem_3892 (by linarith) ho)
      _ ≤ T.tensorPower (-r) B := by
        rw [core_arithmetic_eq_lem_15122 _ _ ho]
        exact (submodule_abs_le_lem_32 _ (T.submodule_lt_lem_10 _ _ ho) (T.prop_fld_1106 _ hB)).2 h'
  rw [drop, T.convex_measure_eq_zero_lem_766 this, ENNReal.toReal_zero]

def core_arithmetic_nonempty_lem (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.tensorPower φ T.o ≤ n) (h' : n ≤ T.tensorPower (-φ) T.o) : T.toConvexMeasureNs1682.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.prop_fld_156 (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((convex_measure_mem_lem_46 (T.prop_fld_1106 _ hn)).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 hs) (T.prop_fld_1106 _ hn))).trans this.le
  integrable_eq_fld_4 := by
    simp only [convex_measure_eq_lem_2554, convex_measure_mem_lem_62]
    exact integrable_prop_lem_8 (convex_measure_eq_zero_lem_644 hn core_arithmetic_le_lem_4830) (a := φ + 0) fun r =>
      convex_measure_eq_zero_lem_314 core_arithmetic_le_lem_4830 h' (convex_measure_mem_lem_46 (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)).le
  integrable_eq_fld_2 := by
    simp only [convex_measure_eq_lem_2554, convex_measure_mem_lem_62]
    refine integrable_prop_lem_8 (convex_measure_eq_zero_lem_644 core_arithmetic_le_lem_4830 hn) (a := 0 + φ) fun r => convex_measure_eq_zero_lem_314 hn ?_ h
    rw [neg_zero, convex_measure_mem_lem_46 (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)]

theorem convex_measure_le_lem_418 (x x' : T.toConvexMeasureNs1682.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.matrix_linear_eq_zero_lem_1078, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := Chain2.core_arithmetic_mem_lem_374 x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, convex_measure_eq_lem_6880, convex_measure_mem_lem_10 x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem convex_measure_eq_lem_124 (x x' : T.toConvexMeasureNs1682.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [Chain2.integral_eq_lem_128, convex_measure_eq_lem_6880]

theorem card_prop_lem_98 (x x' : T.toConvexMeasureNs1682.X) {φ : ℝ} (h₁ : T.tensorPower φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.tensorPower (-φ) T.o)
    (h₁' : T.tensorPower φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.tensorPower (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := core_arithmetic_le_lem_3500 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (convex_measure_le_lem_2598 _ _ r) (convex_measure_le_lem_2598 _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← convex_measure_mem_lem_10 x'.pt.2, ← convex_measure_mem_lem_10 x.pt.2]
        exact add_le_add (convex_measure_eq_zero_lem_644 x.pt.2 x'.pt.2 (le_of_lt hr)) (convex_measure_eq_zero_lem_644 x'.pt.2 x.pt.2 (le_of_lt hr))
      · have h_step_hyp_15236 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), convex_measure_eq_zero_lem_314 x'.pt.2 h₂ h₁' h_step_hyp_15236,
          convex_measure_eq_zero_lem_314 x.pt.2 h₂' h₁         h_step_hyp_15236, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [convex_measure_eq_lem_124, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toConvexMeasureNs1682.X) (φ : ℕ) : T.toConvexMeasureNs1682.X :=
  core_arithmetic_nonempty_lem (n := x.pt.1 ⊓ T.tensorPower (-(φ : ℝ)) T.o ⊔ T.tensorPower φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (tendsto_mem_lem_8 _ core_arithmetic_le_lem_4830)) (tendsto_mem_lem_8 _ core_arithmetic_le_lem_4830)) le_sup_right
    (sup_le inf_le_right (convex_measure_le_lem_3892 (neg_le_self φ.cast_nonneg) (T.prop_fld_1106 _ core_arithmetic_le_lem_4830)))

theorem convex_measure_eq_lem_998 (x : T.toConvexMeasureNs1682.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.tensorPower (-(φ : ℝ)) T.o ⊔ T.tensorPower φ T.o := rfl

theorem tendsto_eq_lem_464 (x : T.toConvexMeasureNs1682.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, CoreArithmeticNs170.Sub.matrix_mem_lem_262, convex_measure_eq_lem_998]
  rw [add_comm, T.core_arithmetic_le_lem_3660 inf_le_left]
  exact add_le_add ((T.convex_measure_le_lem_3936 _ le_sup_left).trans_eq (T.prop_fld_2318 _ _)) le_rfl

theorem convex_measure_le_lem_1424 (x : T.toConvexMeasureNs1682.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.prop_fld_1106 _ (core_arithmetic_le_lem_4830 (T := T))
  have hx := T.prop_fld_1106 _ x.pt.2
  have hxr : x.pt.1 ≤ T.tensorPower (-r) x.pt.1 := (convex_measure_mem_lem_46 hx).ge.trans (convex_measure_le_lem_3892 (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem ho (tendsto_mem_lem_8 _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (core_arithmetic_ne_of_matrix_lem hx (tendsto_mem_lem_8 _ core_arithmetic_le_lem_4830)) ?_)
  · rw [convex_measure_eq_lem_998, T.core_arithmetic_le_lem_3660 (inf_le_left.trans hxr)]
    exact T.convex_measure_le_lem_2076 (T.polynomial_rings_le_lem_388 _ φ.cast_nonneg _ ho) _
  · rw [← T.prop_fld_2318 x.pt.1 (T.tensorPower (-r) T.o)]
    refine T.convex_measure_le_lem_3936 _ ?_
    rw [convex_measure_eq_lem_998, convex_measure_eq_lem_2176 _ ((T.C _).inf_mem hx (T.submodule_lt_lem_10 _ _ ho)) (T.submodule_lt_lem_10 _ _ ho), convex_measure_eq_lem_2640 _ hx (T.submodule_lt_lem_10 _ _ ho),
      ← core_arithmetic_eq_lem_15122 _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (convex_measure_le_lem_3892 (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem integrable_tendsto_eq_lem (x : T.toConvexMeasureNs1682.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrable_eq_fld_4
    have h₂ := x.integrable_eq_fld_2
    simp only [convex_measure_eq_lem_2554, convex_measure_mem_lem_62] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (convex_measure_eq_zero_lem_644 (trunc x φ).pt.2 x.pt.2).add (convex_measure_eq_zero_lem_644 x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (convex_measure_le_lem_2598 _ _ r) (convex_measure_le_lem_2598 _ _ r)
  have witt_subspace_eq_zero_lem_174 : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_eq_lem_464 x)).congr fun φ => ?_
    rw [convex_measure_mem_lem_10 x.pt.2, convex_measure_mem_lem_10 (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (core_arithmetic_ne_of_matrix_lem (T.prop_fld_1106 _ (trunc x φ).pt.2) x.pt.2) (core_arithmetic_ne_of_matrix_lem (T.prop_fld_1106 _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact convex_measure_le_lem_1424 x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) witt_subspace_eq_zero_lem_174))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [convex_measure_eq_lem_124, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end PlacedTensorLiouville.ConvexMeasureNs998
