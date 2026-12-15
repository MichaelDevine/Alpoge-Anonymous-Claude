module

public import Proofs.ConvexMeasure.HeightsMeasurableEq70
import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLe
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
variable (R : ConvexMeasureNs2052)

theorem card_eventually_lem_6 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.coreArithmeticDef_804 i).card := by
  filter_upwards [R.matrix_eq_zero_lem_168.eventually_ge_atTop (361 ^ 2)] with i hi
  have matrix_eq_zero_lem_168 : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ matrix_eq_zero_lem_168
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred ⌊R.J i ^ 10⌋₊ ⊆ R.coreArithmeticDef_804 i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.coreArithmeticDef_804 i).card :=
    (MatrixLinearNs370.CoreArithmeticNs3364.card_le_lem_146 hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) matrix_eq_zero_lem_168]

private theorem card_eventually_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.coreArithmeticDef_804 i).card :=
  (tendsto_abs_eventually_lem_2.eventually_ge_atTop 1).and (R.card_eventually_lem_6.filter_mono R.hU)

private theorem card_eventually_lem_2 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.coreArithmeticDef_804 i).card := by
  filter_upwards [R.card_eventually_lem_4] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem tendsto_prime_iff_lem {i P : ℕ} (h : P ∈ R.coreArithmeticDef_804 i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem tendsto_iff_lem_8 {A : Set (ℕ × ℕ)} : A ∈ R.convexMeasureDef_102 ↔ Tendsto (R.tendstoCardNcardDef A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def IsConvexMeasureIffPred18 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.coreArithmeticDef_804 i).filter fun P => (i, P) ∉ A

private theorem card_iff_lem_42 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.IsConvexMeasureIffPred18 A i ↔ P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A := by
  simp [IsConvexMeasureIffPred18]

private theorem card_ncard_le_lem_12 (A : Set (ℕ × ℕ)) (i : ℕ) : R.tendstoCardNcardDef A i = ((R.IsConvexMeasureIffPred18 A i).card : ℝ) / (R.coreArithmeticDef_804 i).card := by
  rw [tendstoCardNcardDef, ← Set.ncard_coe_finset (R.IsConvexMeasureIffPred18 A i)]
  simp only [← R.card_iff_lem_42, Finset.setOfPred_mem]

private theorem convex_measure_ne_lem_22 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.tendstoCardNcardDef A i := by
  unfold tendstoCardNcardDef
  positivity

private theorem convex_measure_mem_lem_380 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.coreArithmeticDef_804 i, (i, P) ∈ A) :
    A ∈ R.convexMeasureDef_102 := by
  refine R.tendsto_iff_lem_8.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have h_step_hyp_49642 : R.IsConvexMeasureIffPred18 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.card_iff_lem_42.1 hP).2 (hi P (R.card_iff_lem_42.1 hP).1)
  simp [card_ncard_le_lem_12, h_step_hyp_49642]

instance : R.convexMeasureDef_102.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.tendstoCardNcardDef ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendsto_iff_lem_8.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.tendstoCardNcardDef ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.card_eventually_lem_2.mono fun i hi => ?_)
    have h_step_hyp_49642 : R.IsConvexMeasureIffPred18 ∅ i = R.coreArithmeticDef_804 i := Finset.ext fun P => by simp [card_iff_lem_42]
    rw [card_ncard_le_lem_12, h_step_hyp_49642, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.primeDef_32.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.convexMeasureDef_102 :=
    R.convex_measure_mem_lem_380 (Eventually.of_forall fun _ _ hP => R.tendsto_prime_iff_lem hP)
  obtain ⟨p, h_step_hyp_53576, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h_step_hyp_53576⟩

theorem tendsto_eq_lem_588 : Tendsto Prod.fst R.convexMeasureDef_102 (R.U : Filter ℕ) := fun _ hS =>
  R.convex_measure_mem_lem_380 (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_eventually_lem_6 : Tendsto Prod.fst R.primeDef_32 (R.U : Filter ℕ) := R.tendsto_eq_lem_588.comp tendsto_comap

theorem prime_eventually_lem_12 : ∀ᶠ p in R.convexMeasureDef_102, p.2 ∈ R.coreArithmeticDef_804 p.1 := R.convex_measure_mem_lem_380 (Eventually.of_forall fun _ _ hP => hP)

theorem matrix_linear_mem_lem_464 {i P : ℕ} (h : P ∈ R.coreArithmeticDef_804 i) (matrix_eq_zero_lem_168 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have mvpoly_poly_ideal_exists_lem_42 : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.tendsto_prime_iff_lem h, Nat.ceil_le.1 h1, mvpoly_poly_ideal_exists_lem_42, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := mvpoly_poly_ideal_exists_lem_42.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem prime_prop_lem_14 {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.primeDef_32, q p) ↔ ∀ᶠ p in R.convexMeasureDef_102, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [primeDef_32, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem convex_measure_eventually_of_tendsto_card_lem (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ δ i * (R.coreArithmeticDef_804 i).card) :
    ∀ᶠ p in R.convexMeasureDef_102, p.2 ∉ schemes_curves_prop_lem_1272 p.1 := by
  refine R.tendsto_iff_lem_8.2 (squeeze_zero' (Eventually.of_forall (R.convex_measure_ne_lem_22 _)) ?_ hδ)
  filter_upwards [h, R.card_eventually_lem_2] with i hi hpos
  rw [card_ncard_le_lem_12, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.card_iff_lem_42.1 hP).2

private theorem convex_measure_eventually_of_card_lem (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.convexMeasureDef_102, p.2 ∉ schemes_curves_prop_lem_1272 p.1 := by
  refine R.convex_measure_eventually_of_tendsto_card_lem schemes_curves_prop_lem_1272 (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendsto_abs_eventually_lem_2) ?_
  filter_upwards [h, R.card_eventually_lem_4] with i hi h_le_hyp_860
  have matrix_eq_zero_lem_168 : 0 < R.J i := zero_lt_one.trans_le h_le_hyp_860.1
  calc ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.coreArithmeticDef_804 i).card := mul_le_mul_of_nonneg_left h_le_hyp_860.2 (by positivity)

theorem abs_eventually_lem_8 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.convexMeasureDef_102) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.convexMeasureDef_102 := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, h_step_hyp_34028⟩ := core_arithmetic_prop_lem_3372 R.U R.hU (fun n i => R.tendstoCardNcardDef (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.tendsto_iff_lem_8.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.coreArithmeticDef_804 i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.tendsto_iff_lem_8.2 (squeeze_zero' (Eventually.of_forall (R.convex_measure_ne_lem_22 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [h_step_hyp_34028] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [card_ncard_le_lem_12, card_ncard_le_lem_12]
    congr 3
    ext P
    simp +contextual [card_iff_lem_42]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem convex_measure_eventually_of_log_sum_lem (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.coreArithmeticDef_804 i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.convexMeasureDef_102, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have h_lt_hyp_1852 := R.convex_measure_eventually_of_card_lem (fun i => (R.coreArithmeticDef_804 i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.card_eventually_lem_4] with i hi h_le_hyp_860
    have matrix_eq_zero_lem_168 : 0 < R.J i := zero_lt_one.trans_le h_le_hyp_860.1
    refine (CoreArithmeticNs3990.card_le_of_log_prime_lem_10 _ (fun _ => R.tendsto_prime_iff_lem) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [h_le_hyp_860.1, by norm_num])
  filter_upwards [h_lt_hyp_1852, R.prime_eventually_lem_12] with p hp h_le_hyp_860
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨h_le_hyp_860, hlt⟩)

theorem convex_measure_dvd_of_log_lem (u : convexMeasureDef_58) (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.convexMeasureDef_102, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_lt_hyp_1852 := R.convex_measure_eventually_of_card_lem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.card_eventually_lem_4] with i hi coeff_ne_zero_of_val_lem h_le_hyp_860
    refine (CoreArithmeticNs3990.log_card_le_lem_60 coeff_ne_zero_of_val_lem hi).trans ?_
    have matrix_eq_zero_lem_168 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ h_le_hyp_860.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) matrix_eq_zero_lem_168 (zero_le_one.trans h_le_hyp_860.1) (abs_nonneg C)])
  filter_upwards [h_lt_hyp_1852, R.prime_eventually_lem_12, R.tendsto_eq_lem_588.eventually h0] with p hp h_le_hyp_860 coeff_ne_zero_of_val_lem hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.tendsto_prime_iff_lem h_le_hyp_860, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 coeff_ne_zero_of_val_lem⟩)

theorem convex_measure_eventually_of_log_prime_lem (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeDef_32, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.coreArithmeticDef_804 i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i matrix_linear_eq_zero_lem_1390 hi
    refine le_trans (le_of_eq ?_) (hi ((R.coreArithmeticDef_804 i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.tendsto_prime_iff_lem]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (matrix_linear_eq_zero_lem_1390 P)]
  refine R.prime_prop_lem_14.2 ((R.convex_measure_eventually_of_log_sum_lem g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem convex_measure_eventually_lem_16 (u : convexMeasureDef_58) (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDef_32, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.prime_prop_lem_14.2 ((R.convex_measure_dvd_of_log_lem u hu h0).mono fun _ hp _ => hp)

private theorem card_eventually_of_abs_lem (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.convexMeasureDef_102) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.tendsto_iff_lem_8.1 hS).eventually_le_const one_half_pos, R.card_eventually_lem_2, R.card_eventually_lem_4]
    with i hi hpos h_le_hyp_860
  rw [card_ncard_le_lem_12, div_le_iff₀ hpos] at hi
  set T := R.IsConvexMeasureIffPred18 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.coreArithmeticDef_804 i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.card_iff_lem_42.2 ⟨hP, hn⟩)
  have hcard : ((R.coreArithmeticDef_804 i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [h_le_hyp_860.2]

private theorem tendsto_log_eq_lem_12 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diff_on_diff_exists_lem_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_abs_eventually_lem_2
  refine Tendsto.congr' ?_ (by simpa using hconst.add (diff_on_diff_exists_lem_8.const_mul 10))
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem convex_measure_eventually_lem_92 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1, tendsto_abs_eventually_lem_2.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem tendsto_log_mem_of_abs_lem (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102)
    (N : ℕ → ℕ) (hN : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.convexMeasureDef_102 := by
    filter_upwards [hm, R.convex_measure_dvd_of_log_lem (IsAbelianHeightsLePred24 N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have matrix_linear_le_lem_796 : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_le_hyp_860 : ∀ P ∈ S i, P ∈ R.coreArithmeticDef_804 i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have diff_on_diff_exists_lem_8 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.tendsto_prime_iff_lem (h_le_hyp_860 P hP)).pos) (R.matrix_linear_mem_lem_464 (h_le_hyp_860 P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, h_sum_hyp_258⟩ := CoreArithmeticNs3990.log_disjoint_le_of_prime_lem (S i) (fun P hP => R.tendsto_prime_iff_lem (h_le_hyp_860 P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL diff_on_diff_exists_lem_8 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => h_sum_hyp_258⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj h_sum_hyp_258 using matrix_linear_le_lem_796
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.card_eventually_lem_4, R.convex_measure_eventually_lem_92 m w, R.card_eventually_of_abs_lem S hS] with i matrix_eq_zero_lem_168 h_card_lt_hyp hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le matrix_eq_zero_lem_168.1
    obtain ⟨h1, h2⟩ := h_sum_hyp_258 i matrix_eq_zero_lem_168.1 (h_card_lt_hyp.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendsto_log_eq_lem_12.const_sub w)
    tendsto_const_nhds (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun _ h => h.1) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun _ h => h.2)

end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
