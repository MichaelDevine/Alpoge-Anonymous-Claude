module

public import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2
import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs3990LogLePrimePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

namespace ConvexMeasureNs2052
variable (R : ConvexMeasureNs2052)

theorem card_eventually_lem_6 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.coreArithmeticDef_804 i).card := by
  filter_upwards [R.matrix_eq_zero_lem_168.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred n ⊆ R.coreArithmeticDef_804 i := by
    intro P hP
    simp only [MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have h_eq_hyp_32 := MatrixLinearNs370.CoreArithmeticNs3364.card_le_lem_146 (n := n) hi (by linarith)
  have hc : ((MatrixLinearNs370.CoreArithmeticNs3364.IsPrimeProdLePred n).card : ℝ) ≤ (R.coreArithmeticDef_804 i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem card_eventually_lem_4 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.coreArithmeticDef_804 i).card :=
  Filter.Eventually.and (R.hU (R.matrix_eq_zero_lem_168.eventually_ge_atTop 1)) (R.hU R.card_eventually_lem_6)

private theorem card_eventually_lem_2 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.coreArithmeticDef_804 i).card :=
  R.card_eventually_lem_4.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem tendsto_prime_iff_lem {i P : ℕ} (h : P ∈ R.coreArithmeticDef_804 i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem tendsto_iff_lem_8 {A : Set (ℕ × ℕ)} :
    A ∈ R.convexMeasureDef_102 ↔ Tendsto (R.tendstoCardNcardDef A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def IsConvexMeasureIffPred18 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.coreArithmeticDef_804 i).filter fun P => (i, P) ∉ A

private theorem card_iff_lem_42 {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.IsConvexMeasureIffPred18 A i ↔ P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A := by
  classical
  simp [IsConvexMeasureIffPred18]

private theorem card_ncard_le_lem_12 (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.tendstoCardNcardDef A i = ((R.IsConvexMeasureIffPred18 A i).card : ℝ) / (R.coreArithmeticDef_804 i).card := by
  have e : ({P | P ∈ R.coreArithmeticDef_804 i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.IsConvexMeasureIffPred18 A i) := by
    ext P
    simp [card_iff_lem_42]
  rw [tendstoCardNcardDef, e, Set.ncard_coe_finset]

private theorem convex_measure_ne_lem_22 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.tendstoCardNcardDef A i := by
  unfold tendstoCardNcardDef
  positivity

private theorem convex_measure_mem_lem_380 {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.coreArithmeticDef_804 i, (i, P) ∈ A) : A ∈ R.convexMeasureDef_102 := by
  refine R.tendsto_iff_lem_8.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [card_ncard_le_lem_12, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.card_iff_lem_42.1 hP).2 (hi P (R.card_iff_lem_42.1 hP).1))]
  simp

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

theorem tendsto_eq_lem_588 : Tendsto Prod.fst R.convexMeasureDef_102 (R.U : Filter ℕ) :=
  fun _ hS => R.convex_measure_mem_lem_380 (Eventually.mono hS fun _ hi _ _ => hi)

theorem tendsto_eventually_lem_6 : Tendsto Prod.fst R.primeDef_32 (R.U : Filter ℕ) :=
  R.tendsto_eq_lem_588.comp tendsto_comap

theorem prime_eventually_lem_12 : ∀ᶠ p in R.convexMeasureDef_102, p.2 ∈ R.coreArithmeticDef_804 p.1 :=
  R.convex_measure_mem_lem_380 (Eventually.of_forall fun _ _ hP => hP)

theorem matrix_linear_mem_lem_464 {i P : ℕ} (h : P ∈ R.coreArithmeticDef_804 i) (matrix_eq_zero_lem_168 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem prime_prop_lem_14 {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.primeDef_32, q p) ↔ ∀ᶠ p in R.convexMeasureDef_102, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem convex_measure_eventually_of_tendsto_card_lem (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ δ i * (R.coreArithmeticDef_804 i).card) :
    ∀ᶠ p in R.convexMeasureDef_102, p.2 ∉ schemes_curves_prop_lem_1272 p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.convex_measure_ne_lem_22 _)) ?_ hδ
  filter_upwards [h, R.card_eventually_lem_2] with i hi hpos
  rw [card_ncard_le_lem_12, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.card_iff_lem_42.1 hP).2

private theorem convex_measure_eventually_of_card_lem (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.convexMeasureDef_102, p.2 ∉ schemes_curves_prop_lem_1272 p.1 := by
  refine R.convex_measure_eventually_of_tendsto_card_lem schemes_curves_prop_lem_1272 (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.matrix_eq_zero_lem_168.mono_left R.hU)) ?_
  filter_upwards [h, R.card_eventually_lem_4] with i hi ⟨matrix_eq_zero_lem_168, hc⟩
  have h_lt_hyp_1466 : 0 < R.J i := by linarith
  calc ((schemes_curves_prop_lem_1272 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem abs_eventually_lem_8 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.convexMeasureDef_102) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102 ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.convexMeasureDef_102 := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := core_arithmetic_prop_lem_3372 R.U R.hU (fun n i => R.tendstoCardNcardDef (B n) i ≤ 1 / (n + 1))
    fun n => (R.tendsto_iff_lem_8.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.coreArithmeticDef_804 i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.tendsto_iff_lem_8.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.convex_measure_ne_lem_22 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold tendstoCardNcardDef
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem convex_measure_eventually_of_log_sum_lem (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.coreArithmeticDef_804 i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.convexMeasureDef_102, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let schemes_curves_prop_lem_1272 : ℕ → Finset ℕ := fun i => (R.coreArithmeticDef_804 i).filter fun P => 1 / R.J i ^ 2 < f i P
  have h_lt_hyp_1852 := R.convex_measure_eventually_of_card_lem schemes_curves_prop_lem_1272 (C := 2) (by norm_num) ?_
  · filter_upwards [h_lt_hyp_1852, R.prime_eventually_lem_12] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.card_eventually_lem_4] with i hi ⟨matrix_eq_zero_lem_168, _⟩
  have h_lt_hyp_1466 : 0 < R.J i := by linarith
  have hc := CoreArithmeticNs3990.card_le_of_log_prime_lem_10 (R.coreArithmeticDef_804 i) (fun P hP => R.tendsto_prime_iff_lem hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num : 6 ≤ 8)]

theorem convex_measure_dvd_of_log_lem (u : convexMeasureDef_58) (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.convexMeasureDef_102, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_lt_hyp_1852 := R.convex_measure_eventually_of_card_lem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [h_lt_hyp_1852, R.prime_eventually_lem_12, R.tendsto_eq_lem_588.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.tendsto_prime_iff_lem h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.card_eventually_lem_4] with i hi hu0 ⟨matrix_eq_zero_lem_168, _⟩
  have hc := CoreArithmeticNs3990.log_card_le_lem_60 hu0 hi
  have h_dvd_hyp_98 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ matrix_eq_zero_lem_168 (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem convex_measure_eventually_of_log_prime_lem (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.primeDef_32, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.convex_measure_eventually_of_log_sum_lem g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.prime_prop_lem_14.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i matrix_linear_eq_zero_lem_1390 hi
  refine le_of_eq_of_le ?_ (hi ((R.coreArithmeticDef_804 i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.tendsto_prime_iff_lem hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (matrix_linear_eq_zero_lem_1390 _)

theorem convex_measure_eventually_lem_16 (u : convexMeasureDef_58) (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDef_32, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.prime_prop_lem_14.2 ((R.convex_measure_dvd_of_log_lem u hu h0).mono fun _ hp _ => hp)

private theorem card_eventually_of_abs_lem (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.convexMeasureDef_102) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.tendsto_iff_lem_8.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.card_eventually_lem_4, R.card_eventually_lem_2] with i hi ⟨_, hc⟩ hpos
  rw [card_ncard_le_lem_12, div_le_iff₀ hpos] at hi
  have hsub : R.coreArithmeticDef_804 i ⊆ S i ∪ R.IsConvexMeasureIffPred18 {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.card_iff_lem_42.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.coreArithmeticDef_804 i).card : ℝ) ≤ (S i).card + (R.IsConvexMeasureIffPred18 {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem tendsto_log_eq_lem_12 :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have matrix_eq_zero_lem_168 := R.matrix_eq_zero_lem_168.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp matrix_eq_zero_lem_168
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop matrix_eq_zero_lem_168
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((matrix_eq_zero_lem_168.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem convex_measure_eventually_lem_92 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_lt_hyp_1466 : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 h_lt_hyp_1466, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) h_lt_hyp_1466) hm]

theorem tendsto_log_mem_of_abs_lem (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.coreArithmeticDef_804 i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.convexMeasureDef_102) (N : ℕ → ℕ) (hN : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.convexMeasureDef_102 := by
    have val_fld_4070 : ∀ᶠ i in (R.U : Filter ℕ), IsAbelianHeightsLePred24 N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.convex_measure_dvd_of_log_lem (IsAbelianHeightsLePred24 N) hN val_fld_4070] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_le_hyp_860 : ∀ P ∈ S i, P ∈ R.coreArithmeticDef_804 i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, val_fld_2436, val_fld_5392⟩ := CoreArithmeticNs3990.log_disjoint_le_of_prime_lem (S i)
        (fun P hP => R.tendsto_prime_iff_lem (h_le_hyp_860 P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.tendsto_prime_iff_lem (h_le_hyp_860 P hP)).pos)
          (R.matrix_linear_mem_lem_464 (h_le_hyp_860 P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, val_fld_2436, fun _ => val_fld_5392⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 val_fld_2436 val_fld_5392 using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), val_fld_2436,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.card_eventually_lem_4, R.card_eventually_of_abs_lem S hS, R.convex_measure_eventually_lem_92 m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.tendsto_log_eq_lem_12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with i hi
    have h_lt_hyp_1466 : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ h_lt_hyp_1466, sub_mul, div_mul_cancel₀ _ h_lt_hyp_1466.ne']
    linarith [(val_fld_5392 i hi b).1]
  · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (val_fld_5392 i hi b).2

end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
