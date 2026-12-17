module

public import Proofs.Measure.MeasurableMeasureSubgroup
import Proofs.Measure.MeasureTendstoEventually12
import Proofs.Prime.PrimeLogSqrt
import Proofs.Prime.PrimeExpLogLe2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs6363
variable (R : AuxNs6363)

theorem eventually_filter_le_lem_82 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.aux_sym_3054 i).card := by
  filter_upwards [R.aux_sym_5952.eventually_ge_atTop (361 ^ 2)] with i hi
  have aux_sym_5952 : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ aux_sym_5952
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : aux_sym_1256.AuxStruct286.primeFinsetDef_8 ⌊R.J i ^ 10⌋₊ ⊆ R.aux_sym_3054 i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.aux_sym_3054 i).card :=
    (aux_sym_1256.AuxStruct286.card_le_lem_62 hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) aux_sym_5952]

private theorem eventually_filter_le_lem_72 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.aux_sym_3054 i).card :=
  (tendsto_filter_lem_9.eventually_ge_atTop 1).and (R.eventually_filter_le_lem_82.filter_mono R.hU)

private theorem eventually_filter_lt_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.aux_sym_3054 i).card := by
  filter_upwards [R.eventually_filter_le_lem_72] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem prime_lem_8 {i P : ℕ} (h : P ∈ R.aux_sym_3054 i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem tendsto_nhds_iff_lem_4 {A : Set (ℕ × ℕ)} : A ∈ R.aux_sym_1167 ↔ Tendsto (R.aux_sym_182 A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def aux_sym_8767 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.aux_sym_3054 i).filter fun P => (i, P) ∉ A

private theorem aux_iff_lem_1728 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.aux_sym_8767 A i ↔ P ∈ R.aux_sym_3054 i ∧ (i, P) ∉ A := by
  simp [aux_sym_8767]

private theorem aux_lem_25677 (A : Set (ℕ × ℕ)) (i : ℕ) : R.aux_sym_182 A i = ((R.aux_sym_8767 A i).card : ℝ) / (R.aux_sym_3054 i).card := by
  rw [aux_sym_182, ← Set.ncard_coe_finset (R.aux_sym_8767 A i)]
  simp only [← R.aux_iff_lem_1728, Finset.setOfPred_mem]

private theorem aux_le_lem_1687 (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.aux_sym_182 A i := by
  unfold aux_sym_182
  positivity

private theorem mem_of_eventually_filter_lem_2 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.aux_sym_3054 i, (i, P) ∈ A) :
    A ∈ R.aux_sym_1167 := by
  refine R.tendsto_nhds_iff_lem_4.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have h_step_43945 : R.aux_sym_8767 A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.aux_iff_lem_1728.1 hP).2 (hi P (R.aux_iff_lem_1728.1 hP).1)
  simp [aux_lem_25677, h_step_43945]

instance : R.aux_sym_1167.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.aux_sym_182 ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendsto_nhds_iff_lem_4.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.aux_sym_182 ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.eventually_filter_lt_lem_4.mono fun i hi => ?_)
    have h_step_43945 : R.aux_sym_8767 ∅ i = R.aux_sym_3054 i := Finset.ext fun P => by simp [aux_iff_lem_1728]
    rw [aux_lem_25677, h_step_43945, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.filterComapDef.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.aux_sym_1167 :=
    R.mem_of_eventually_filter_lem_2 (Eventually.of_forall fun _ _ hP => R.prime_lem_8 hP)
  obtain ⟨p, h_step_47421, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h_step_47421⟩

theorem tendsto_filter_lem_16 : Tendsto Prod.fst R.aux_sym_1167 (R.U : Filter ℕ) := fun _ hS =>
  R.mem_of_eventually_filter_lem_2 (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_filter_lem_3 : Tendsto Prod.fst R.filterComapDef (R.U : Filter ℕ) := R.tendsto_filter_lem_16.comp tendsto_comap

theorem eventually_mem_lem_5 : ∀ᶠ p in R.aux_sym_1167, p.2 ∈ R.aux_sym_3054 p.1 := R.mem_of_eventually_filter_lem_2 (Eventually.of_forall fun _ _ hP => hP)

theorem aux_lem_5941 {i P : ℕ} (h : P ∈ R.aux_sym_3054 i) (aux_sym_5952 : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have aux_sym_10764 : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.prime_lem_8 h, Nat.ceil_le.1 h1, aux_sym_10764, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := aux_sym_10764.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem prime_eventually_iff_lem {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterComapDef, q p) ↔ ∀ᶠ p in R.aux_sym_1167, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [filterComapDef, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem eventually_of_tendsto_nhds_lem_3 (aux_sym_8494 : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((aux_sym_8494 i).card : ℝ) ≤ δ i * (R.aux_sym_3054 i).card) :
    ∀ᶠ p in R.aux_sym_1167, p.2 ∉ aux_sym_8494 p.1 := by
  refine R.tendsto_nhds_iff_lem_4.2 (squeeze_zero' (Eventually.of_forall (R.aux_le_lem_1687 _)) ?_ hδ)
  filter_upwards [h, R.eventually_filter_lt_lem_4] with i hi hpos
  rw [aux_lem_25677, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.aux_iff_lem_1728.1 hP).2

private theorem eventually_of_filter_finset_lem (aux_sym_8494 : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((aux_sym_8494 i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.aux_sym_1167, p.2 ∉ aux_sym_8494 p.1 := by
  refine R.eventually_of_tendsto_nhds_lem_3 aux_sym_8494 (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendsto_filter_lem_9) ?_
  filter_upwards [h, R.eventually_filter_le_lem_72] with i hi h_step_3053
  have aux_sym_5952 : 0 < R.J i := zero_lt_one.trans_le h_step_3053.1
  calc ((aux_sym_8494 i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.aux_sym_3054 i).card := mul_le_mul_of_nonneg_left h_step_3053.2 (by positivity)

theorem eventually_filter_mem_lem_4 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.aux_sym_1167) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167 ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.aux_sym_1167 := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, h_step_29987⟩ := aux_lem_28873 R.U R.hU (fun n i => R.aux_sym_182 (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.tendsto_nhds_iff_lem_4.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.aux_sym_3054 i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.tendsto_nhds_iff_lem_4.2 (squeeze_zero' (Eventually.of_forall (R.aux_le_lem_1687 _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [h_step_29987] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [aux_lem_25677, aux_lem_25677]
    congr 3
    ext P
    simp +contextual [aux_iff_lem_1728]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem eventually_le_of_filter_log_lem_2 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.aux_sym_3054 i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.aux_sym_1167, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have h_step_44751 := R.eventually_of_filter_finset_lem (fun i => (R.aux_sym_3054 i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.eventually_filter_le_lem_72] with i hi h_step_3053
    have aux_sym_5952 : 0 < R.J i := zero_lt_one.trans_le h_step_3053.1
    refine (AuxNs6862.card_le_of_prime_log_lem _ (fun _ => R.prime_lem_8) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [h_step_3053.1, by norm_num])
  filter_upwards [h_step_44751, R.eventually_mem_lem_5] with p hp h_step_3053
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨h_step_3053, hlt⟩)

theorem aux_lem_7048 (u : auxDef_283) (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.aux_sym_1167, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_step_44751 := R.eventually_of_filter_finset_lem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.eventually_filter_le_lem_72] with i hi aux_sym_8036 h_step_3053
    refine (AuxNs6862.card_le_lem_128 aux_sym_8036 hi).trans ?_
    have aux_sym_5952 : R.J i ≤ R.J i ^ 8 := le_self_pow₀ h_step_3053.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) aux_sym_5952 (zero_le_one.trans h_step_3053.1) (abs_nonneg C)])
  filter_upwards [h_step_44751, R.eventually_mem_lem_5, R.tendsto_filter_lem_16.eventually h0] with p hp h_step_3053 aux_sym_8036 hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.prime_lem_8 h_step_3053, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 aux_sym_8036⟩)

theorem eventually_le_of_filter_log_lem (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.filterComapDef, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.aux_sym_3054 i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i aux_sym_8999 hi
    refine le_trans (le_of_eq ?_) (hi ((R.aux_sym_3054 i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.prime_lem_8]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (aux_sym_8999 P)]
  refine R.prime_eventually_iff_lem.2 ((R.eventually_le_of_filter_log_lem_2 g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem eventually_of_filter_lem (u : auxDef_283) (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterComapDef, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.prime_eventually_iff_lem.2 ((R.aux_lem_7048 u hu h0).mono fun _ hp _ => hp)

private theorem eventually_filter_le_of_finset_lem_2 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.aux_sym_1167) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.tendsto_nhds_iff_lem_4.1 hS).eventually_le_const one_half_pos, R.eventually_filter_lt_lem_4, R.eventually_filter_le_lem_72]
    with i hi hpos h_step_3053
  rw [aux_lem_25677, div_le_iff₀ hpos] at hi
  set T := R.aux_sym_8767 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.aux_sym_3054 i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.aux_iff_lem_1728.2 ⟨hP, hn⟩)
  have hcard : ((R.aux_sym_3054 i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [h_step_3053.2]

private theorem tendsto_nhds_lem_107 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have aux_sym_5417 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_filter_lem_9
  refine Tendsto.congr' ?_ (by simpa using hconst.add (aux_sym_5417.const_mul 10))
  filter_upwards [tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem eventually_filter_le_lem_76 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1, tendsto_filter_lem_9.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem finset_lem_9 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.aux_sym_3054 i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.aux_sym_1167)
    (N : ℕ → ℕ) (hN : R.AuxNs408 (aux_sym_2745 N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.aux_sym_1167 := by
    filter_upwards [hm, R.aux_lem_7048 (aux_sym_2745 N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have aux_sym_3753 : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_step_3053 : ∀ P ∈ S i, P ∈ R.aux_sym_3054 i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have aux_sym_5417 : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.prime_lem_8 (h_step_3053 P hP)).pos) (R.aux_lem_5941 (h_step_3053 P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, h_step_42243⟩ := AuxNs6862.log_finset_le_of_prime_lem_5 (S i) (fun P hP => R.prime_lem_8 (h_step_3053 P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL aux_sym_5417 m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => h_step_42243⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj h_step_42243 using aux_sym_3753
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have aux_sym_398 : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.eventually_filter_le_lem_72, R.eventually_filter_le_lem_76 m w, R.eventually_filter_le_of_finset_lem_2 S hS] with i aux_sym_5952 h_step_4520 hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le aux_sym_5952.1
    obtain ⟨h1, h2⟩ := h_step_42243 i aux_sym_5952.1 (h_step_4520.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendsto_nhds_lem_107.const_sub w)
    tendsto_const_nhds (aux_sym_398.mono fun _ h => h.1) (aux_sym_398.mono fun _ h => h.2)

end AuxNs6363

end aux_sym_4249.AuxNs1028
