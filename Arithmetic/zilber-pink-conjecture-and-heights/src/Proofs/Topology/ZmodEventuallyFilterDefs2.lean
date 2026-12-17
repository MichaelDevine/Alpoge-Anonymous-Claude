module

public import Proofs.Measure.MeasureTendstoEventually25
public import Proofs.Matrix.MatrixAlgHomZmodLe4
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureIntegralFilter9

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2799
open AuxNs2793
variable {R : AuxNs6363} (S : AuxStruct10 R) {k : ℕ}

structure AuxNs1832 (E : ℕ → aux_sym_279.AuxNs3693 S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  aux_sym_9587 : ∀ i v, (E i).aux_sym_9587 v = aux_sym_118 (N v)
  adm : ∀ v, S.aux_sym_7570 fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).aux_sym_5734 : ℝ) ≤ c * S.lam i
  aux_sym_7207 : ∀ i, (E i).H = H

theorem aux_le_lem_28 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [aux_le_lem_6335 S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem filter_lem_8 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem filter_lem_5 :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have h_step_45767 : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.tendsto_filter_lem_9
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) h_step_45767
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i le one
  have aux_sym_8728 : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem filter_lem_26 {s₁ s₂ : auxDef_283} (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, aux_le_lem_4201 R] with i e₁ e₂ one
  have aux_sym_6938 : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (aux_sym_6938 _ (by simp))) (e₂.trans (aux_sym_6938 _ (by simp)))

variable {S} {E : ℕ → aux_sym_279.AuxNs3693 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : auxDef_283}

namespace AuxNs1832

theorem filter_lem_2 (h : AuxNs1832 S E N H c) :
    (fun i => ((E i).aux_sym_5734 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem filter_lem_3 (h : AuxNs1832 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).aux_sym_5734 ^ 2 * Real.log (2 * (E i).H * (E i).aux_sym_5734)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).aux_sym_5734)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.filter_lem_2.trans (filter_lem_8 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).aux_sym_5734) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).aux_sym_5734)
    rw [one_mul, h.aux_sym_7207, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.filter_lem_2.pow 2).const_mul_left C).mul log)

theorem aux_sym_90 (h : AuxNs1832 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).aux_sym_10349 (aux_sym_154 (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [aux_sym_154] using congrArg Prod.snd e
  · have hg : (E i).g v = aux_sym_9362 ℚ (aux_sym_118 (N v)) := by rw [(E i).cast v, h.aux_sym_9587 i v]
    show (E i).aux_sym_378 v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [aux_eq_lem_16584 (E i).toAuxStruct29 hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem aux_lem_28258 (h : AuxNs1832 S E N H c) (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)) ∧ aux_sym_10033.AuxNs2652 (y i) (E i).aux_sym_5734 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).aux_sym_10349 (aux_sym_154 (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.aux_sym_90 hi.1 hi.2.2
  have fin : ∀ i, S.A.AuxNs1526 ((E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i))) := fun i =>
    aux_sym_279.aux_lem_29929 (E i).toAuxStruct29 (E i).fin _
  have mean : (fun i => ((E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i))).aux_sym_181) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).aux_eq_lem_13012 hi, (E i).sum_eq_lem_765 hi.1]
  have height : (fun i => S.d.D ((E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.filter_lem_3 S.c₀).add ((h.filter_lem_2.pow 2).mul (filter_lem_26 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.fld_2069 (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, aux_sym_5829, aux_sym_1626⟩ := AuxStruct10.eventually_filter_eq_lem_32 _ (fun i => (E i).aux_sym_5734)
    (off.mono fun i hi => ⟨fin i, (E i).aux_eq_lem_13012 hi ▸ (E i).toAuxStruct29.aux_lem_3719 hi.1⟩)
    (h.filter_lem_2.trans (filter_lem_14 S)) mean height
  obtain ⟨x, rep⟩ := adm.aux_lem_93 ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((aux_sym_5829 i).aux_sym_7862.aux_sym_9458 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.AuxNs1071 c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (aux_sym_5829 i).aux_sym_224 (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, AuxStruct10.AuxNs1071.aux_sym_939 bdd⟩, y, rep, ?_⟩
  filter_upwards [aux_sym_1626] with i hi
  exact ⟨hi, aux_sym_5829 i⟩

end AuxNs1832

abbrev AuxNs336 (s₁ s₂ : auxDef_283) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev aux_sym_9212 (N : Fin k → ℤ) (u : Fin k → S.aux_sym_122) (s₁ s₂ : auxDef_283) : S.aux_sym_122 := fun p =>
  aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => algHomZmodDef_7 (N v : ZMod p.2)) (fun v => u v p)
    (algHomZmodDef_7 (AuxNs336 s₁ s₂ p))

theorem aux_ne_zero_lem_7 {u : auxDef_283} (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterComapDef, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.eventually_of_filter_lem u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem aux_injective_lem_356 (R : AuxNs6363) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterComapDef, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.filterComapDef, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | aux_sym_3482
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [aux_ne_zero_lem_7 (AuxNs6363.aux_lem_2524 _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne aux_sym_3482))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra aux_sym_3482
  exact hp v w aux_sym_3482 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem AuxNs1832.aux_sym_27 (h : AuxNs1832 S E N H c) (hN : Function.Injective N) (h₁ : R.AuxNs408 s₁)
    (h₂ : R.AuxNs408 s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.aux_sym_96 y x.1) (aux_sym_1626 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i))) :
    S.aux_sym_22 x (aux_sym_9212 N (fun v p => S.A.auxDef_6224 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose aux_sym_3986 aux_sym_9086 h_step_12947 h_step_3946 using fun i => S.hA.goodReduction (E i)
  have total := ((h.filter_lem_2.const_mul_left 2).mul (h.filter_lem_3 S.c₀)).trans_isLittleO
    (filter_lem_5 S)
  have small := R.eventually_le_of_filter_log_lem aux_sym_3986 (.of_forall aux_sym_9086) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (h_step_12947 i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.filterComapDef, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    aux_ne_zero_lem_7 (by convert h₁.add ((AuxNs6363.aux_lem_2524 (N v)).mul h₂).aux_sym_191 using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).aux_sym_5734 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.filter_lem_2.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (aux_sym_9372 S)
  refine (AuxStruct10.aux_lem_22726 rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.tendsto_filter_lem_3)
  filter_upwards [small, eventually_all.2 unit, aux_injective_lem_356 R hN,
    aux_ne_zero_lem_7 h₂ (hs.mono fun _ hi => hi.1), R.tendsto_filter_lem_3.eventually aux_sym_1626,
    R.tendsto_filter_lem_3.eventually (aux_le_lem_4201 R)] with p h_step_41736 hunit hinj hs₂ h_step_44515 one
  have aux_sym_3679 := zmod_dist_le_lem_17 (E p.1) (h.aux_sym_9587 p.1) p.2
    (fun E' h_step_42058 => (h_step_3946 p.1 p.2 E' h_step_42058).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, h_step_44515]
  exact aux_sym_3679.trans ((mul_le_of_le_one_right (by positivity) (h_step_41736.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end aux_sym_4249.AuxNs1028.AuxNs2799
