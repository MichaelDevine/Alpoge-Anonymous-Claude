module

public import Proofs.Measure.MeasureTendstoEventually8
public import Proofs.Matrix.MatrixAlgHomZmodLe
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureIntegralFilter2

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
  filter_upwards [aux_le_lem_6335 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem filter_lem_8 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hi aux_sym_5952
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le aux_sym_5952 (by norm_num)).trans (le_abs_self _))

theorem filter_lem_5 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hi aux_sym_5952
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le aux_sym_5952 (by norm_num)
  have aux_sym_8728 := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (AuxNs6363.tendsto_filter_lem_9 (R := R))
  exact ((filter_lem_8 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (aux_sym_8728.congr_left fun i => by simp only [Function.comp]; ring)

theorem filter_lem_26 {s₁ s₂ : auxDef_283} (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, aux_le_lem_4201 R] with i h₁ h₂ aux_sym_5952
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → aux_sym_279.AuxNs3693 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : auxDef_283}

namespace AuxNs1832

theorem filter_lem_2 (h : AuxNs1832 S E N H c) :
    (fun i => ((E i).aux_sym_5734 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem filter_lem_3 (h : AuxNs1832 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).aux_sym_5734 ^ 2 * Real.log (2 * (E i).H * (E i).aux_sym_5734)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).aux_sym_5734)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filter_lem_2.trans (filter_lem_8 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).aux_sym_5734) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).aux_sym_5734)
    rw [h.aux_sym_7207, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filter_lem_2.pow 2).const_mul_left C).mul log)

theorem aux_sym_90 (h : AuxNs1832 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).aux_sym_10349 (aux_sym_154 (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (aux_eq_lem_16584 _ (h.aux_sym_9587 i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem aux_lem_28258 (h : AuxNs1832 S E N H c) (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.aux_sym_96 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)) ∧ aux_sym_10033.AuxNs2652 (y i) (E i).aux_sym_5734 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).aux_sym_10349 (aux_sym_154 (s₁ i, s₂ i)) := hs.mono fun i hi => h.aux_sym_90 hi.1 hi.2.2
  have fin := fun i => aux_sym_279.aux_lem_29929 (E i).toAuxStruct29 (E i).fin (aux_sym_154 (s₁ i, s₂ i))
  have mean : (fun i => ((E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i))).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).aux_eq_lem_13012 hi, (E i).sum_eq_lem_765 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.filter_lem_3 S.c₀).add ((h.filter_lem_2.pow 2).mul (filter_lem_26 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))]
    exact ((S.hA.fld_2069 (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, aux_sym_5829, aux_sym_1626⟩ := AuxStruct10.eventually_filter_eq_lem_32 _ (fun i => (E i).aux_sym_5734)
    (off.mono fun i hi => ⟨fin i, (E i).aux_eq_lem_13012 hi ▸ (E i).aux_lem_3719 hi.1⟩)
    (h.filter_lem_2.trans (filter_lem_14 S)) mean height
  obtain ⟨x, rep⟩ := adm.aux_lem_93
    ⟨c, h.range.mono fun i hi => ((aux_sym_5829 i).aux_sym_7862.aux_sym_9458 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.AuxNs1071 c :=
    ⟨y, rep, h.range.mono fun i hi => (aux_sym_5829 i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, AuxStruct10.AuxNs1071.aux_sym_939 bdd⟩, y, rep, aux_sym_1626.mono fun i hi => ⟨hi, aux_sym_5829 i⟩⟩
end AuxNs1832

abbrev AuxNs336 (s₁ s₂ : auxDef_283) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev aux_sym_9212 (N : Fin k → ℤ) (u : Fin k → S.aux_sym_122) (s₁ s₂ : auxDef_283) : S.aux_sym_122 := fun p =>
  aux_decl_254 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => algHomZmodDef_7 (N v : ZMod p.2)) (fun v => u v p) (algHomZmodDef_7 (AuxNs336 s₁ s₂ p))

theorem aux_ne_zero_lem_7 {u : auxDef_283} (hu : R.AuxNs408 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterComapDef, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.eventually_of_filter_lem u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem aux_injective_lem_356 (R : AuxNs6363) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterComapDef, Function.Injective fun v => (N v : ZMod p.2) := by
  have aux_sym_6434 : ∀ v w, ∀ᶠ p in R.filterComapDef, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (aux_ne_zero_lem_7 (AuxNs6363.aux_lem_2524 _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (aux_sym_6434 v)] with p hp v w e
  by_contra aux_sym_8036
  exact hp v w aux_sym_8036 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem AuxNs1832.aux_sym_27 (h : AuxNs1832 S E N H c) (hN : Function.Injective N) (h₁ : R.AuxNs408 s₁) (h₂ : R.AuxNs408 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.aux_sym_96 y x.1)
    (aux_sym_1626 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).aux_sym_347 (aux_sym_154 (s₁ i, s₂ i))) :
    S.aux_sym_22 x (aux_sym_9212 N (fun v p => S.A.auxDef_6224 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose aux_sym_3986 nonneg sum aux_sym_10411 using fun i => S.hA.goodReduction (E i)
  have total := ((h.filter_lem_2.const_mul_left 2).mul (h.filter_lem_3 S.c₀)).trans_isLittleO (filter_lem_5 S)
  have small := R.eventually_le_of_filter_log_lem aux_sym_3986 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterComapDef, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (aux_ne_zero_lem_7 (h₁.add ((AuxNs6363.aux_lem_2524 (N v)).mul h₂).aux_sym_191)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).aux_sym_5734 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filter_lem_2.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (aux_sym_9372 S) |>.congr_left fun i => pow_one _)
  refine (AuxStruct10.aux_lem_22726 rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_filter_lem_3)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, aux_injective_lem_356 R hN, aux_ne_zero_lem_7 h₂ (hs.mono fun _ hi => hi.1),
    R.tendsto_filter_lem_3.eventually aux_sym_1626, R.tendsto_filter_lem_3.eventually (aux_le_lem_4201 R)] with p small off inj unit aux_sym_1626 aux_sym_5952
  have aux_sym_3679 := zmod_dist_le_lem_17 (E p.1) (h.aux_sym_9587 p.1) p.2 (fun E' red => (aux_sym_10411 p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : aux_sym_3986 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ aux_sym_5952))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), aux_sym_1626]
  exact aux_sym_3679.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end aux_sym_4249.AuxNs1028.AuxNs2799
