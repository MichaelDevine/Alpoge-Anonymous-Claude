module

public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1622
open CoreArithmeticNs1618
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {k : ℕ}

structure ConvexMeasureNs544 (E : ℕ → MatrixLinearNs110.WittSubspaceNs624 S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  submoduleZmodDef_2 : ∀ i v, (E i).submoduleZmodDef_2 v = coreArithmeticDef_22 (N v)
  adm : ∀ v, S.ConvexMeasureNs1540 fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).PolynomialRingsNs1248 : ℝ) ≤ c * S.lam i
  convex_measure_eq_lem_4866 : ∀ i, (E i).H = H

theorem core_arithmetic_eventually_lem (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [convex_measure_eventually_lem_86 S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem core_arithmetic_eq_lem_12200 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem core_arithmetic_eq_lem_5374 :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have h_eq_hyp_7962 : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.tendsto_abs_eventually_lem_2
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) h_eq_hyp_7962
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i le one
  have convexMeasureDef_696 : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem core_arithmetic_eq_lem_22988 {s₁ s₂ : convexMeasureDef_58} (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, core_arithmetic_eventually_lem_60 R] with i e₁ e₂ one
  have submodule_mem_lem_284 : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (submodule_mem_lem_284 _ (by simp))) (e₂.trans (submodule_mem_lem_284 _ (by simp)))

variable {S} {E : ℕ → MatrixLinearNs110.WittSubspaceNs624 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : convexMeasureDef_58}

namespace ConvexMeasureNs544

theorem core_arithmetic_eq_lem_4694 (h : ConvexMeasureNs544 S E N H c) :
    (fun i => ((E i).PolynomialRingsNs1248 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem tendsto_eq_lem_126 (h : ConvexMeasureNs544 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).PolynomialRingsNs1248 ^ 2 * Real.log (2 * (E i).H * (E i).PolynomialRingsNs1248)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).PolynomialRingsNs1248)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.core_arithmetic_eq_lem_4694.trans (core_arithmetic_eq_lem_12200 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).PolynomialRingsNs1248) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).PolynomialRingsNs1248)
    rw [one_mul, h.convex_measure_eq_lem_4866, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.core_arithmetic_eq_lem_4694.pow 2).const_mul_left C).mul log)

theorem IsTensorLiouvilleLtPred (h : ConvexMeasureNs544 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).MatrixLinearNs2764 (primeDef (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [primeDef] using congrArg Prod.snd e
  · have hg : (E i).g v = matrixMatrixDef_262 ℚ (coreArithmeticDef_22 (N v)) := by rw [(E i).cast v, h.submoduleZmodDef_2 i v]
    show (E i).matrix_linear_prop_of_mvpoly_poly_lem_16 v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [core_arithmetic_eq_lem_25704 (E i).toData2 hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem matrix_linear_eq_lem_11928 (h : ConvexMeasureNs544 S E N H c) (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (E i).PolynomialRingsNs1248 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).MatrixLinearNs2764 (primeDef (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.IsTensorLiouvilleLtPred hi.1 hi.2.2
  have fin : ∀ i, S.A.ConvexMeasureReductionNs2 ((E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i))) := fun i =>
    MatrixLinearNs110.witt_subspace_eq_lem_3204 (E i).toData2 (E i).fin _
  have mean : (fun i => ((E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i))).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).convex_measure_ne_zero_lem_170 hi, (E i).sum_eq_lem_2154 hi.1]
  have height : (fun i => S.d.D ((E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.tendsto_eq_lem_126 S.c₀).add ((h.core_arithmetic_eq_lem_4694.pow 2).mul (core_arithmetic_eq_lem_22988 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.val_fld_4722 (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, convexMeasureDef_462, statement_type_bridge⟩ := ConvexMeasureNs30.convex_measure_eventually_lem_124 _ (fun i => (E i).PolynomialRingsNs1248)
    (off.mono fun i hi => ⟨fin i, (E i).convex_measure_ne_zero_lem_170 hi ▸ (E i).toData2.convex_measure_eq_lem_882 hi.1⟩)
    (h.core_arithmetic_eq_lem_4694.trans (core_arithmetic_le_lem_3606 S)) mean height
  obtain ⟨x, rep⟩ := adm.core_arithmetic_exists_of_abs_lem ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((convexMeasureDef_462 i).computable_exists_lem_38.abs_le_lem_2132 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.ConvexMeasureCalculusNs c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (convexMeasureDef_462 i).core_arithmetic_le_lem_78 (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, ConvexMeasureNs30.ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 bdd⟩, y, rep, ?_⟩
  filter_upwards [statement_type_bridge] with i hi
  exact ⟨hi, convexMeasureDef_462 i⟩

end ConvexMeasureNs544

abbrev MatrixLinearNs108 (s₁ s₂ : convexMeasureDef_58) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev coreArithmeticDef_2430 (N : Fin k → ℤ) (u : Fin k → S.WittSubspaceNs26) (s₁ s₂ : convexMeasureDef_58) : S.WittSubspaceNs26 := fun p =>
  primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => zmodZmodDef_250 (N v : ZMod p.2)) (fun v => u v p)
    (zmodZmodDef_250 (MatrixLinearNs108 s₁ s₂ p))

theorem prime_ne_zero_of_coprime_lem {u : convexMeasureDef_58} (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDef_32, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.convex_measure_eventually_lem_16 u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem zmod_eq_of_inj_lem_24 (R : ConvexMeasureNs2052) (hN : Function.Injective N) :
    ∀ᶠ p in R.primeDef_32, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.primeDef_32, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | matrixDetDef_36
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [prime_ne_zero_of_coprime_lem (ConvexMeasureNs2052.abs_eq_lem_138 _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne matrixDetDef_36))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra matrixDetDef_36
  exact hp v w matrixDetDef_36 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem ConvexMeasureNs544.zmodZmodDef (h : ConvexMeasureNs544 S E N H c) (hN : Function.Injective N) (h₁ : R.ConvexMeasureNs88 s₁)
    (h₂ : R.ConvexMeasureNs88 s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.CoreArithmeticNs42 y x.1) (statement_type_bridge : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i))) :
    S.PolynomialRingsNs6 x (coreArithmeticDef_2430 N (fun v p => S.A.primeDef_126 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose IsSumPrimeExistsPred2 prime_sum_le_lem_24 h_step_hyp_14694 h_step_hyp_4498 using fun i => S.hA.goodReduction (E i)
  have total := ((h.core_arithmetic_eq_lem_4694.const_mul_left 2).mul (h.tendsto_eq_lem_126 S.c₀)).trans_isLittleO
    (core_arithmetic_eq_lem_5374 S)
  have small := R.convex_measure_eventually_of_log_prime_lem IsSumPrimeExistsPred2 (.of_forall prime_sum_le_lem_24) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (h_step_hyp_14694 i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.primeDef_32, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    prime_ne_zero_of_coprime_lem (by convert h₁.add ((ConvexMeasureNs2052.abs_eq_lem_138 (N v)).mul h₂).mvpoly_poly_eq_lem_14 using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).PolynomialRingsNs1248 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.core_arithmetic_eq_lem_4694.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendsto_eventually_lem_44 S)
  refine (ConvexMeasureNs30.convex_measure_eq_lem_5120 rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.tendsto_eventually_lem_6)
  filter_upwards [small, eventually_all.2 unit, zmod_eq_of_inj_lem_24 R hN,
    prime_ne_zero_of_coprime_lem h₂ (hs.mono fun _ hi => hi.1), R.tendsto_eventually_lem_6.eventually statement_type_bridge,
    R.tendsto_eventually_lem_6.eventually (core_arithmetic_eventually_lem_60 R)] with p h_step_hyp_47216 hunit hinj hs₂ h_step_hyp_50286 one
  have sum_ne_zero_of_abs_lem := core_arithmetic_prop_of_prime_inj_lem (E p.1) (h.submoduleZmodDef_2 p.1) p.2
    (fun E' h_exp_le_hyp_114 => (h_step_hyp_4498 p.1 p.2 E' h_exp_le_hyp_114).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, h_step_hyp_50286]
  exact sum_ne_zero_of_abs_lem.trans ((mul_le_of_le_one_right (by positivity) (h_step_hyp_47216.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
