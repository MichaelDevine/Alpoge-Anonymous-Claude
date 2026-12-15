module

public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26
public import Proofs.CoreArithmetic.CoreArithmeticNs1622FieldCoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38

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
  filter_upwards [convex_measure_eventually_lem_86 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem core_arithmetic_eq_lem_12200 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le matrix_eq_zero_lem_168 (by norm_num)).trans (le_abs_self _))

theorem core_arithmetic_eq_lem_5374 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.exp_le_lem_62, core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le matrix_eq_zero_lem_168 (by norm_num)
  have convexMeasureDef_696 := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))
  exact ((core_arithmetic_eq_lem_12200 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (convexMeasureDef_696.congr_left fun i => by simp only [Function.comp]; ring)

theorem core_arithmetic_eq_lem_22988 {s₁ s₂ : convexMeasureDef_58} (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, core_arithmetic_eventually_lem_60 R] with i h₁ h₂ matrix_eq_zero_lem_168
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

variable {S} {E : ℕ → MatrixLinearNs110.WittSubspaceNs624 S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : convexMeasureDef_58}

namespace ConvexMeasureNs544

theorem core_arithmetic_eq_lem_4694 (h : ConvexMeasureNs544 S E N H c) :
    (fun i => ((E i).PolynomialRingsNs1248 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem tendsto_eq_lem_126 (h : ConvexMeasureNs544 S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).PolynomialRingsNs1248 ^ 2 * Real.log (2 * (E i).H * (E i).PolynomialRingsNs1248)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).PolynomialRingsNs1248)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.core_arithmetic_eq_lem_4694.trans (core_arithmetic_eq_lem_12200 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).PolynomialRingsNs1248) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).PolynomialRingsNs1248)
    rw [h.convex_measure_eq_lem_4866, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.core_arithmetic_eq_lem_4694.pow 2).const_mul_left C).mul log)

theorem IsTensorLiouvilleLtPred (h : ConvexMeasureNs544 S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).MatrixLinearNs2764 (primeDef (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (core_arithmetic_eq_lem_25704 _ (h.submoduleZmodDef_2 i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem matrix_linear_eq_lem_11928 (h : ConvexMeasureNs544 S E N H c) (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (E i).PolynomialRingsNs1248 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).MatrixLinearNs2764 (primeDef (s₁ i, s₂ i)) := hs.mono fun i hi => h.IsTensorLiouvilleLtPred hi.1 hi.2.2
  have fin := fun i => MatrixLinearNs110.witt_subspace_eq_lem_3204 (E i).toData2 (E i).fin (primeDef (s₁ i, s₂ i))
  have mean : (fun i => ((E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i))).integrable_integral_eq_of_tendsto_lem) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).convex_measure_ne_zero_lem_170 hi, (E i).sum_eq_lem_2154 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.tendsto_eq_lem_126 S.c₀).add ((h.core_arithmetic_eq_lem_4694.pow 2).mul (core_arithmetic_eq_lem_22988 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.convex_measure_eq_zero_lem_348 (fin i))]
    exact ((S.hA.val_fld_4722 (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, convexMeasureDef_462, statement_type_bridge⟩ := ConvexMeasureNs30.convex_measure_eventually_lem_124 _ (fun i => (E i).PolynomialRingsNs1248)
    (off.mono fun i hi => ⟨fin i, (E i).convex_measure_ne_zero_lem_170 hi ▸ (E i).convex_measure_eq_lem_882 hi.1⟩)
    (h.core_arithmetic_eq_lem_4694.trans (core_arithmetic_le_lem_3606 S)) mean height
  obtain ⟨x, rep⟩ := adm.core_arithmetic_exists_of_abs_lem
    ⟨c, h.range.mono fun i hi => ((convexMeasureDef_462 i).computable_exists_lem_38.abs_le_lem_2132 (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.ConvexMeasureCalculusNs c :=
    ⟨y, rep, h.range.mono fun i hi => (convexMeasureDef_462 i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, ConvexMeasureNs30.ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 bdd⟩, y, rep, statement_type_bridge.mono fun i hi => ⟨hi, convexMeasureDef_462 i⟩⟩
end ConvexMeasureNs544

abbrev MatrixLinearNs108 (s₁ s₂ : convexMeasureDef_58) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev coreArithmeticDef_2430 (N : Fin k → ℤ) (u : Fin k → S.WittSubspaceNs26) (s₁ s₂ : convexMeasureDef_58) : S.WittSubspaceNs26 := fun p =>
  primeDef_4 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => zmodZmodDef_250 (N v : ZMod p.2)) (fun v => u v p) (zmodZmodDef_250 (MatrixLinearNs108 s₁ s₂ p))

theorem prime_ne_zero_of_coprime_lem {u : convexMeasureDef_58} (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDef_32, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.convex_measure_eventually_lem_16 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem zmod_eq_of_inj_lem_24 (R : ConvexMeasureNs2052) (hN : Function.Injective N) :
    ∀ᶠ p in R.primeDef_32, Function.Injective fun v => (N v : ZMod p.2) := by
  have IsMatrixLePred24 : ∀ v w, ∀ᶠ p in R.primeDef_32, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (prime_ne_zero_of_coprime_lem (ConvexMeasureNs2052.abs_eq_lem_138 _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (IsMatrixLePred24 v)] with p hp v w e
  by_contra coeff_ne_zero_of_val_lem
  exact hp v w coeff_ne_zero_of_val_lem (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem ConvexMeasureNs544.zmodZmodDef (h : ConvexMeasureNs544 S E N H c) (hN : Function.Injective N) (h₁ : R.ConvexMeasureNs88 s₁) (h₂ : R.ConvexMeasureNs88 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.CoreArithmeticNs42 y x.1)
    (statement_type_bridge : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).convex_measure_eq_lem_120 (primeDef (s₁ i, s₂ i))) :
    S.PolynomialRingsNs6 x (coreArithmeticDef_2430 N (fun v p => S.A.primeDef_126 p.2 ((E p.1).z v)) s₁ s₂) := by
  choose IsSumPrimeExistsPred2 nonneg sum abelian_heights_eq_lem_3072 using fun i => S.hA.goodReduction (E i)
  have total := ((h.core_arithmetic_eq_lem_4694.const_mul_left 2).mul (h.tendsto_eq_lem_126 S.c₀)).trans_isLittleO (core_arithmetic_eq_lem_5374 S)
  have small := R.convex_measure_eventually_of_log_prime_lem IsSumPrimeExistsPred2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.primeDef_32, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (prime_ne_zero_of_coprime_lem (h₁.add ((ConvexMeasureNs2052.abs_eq_lem_138 (N v)).mul h₂).mvpoly_poly_eq_lem_14)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).PolynomialRingsNs1248 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.core_arithmetic_eq_lem_4694.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendsto_eventually_lem_44 S) |>.congr_left fun i => pow_one _)
  refine (ConvexMeasureNs30.convex_measure_eq_lem_5120 rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_eventually_lem_6)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, zmod_eq_of_inj_lem_24 R hN, prime_ne_zero_of_coprime_lem h₂ (hs.mono fun _ hi => hi.1),
    R.tendsto_eventually_lem_6.eventually statement_type_bridge, R.tendsto_eventually_lem_6.eventually (core_arithmetic_eventually_lem_60 R)] with p small off inj unit statement_type_bridge matrix_eq_zero_lem_168
  have sum_ne_zero_of_abs_lem := core_arithmetic_prop_of_prime_inj_lem (E p.1) (h.submoduleZmodDef_2 p.1) p.2 (fun E' red => (abelian_heights_eq_lem_3072 p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : IsSumPrimeExistsPred2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ matrix_eq_zero_lem_168))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_type_bridge]
  exact sum_ne_zero_of_abs_lem.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end PlacedTensorLiouville.Heights.CoreArithmeticNs1622
