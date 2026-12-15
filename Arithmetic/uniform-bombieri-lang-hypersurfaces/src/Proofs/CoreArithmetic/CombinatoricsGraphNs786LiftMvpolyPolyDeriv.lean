module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs786ConvexMeasureLe
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsSumMem720

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open ConvexMeasureNs2052

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {R : ConvexMeasureNs2052} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) R.n} {κ : ℝ}

theorem mvpolyPolyDerivDef_50 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendsto_abs_eventually_lem_2.eventually h

theorem core_arithmetic_eventually_lem_88 :
    ∀ᶠ p in R.primeDef_32, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.prime_prop_lem_14]
  filter_upwards [R.prime_eventually_lem_12, R.tendsto_eq_lem_588.eventually (mvpolyPolyDerivDef_50 (eventually_ge_atTop 1))] with p h matrix_eq_zero_lem_168 _
  exact ⟨(R.matrix_linear_mem_lem_464 h matrix_eq_zero_lem_168).2.1, (R.matrix_linear_mem_lem_464 h matrix_eq_zero_lem_168).2.2.1⟩

theorem core_arithmetic_eventually_lem_70 : ∀ᶠ p in R.primeDef_32, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [core_arithmetic_eventually_lem_88, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 (eventually_ge_atTop 1))] with p h matrix_eq_zero_lem_168
  exact (le_self_pow₀ matrix_eq_zero_lem_168 (by norm_num)).trans h.1

theorem core_arithmetic_eventually_lem_56 (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.primeDef_32,
    ZmodZmodStruct (ζ (R.J p.1) p.2) (ackermannBound (R.J p.1) (Λ (R.J p.1))) (IsPrimeSumMemPred (R.J p.1) (Λ (R.J p.1))) (IsConvexMeasureLePred94 b (R.J p.1)) := by
  filter_upwards [core_arithmetic_eventually_lem_88, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 hT)] with p coreArithmeticDef_804 h
  obtain ⟨𝒥, hζ, -⟩ := h.IsAbsExistsPred204
  have := sum_mem_lem_720 (𝒥 p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2) (IsConvexMeasureLePred94 b (R.J p.1)) (log_le_lem_1144 h.abs_le_lem_2164)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans convex_measure_le_lem_3932⟩
  rwa [← (hζ p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2).2] at this

theorem card_le_of_tendsto_lem (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → IsConvexMeasureLePred J * (R.n * ackermannBound J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 / P ≤
      ε * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
  have small := (tendsto_eq_lem_274.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_log_eq_lem_32 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le matrix_eq_zero_lem_168 P hP
  have lam := log_le_lem_1028 (b := b) h.abs_le_lem_2164
  have ht := h.abs_le_lem_2164
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (matrix_eq_zero_lem_168.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem core_arithmetic_eventually_of_tendsto_lem (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.primeDef_32,
      IsPolynomialRingsEqPred228 (ζ (R.J p.1) p.2) (ackermannBound (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := prime_sum_le_lem_16 coeff_ne_zero_of_val_lem a ha k
  filter_upwards [core_arithmetic_eventually_lem_88, core_arithmetic_eventually_lem_70, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 (hT.and ((card_le_of_tendsto_lem hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p coreArithmeticDef_804 hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.IsAbsExistsPred204
  have main := hc p.2 _ _ _ (𝒥 p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2) (IsConvexMeasureLePred94 b (R.J p.1)) (hζ _ _ _).1 (log_le_lem_1144 h.abs_le_lem_2164).1
    (log_le_lem_1144 h.abs_le_lem_2164).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans convex_measure_le_lem_3932⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem prime_zmod_eventually_lem {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, MatrixLinearNs1134 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.primeDef_32, (card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (MatrixLinearNs370.expDef (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E deriv_norm_eventually_lem hE using fun p : ℕ × Nat.Primes => exp_zmod_exists_lem (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, deriv_norm_eventually_lem, ?_⟩
  have power : ∀ᶠ p in R.primeDef_32, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logDef_22 p.1) :=
    ConvexMeasureIndexNs.exp_eventually_lem_14 (R := { R with n := R.n + 1 })
  filter_upwards [power, core_arithmetic_eventually_lem_88, R.tendsto_eventually_lem_6.eventually (hz.1.and (hz.tensor_liouville_le_lem_6.and
    (mvpolyPolyDerivDef_50 (eventually_ge_atTop 2))))] with p hp coreArithmeticDef_804 ⟨low, h₀, matrix_eq_zero_lem_168⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans coreArithmeticDef_804.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem core_arithmetic_eq_of_tendsto_log_lem {ι : Type} {l : Filter ι} {J f : ι → ℝ} (matrix_eq_zero_lem_168 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (IsConvexMeasureLePred94 b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_log_eq_lem_16.comp matrix_eq_zero_lem_168).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, matrix_eq_zero_lem_168.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le convex_measure_le_lem_3932 (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem core_arithmetic_le_lem_4330 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem core_arithmetic_le_lem_5290 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [core_arithmetic_le_lem_4330 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : convexMeasureDef_416} {y : ℕ → A.M.F} {schemes_curves_prop_lem_1272 : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem core_arithmetic_exists_lem_312 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (coreArithmeticDef_2548 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (coreArithmeticDef_2548 i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem log_prime_eventually_lem (hA : d.IsLogLePred30 c) (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J)) (hz : R.ConvexMeasureNs764 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (MatrixLinearNs370.expDef (z i) 0) (y i) (schemes_curves_prop_lem_1272 i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := core_arithmetic_exists_lem_312 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.ConvexMeasureReductionNs2 x.1 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (MatrixLinearNs370.expDef (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .mvpoly_poly_eq_lem_20, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _)⟩) (by
    filter_upwards [mvpolyPolyDerivDef_50 hT, hz.1, high, hz.tensor_liouville_le_lem_6, mvpolyPolyDerivDef_50 (eventually_ge_atTop 0),
      mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ matrix_eq_zero_lem_168 hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logDef_22, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.abs_le_lem_2164])).trans low
    obtain ⟨y, schemes_curves_prop_lem_1272, err, hy⟩ := h.convex_measure_exists_lem_72 hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le matrix_eq_zero_lem_168)) (MatrixLinearNs370.exp_abs_le_lem_14 matrix_eq_zero_lem_168 h₀ 0)
    exact ⟨(y, schemes_curves_prop_lem_1272, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem polynomial_rings_le_lem (hc : 0 ≤ c) (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.ConvexMeasureNs764 z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (schemes_curves_prop_lem_1272 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.matrix_linear_le_lem_4 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendsto_abs_eventually_lem_2).mul hz.tendsto_prop_of_matrix_lem
  have matrix_linear_le_lem_536 := (((tendsto_log_eq_lem_32 (2 + b + C)).const_mul 2).add
    ((tendsto_log_eq_lem_32 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendsto_abs_eventually_lem_2
  have both := main.add matrix_linear_le_lem_536
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3), mvpolyPolyDerivDef_50 (eventually_gt_atTop 0)]
    with i hi ht matrix_eq_zero_lem_168 T
  refine (hi.height T).trans ?_
  have lam := log_le_lem_1028 (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (IsConvexMeasureLePred94 b (R.J i) : ℝ)
  have IsCombinatoricsGraphLtPred14 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl IsCombinatoricsGraphLtPred14).trans_eq ?_
  field_simp
  ring

theorem core_arithmetic_eq_of_log_prime_lem (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (schemes_curves_prop_lem_1272 i) (err i))
    (defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)} (deriv_norm_eventually_lem : ∀ p, MatrixLinearNs1134 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.primeDef_32, (card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.primeDef_126 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
      fun p => (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_log_eq_lem_16.comp R.tendsto_abs_eventually_lem_2).pow 3).const_mul 2
  have good : ∀ᶠ p in R.primeDef_32, (p.2 : ℕ) ∉ schemes_curves_prop_lem_1272 p.1 :=
    R.prime_prop_lem_14.2 ((R.convex_measure_eventually_of_tendsto_card_lem schemes_curves_prop_lem_1272 _ share (h.mono fun i hi => hi.val_fld_382)).mono fun _ hp _ => hp)
  refine core_arithmetic_eq_of_tendsto_log_lem (R.tendsto_abs_eventually_lem_2.comp R.tendsto_eventually_lem_6) ?_
  filter_upwards [good, hat, core_arithmetic_eventually_lem_88, R.convex_measure_eventually_of_log_prime_lem err (h.mono fun i hi => hi.convex_measure_le_lem_1566) defect,
    R.tendsto_eventually_lem_6.eventually (h.and (mvpolyPolyDerivDef_50 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((tendsto_log_le_lem_18 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat coreArithmeticDef_804 small ⟨sum, ht, range, matrix_eq_zero_lem_168⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 coreArithmeticDef_804.1 coreArithmeticDef_804.2 good _ (deriv_norm_eventually_lem p) hat).trans (core_arithmetic_le_lem_5290 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.convex_measure_le_lem_1566 p.2
        gcongr
    _ = 1 := by field_simp

theorem convex_measure_prop_lem_20 (hA : d.IsLogLePred30 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.ConvexMeasureNs764 z) (j : Fin R.n) :
    ∃ (L : convexMeasureDef_416) (y : ℕ → A.M.F) (E : _), R.ConvexMeasureNs40 L z ∧ ConvexMeasureNs1540 d R (fun i => IsConvexMeasureLePred94 b (R.J i)) y ∧
      tendstoDef_26 R.U (fun i => d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.matrix_linear_le_lem_4 z ∧
      R.ConvexMeasureNs1482 (fun _ : Unit => L) E ∧
      (fun p => dist (A.primeDef_126 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
        fun p => (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) := by
  have abs_le_lem_2164 := mvpolyPolyDerivDef_50 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, schemes_curves_prop_lem_1272, err, fin, sum⟩ := log_prime_eventually_lem hA hT hz j
  obtain ⟨g, lim, bound⟩ := polynomial_rings_le_lem hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.matrix_linear_le_lem_4 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [abs_le_lem_2164, mvpolyPolyDerivDef_50 (eventually_gt_atTop 0)] with i ht matrix_eq_zero_lem_168
    exact mul_pos (pow_pos (one_pos.trans_le (log_le_lem_1028 ht)) 2) matrix_eq_zero_lem_168
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have h_eventually_hyp_166 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.convex_measure_eq_zero_lem_348 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, abs_le_lem_2164, mvpolyPolyDerivDef_50 (eventually_ge_atTop K), mvpolyPolyDerivDef_50 (eventually_ge_atTop 1),
      mvpolyPolyDerivDef_50 (tendsto_log_le_lem_18 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ matrix_eq_zero_lem_168 lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_le_lem_240 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.convex_measure_eq_zero_lem_348 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num)
  obtain ⟨E, deriv_norm_eventually_lem, hat⟩ := prime_zmod_eventually_lem hz
  refine ⟨fun i => MatrixLinearNs370.expDef (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto_eq_lem_214 R.U h_eventually_hyp_166) lim height, ⟨.of_forall deriv_norm_eventually_lem, ?_⟩,
    core_arithmetic_eq_of_log_prime_lem hb sum defect deriv_norm_eventually_lem hat⟩
  · exact convex_measure_prop_lem_1602 (fun i => exp_zmod_eventually_lem _) hz
      (convex_measure_eq_lem_7270.mono' (.of_forall fun _ => convex_measure_le_lem_3812 _ _) (hz.tensor_liouville_le_lem_6.mono fun _ => convex_measure_le_lem_3542))
  · refine .of_bound' ?_
    filter_upwards [abs_le_lem_2164, mvpolyPolyDerivDef_50 (tendsto_log_le_lem_18 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine core_arithmetic_eq_of_tendsto_log_lem R.tendsto_abs_eventually_lem_2 ?_
    filter_upwards [sum, abs_le_lem_2164] with i hi ht
    linarith [hi.mean, core_arithmetic_le_lem_4330 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [h_eventually_hyp_166, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine ConvexMeasureIndexNs.convex_measure_eq_lem_7324 (isBigO_refl _ _) (fun _ => ConvexMeasureIndexNs.convex_measure_le_lem_3616 _) ?_
    filter_upwards [hat, R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 (eventually_ge_atTop 1))] with p hp matrix_eq_zero_lem_168
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ matrix_eq_zero_lem_168) (by norm_num))
end Lift

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
