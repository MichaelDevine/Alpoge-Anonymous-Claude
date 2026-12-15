module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs786ConvexMeasureLePart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsSumMem720Part2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open ConvexMeasureNs2052

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {R : ConvexMeasureNs2052} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) R.n} {κ : ℝ}

theorem mvpolyPolyDerivDef_50 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.matrix_eq_zero_lem_168.eventually h)

private theorem tensor_liouville_eventually_lem_24 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.primeDef_32, q (R.J p.1) :=
  R.tendsto_eventually_lem_6.eventually (mvpolyPolyDerivDef_50 h)

theorem core_arithmetic_eventually_lem_88 :
    ∀ᶠ p in R.primeDef_32, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [tensor_liouville_eventually_lem_24 (R := R) (eventually_ge_atTop 1), (R.prime_prop_lem_14 (q :=
      fun p => (p.2 : ℕ) ∈ R.coreArithmeticDef_804 p.1)).2 (R.prime_eventually_lem_12.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.matrix_linear_mem_lem_464 hw h1).2.1, (R.matrix_linear_mem_lem_464 hw h1).2.2.1⟩

theorem core_arithmetic_eventually_lem_70 : ∀ᶠ p in R.primeDef_32, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [tensor_liouville_eventually_lem_24 (R := R) (eventually_ge_atTop 1), core_arithmetic_eventually_lem_88] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem core_arithmetic_eventually_lem_56 (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.primeDef_32,
    ZmodZmodStruct (ζ (R.J p.1) p.2) (ackermannBound (R.J p.1) (Λ (R.J p.1))) (IsPrimeSumMemPred (R.J p.1) (Λ (R.J p.1))) (IsConvexMeasureLePred94 b
        (R.J p.1)) := by
  filter_upwards [tensor_liouville_eventually_lem_24 hT, core_arithmetic_eventually_lem_88] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine sum_mem_lem_720 _ _ (log_le_lem_1144 ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using convex_measure_le_lem_3932

theorem card_le_of_tendsto_lem (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → IsConvexMeasureLePred J * (R.n * ackermannBound J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (IsConvexMeasureLePred94 b J : ℝ) ^ 2 / P ≤
      ε * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => IsConvexMeasureLePred J * R.n * (ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (tendsto_eq_lem_274.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (tendsto_log_eq_lem_32 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 matrix_eq_zero_lem_168 P hP
  have ht := hT.abs_le_lem_2164
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (0 : ℝ) < (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
    have := log_le_lem_1028 (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : IsConvexMeasureLePred J * (R.n * ackermannBound J (Λ J)) ≤ ε / 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
    have e : IsConvexMeasureLePred J * (R.n * ackermannBound J (Λ J)) = IsConvexMeasureLePred J * R.n * (ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) *
        (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have B : c * ((Λ J).card + 1) ^ 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 / P ≤ ε / 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ matrix_eq_zero_lem_168 hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (IsConvexMeasureLePred94 b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  linarith

theorem core_arithmetic_eventually_of_tendsto_lem (hT : ∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (coeff_ne_zero_of_val_lem : α ≠ γ)
    (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.primeDef_32,
      IsPolynomialRingsEqPred228 (ζ (R.J p.1) p.2) (ackermannBound (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := prime_sum_le_lem_16 coeff_ne_zero_of_val_lem a ha k
  filter_upwards [tensor_liouville_eventually_lem_24 hT, core_arithmetic_eventually_lem_88, core_arithmetic_eventually_lem_70, tensor_liouville_eventually_lem_24 (card_le_of_tendsto_lem hT hκ c hε),
    tensor_liouville_eventually_lem_24 (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP h_sum_hyp_8 hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (IsConvexMeasureLePred (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (IsConvexMeasureLePred94 b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (log_le_lem_1144 ht).1 (log_le_lem_1144 ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans convex_measure_le_lem_3932⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, h_sum_hyp_8 _ hJP]

theorem prime_zmod_eventually_lem {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, MatrixLinearNs1134 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.primeDef_32, (card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (MatrixLinearNs370.expDef (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => exp_zmod_exists_lem (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht matrix_eq_zero_lem_168 P y hP0 hP hy
    have h_step_hyp_43616 : Real.exp (Real.log J) = J := Real.exp_log matrix_eq_zero_lem_168
    have convexMeasureDef_116 : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, h_step_hyp_43616]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [tensor_liouville_eventually_lem_24 matrix_linear_mem_of_mvpoly_poly_lem_134, core_arithmetic_eventually_lem_88, R.tendsto_eventually_lem_6.eventually hz.1] with p hb hw hm
  have h_step_hyp_21172 : 0 ≤ z p.1 := (by unfold ConvexMeasureNs2052.logDef_22; positivity : 0 ≤ R.logDef_22 p.1).trans hm
  refine (hle p h_step_hyp_21172).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem core_arithmetic_eq_of_tendsto_log_lem {ι : Type} {l : Filter ι} {J f : ι → ℝ} (matrix_eq_zero_lem_168 : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (IsConvexMeasureLePred94 b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have diff_on_diff_exists_lem_8 := Real.tendsto_log_atTop.comp matrix_eq_zero_lem_168
  filter_upwards [h, diff_on_diff_exists_lem_8.eventually_gt_atTop 0, diff_on_diff_exists_lem_8.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * IsConvexMeasureLePred94 b (J x) := by
      gcongr
      exact convex_measure_le_lem_3932

theorem core_arithmetic_le_lem_4330 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem core_arithmetic_le_lem_5290 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := core_arithmetic_le_lem_4330 ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have polynomial_rings_eq_lem_2330 : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : convexMeasureDef_416} {y : ℕ → A.M.F} {schemes_curves_prop_lem_1272 : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem core_arithmetic_exists_lem_312 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (coreArithmeticDef_2548 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (coreArithmeticDef_2548 i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (coreArithmeticDef_2548 i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem log_prime_eventually_lem (hA : d.IsLogLePred30 c) (hT : ∀ᶠ J in atTop,
    ConvexMeasureNs1294 d b C J (Λ J) (ζ J)) (hz : R.ConvexMeasureNs764 z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (schemes_curves_prop_lem_1272 : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (MatrixLinearNs370.expDef (z
            i) 0) (y i) (schemes_curves_prop_lem_1272 i)
          (err i) := by
  obtain ⟨artin_galois_exists_of_submodule_matrix_lem, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.ConvexMeasureReductionNs2 x.1 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ PrimeStruct70 d c b C (R.J i)
        (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (MatrixLinearNs370.expDef (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [mvpolyPolyDerivDef_50 hT, artin_galois_exists_of_submodule_matrix_lem, hmax, mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      mvpolyPolyDerivDef_50 (eventually_ge_atTop 0)] with i hT artin_galois_exists_of_submodule_matrix_lem hmax hC matrix_eq_zero_lem_168
    have ht := hT.abs_le_lem_2164
    unfold ConvexMeasureNs2052.logDef_22 at artin_galois_exists_of_submodule_matrix_lem
    have h_step_hyp_21172 : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans artin_galois_exists_of_submodule_matrix_lem
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, schemes_curves_prop_lem_1272, err, h1, h2⟩ := hT.convex_measure_exists_lem_72 hA j lo hi (MatrixLinearNs370.exp_abs_le_lem_14 matrix_eq_zero_lem_168 h_step_hyp_21172
        0)
    exact ⟨(y, schemes_curves_prop_lem_1272, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := core_arithmetic_exists_lem_312
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.ConvexMeasureReductionNs2 x.1 ∧
        ConvexMeasureNs2026.ConvexMeasureNs836 x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem polynomial_rings_le_lem (hc : 0 ≤ c) (hκ : Tendsto (fun J => ackermannBound J (Λ J) /
    (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.ConvexMeasureNs764 z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (schemes_curves_prop_lem_1272 i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.matrix_linear_le_lem_4 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have matrix_linear_eq_of_matrix_lem_1076 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
  have h_eq_hyp_4776 := Real.tendsto_log_atTop.comp matrix_linear_eq_of_matrix_lem_1076
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h_eq_hyp_4776)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have MatrixLinearSizeNs : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) := by
    obtain ⟨artin_galois_exists_of_submodule_matrix_lem, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [artin_galois_exists_of_submodule_matrix_lem, hmax, mvpolyPolyDerivDef_50 (eventually_gt_atTop 0)] with i h1 h2 matrix_eq_zero_lem_168
      unfold ConvexMeasureNs2052.logDef_22 at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) matrix_eq_zero_lem_168.le, (div_le_iff₀ matrix_eq_zero_lem_168).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have h_tendsto_hyp_116 : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((tendsto_log_eq_lem_32 _).const_mul 2).add ((tendsto_log_eq_lem_32 _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp matrix_linear_eq_of_matrix_lem_1076)
    · filter_upwards [mvpolyPolyDerivDef_50 (eventually_gt_atTop 0),
        mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i matrix_eq_zero_lem_168 ht
      positivity
    · filter_upwards [mvpolyPolyDerivDef_50 (eventually_gt_atTop 0),
        mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i matrix_eq_zero_lem_168 ht
      have hl : (1 : ℝ) ≤ (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (log_le_lem_1028 ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) matrix_eq_zero_lem_168 (le_mul_of_one_le_left matrix_eq_zero_lem_168.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp matrix_linear_eq_of_matrix_lem_1076)).mul MatrixLinearSizeNs).add h_tendsto_hyp_116
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, mvpolyPolyDerivDef_50 (eventually_gt_atTop 0),
      mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs matrix_eq_zero_lem_168 ht T
  have hl : (0 : ℝ) < (IsConvexMeasureLePred94 b (R.J i) : ℝ) := zero_lt_one.trans_le (log_le_lem_1028 ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem core_arithmetic_eq_of_log_prime_lem (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    PrimeStruct70 d c b C (R.J i) (ackermannBound (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (schemes_curves_prop_lem_1272 i) (err i))
    (defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)} (deriv_norm_eventually_lem : ∀ p,
        MatrixLinearNs1134 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.primeDef_32, (card_abs_prod_le_lem fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.primeDef_126 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
      fun p => (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) := by
  have matrix_linear_eq_of_matrix_lem_1076 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
  have h_eventually_hyp_122 : ∀ᶠ p in R.primeDef_32, (p.2 : ℕ) ∉ schemes_curves_prop_lem_1272 p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_log_eq_lem_16.comp matrix_linear_eq_of_matrix_lem_1076).pow 3).const_mul 2
    have := R.convex_measure_eventually_of_tendsto_card_lem schemes_curves_prop_lem_1272 _ hδ (h.mono fun i hi => hi.val_fld_382)
    exact (R.prime_prop_lem_14 (q := fun p => (p.2 : ℕ) ∉ schemes_curves_prop_lem_1272 p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.primeDef_32, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.convex_measure_eventually_of_log_prime_lem err (h.mono fun i hi => hi.convex_measure_le_lem_1566) defect
  refine core_arithmetic_eq_of_tendsto_log_lem (matrix_linear_eq_of_matrix_lem_1076.comp R.tendsto_eventually_lem_6) ?_
  filter_upwards [R.tendsto_eventually_lem_6.eventually h, core_arithmetic_eventually_lem_88, h_eventually_hyp_122, small, hat,
    tensor_liouville_eventually_lem_24 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    tensor_liouville_eventually_lem_24 (R := R) (tendsto_log_le_lem_18 (b + 5) one_pos), tensor_liouville_eventually_lem_24 (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw h_step_hyp_23802 h_sum_hyp_8 hp ht deriv_coeff_nat_deg_le_lem_6 h_dvd_hyp_98
  have matrix_eq_zero_lem_168 : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at deriv_coeff_nat_deg_le_lem_6
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.convex_measure_le_lem_1566 p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one matrix_eq_zero_lem_168).2 h_dvd_hyp_98
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 h_step_hyp_23802 (E p) (deriv_norm_eventually_lem p) hp).trans (core_arithmetic_le_lem_5290 ht hb he)

theorem convex_measure_prop_lem_20 (hA : d.IsLogLePred30 c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    ConvexMeasureNs1294 d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.ConvexMeasureNs764 z) (j :
        Fin R.n) :
    ∃ (L : convexMeasureDef_416) (y : ℕ → A.M.F) (E : _), R.ConvexMeasureNs40 L z ∧ ConvexMeasureNs1540 d R (fun i => IsConvexMeasureLePred94 b (R.J i)) y ∧
      tendstoDef_26 R.U (fun i => d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.matrix_linear_le_lem_4 z ∧
      R.ConvexMeasureNs1482 (fun _ : Unit => L) E ∧
      (fun p => dist (A.primeDef_126 p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
        fun p => (IsConvexMeasureLePred94 b (R.J p.1) : ℝ) := by
  obtain ⟨y, schemes_curves_prop_lem_1272, err, hy, hs⟩ := log_prime_eventually_lem hA hT hz j
  obtain ⟨g, hg, hle⟩ := polynomial_rings_le_lem hA.nonneg hκ hz hs
  obtain ⟨E, deriv_norm_eventually_lem, hat⟩ := prime_zmod_eventually_lem hz
  have matrix_linear_eq_of_matrix_lem_1076 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.matrix_linear_le_lem_4 z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.matrix_linear_le_lem_4 z)])
  have h_le_hyp_932 : ∀ i, 0 ≤ d.D (y i) := fun i => d.convex_measure_eq_zero_lem_348 (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        mvpolyPolyDerivDef_50 (eventually_gt_atTop 0)]
      with i hi hg hl matrix_eq_zero_lem_168
    have pos : 0 < (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := log_le_lem_1028 (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        mvpolyPolyDerivDef_50 (eventually_ge_atTop M),
      mvpolyPolyDerivDef_50 (tendsto_log_le_lem_18 (2 * b + 2) one_pos)] with i hb hl matrix_eq_zero_lem_168 deriv_coeff_nat_deg_le_lem_6 T
    rw [Real.rpow_one] at deriv_coeff_nat_deg_le_lem_6
    have hJ1 : 1 ≤ R.J i := hM.trans matrix_eq_zero_lem_168
    have sqrtNormIntegralDef : (IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_le_lem_240 hl) 2).trans
        (by rw [← pow_mul]; convert deriv_coeff_nat_deg_le_lem_6 using 2; ring)
    calc _ ≤ M * ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, h_le_hyp_932 i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => MatrixLinearNs370.expDef (z i) 0, y, E, ⟨fun _ i => exp_zmod_eventually_lem (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall deriv_norm_eventually_lem, ?_⟩, core_arithmetic_eq_of_log_prime_lem hb hs defect deriv_norm_eventually_lem hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold ConvexMeasureNs2052.logDef_22 at hi
    rw [ConvexMeasureIndexNs.convex_measure_eq_lem_4870 (exp_zmod_eventually_lem (z i))]
    exact (le_antisymm (convex_measure_le_lem_3542 ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [mvpolyPolyDerivDef_50 (tendsto_log_le_lem_18 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine core_arithmetic_eq_of_tendsto_log_lem matrix_linear_eq_of_matrix_lem_1076 ?_
    filter_upwards [hs, mvpolyPolyDerivDef_50 (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := core_arithmetic_le_lem_4330 hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (h_le_hyp_932 i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (h_le_hyp_932 i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((IsConvexMeasureLePred94 b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, tensor_liouville_eventually_lem_24 (R := R) (eventually_ge_atTop 1)] with p hp matrix_eq_zero_lem_168
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ matrix_eq_zero_lem_168) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
