module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart4
import Proofs.CoreArithmetic.HeightsLogPrimeIff
import Proofs.MatrixLinear.HeightsMatrixLinearLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
private theorem convex_measure_le_lem_1882 (τ : S.matrixLinearDef_14.ConvexMeasureNs) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_log_le_lem_10.2 dist_nonneg).trans (τ.prop_fld_466 ⟨0, hm⟩)

private theorem disjoint_abs_exists_lem_2 (τ : S.matrixLinearDef_14.ConvexMeasureNs) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [ConvexMeasureNs1562.ConvexMeasureNs.bound, hm]
  · exact mul_nonneg (by positivity) (S.convex_measure_le_lem_1882 τ hm)

private theorem disjoint_exists_lem_52 (τ : S.matrixLinearDef_14.ConvexMeasureNs) :
    ∃ (g : ProjectiveVarieties) (I : Fin τ.m → ℕ → Finset CombinatoricsGraphNs16) (n : Fin τ.m → S.PolynomialRingsNs1702),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.ConvexMeasureNs1742 (τ.u k) (n k) ∧
        S.IsConvexMeasureExistsPred2 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ coreArithmeticDef_100 (τ.u k i), ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.core_arithmetic_exists_lem_412 (τ.ok k)
    (fun i => (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n IsMvpolyPolyCardExistsPred10 e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨IsMvpolyPolyCardExistsPred10 k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem tendsto_eventually_lem_30 (τ : S.matrixLinearDef_14.ConvexMeasureNs) : ∃ ν : ℕ → MatrixLinearNs110.ConvexMeasureNs S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.CoreArithmeticNs42 y x.1 → Tendsto (fun i => S.d.logSumDef_14 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.wittSubspaceDef_534 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧
      ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.logSumDef_14 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [ConvexMeasureNs62.convex_measure_eq_zero_lem_158, ConvexMeasureNs1562.ConvexMeasureNs.wittSubspaceDef_534] using (ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1
    · filter_upwards [hy, S.convex_measure_eventually_lem_100] with i hi pos
      simp only [ConvexMeasureNs62.convex_measure_eq_zero_lem_158, ConvexMeasureNs1562.ConvexMeasureNs.bound, hm]
      have := S.d.convex_measure_eq_zero_lem_348 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.disjoint_exists_lem_52 τ
  choose ν core_arithmetic_eq_lem_17920 mem matrix_linear_nonempty_lem_12 sum using fun i =>
    prime_coprime_sum_exists_lem hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (log_prime_iff_lem.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have core_arithmetic_eq_of_prime_lem_4 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.lin_indep_submodule_disjoint_exists_lem h
    have lim := (ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendsto_log_sum_mem_lem (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [core_arithmetic_eq_of_prime_lem_4] with i hi
    rw [ConvexMeasureNs62.logSumDef_14, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.convex_measure_le_lem_1882 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.log_sum_eventually_lem (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.prop_fld_466 k).trans_lt ha)
    filter_upwards [hy, size, S.core_arithmetic_eventually_lem_84, S.log_le_lem_544 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, matrix_eq_zero_lem_168, _⟩ err
    have matrixLinearDef_1370 := S.hA.val_fld_6558 τ.m (fun k => I k i) (g i) (ν i) (core_arithmetic_eq_lem_17920 i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => matrix_linear_nonempty_lem_12 i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [matrix_linear_nonempty_lem_12 i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem matrixLinearDef_1370 (τ : S.matrixLinearDef_14.ConvexMeasureNs) (x : S.X) : -S.D x + τ.wittSubspaceDef_534 x ≤ τ.bound * norm_integral_eq_of_measurable_lem x := by
  obtain ⟨ν, -, lim, bound⟩ := S.tendsto_eventually_lem_30 τ
  obtain ⟨y, hy, least⟩ := S.convex_measure_exists_lem_158 x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.core_arithmetic_eventually_lem_122 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.core_arithmetic_eventually_lem_84] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.wittSubspaceDef_534 x) ≤ τ.bound * (norm_integral_eq_of_measurable_lem x + ε) + ε := fun ε hε => by
    have norm := S.core_arithmetic_eventually_of_tendsto_lem_4 hy.tendsto_eq_lem_524.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (norm_integral_eq_of_measurable_lem x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.convex_measure_eventually_lem_100] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (norm_integral_eq_of_measurable_lem x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem convex_measure_eq_lem_7514 {a c : ℕ → ℕ} (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c)) (h : ∀ i, a i ≤ c i) : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem coprime_eventually_lem {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c)) : ∀ (τ : S.matrixLinearDef_14.ConvexMeasureNs) (A₀ A₁ : ℝ≥0) (z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.core_arithmetic_eq_lem_244 A₀ → z₁ ∈ S.core_arithmetic_eq_lem_244 A₀ → core_arithmetic_eq_of_matrix_lem_184 ∈ S.core_arithmetic_eq_lem_244 A₀ → y ∈ S.core_arithmetic_eq_lem_244 A₁ →
    -S.D y + τ.wittSubspaceDef_534 y + S.convexMeasureDef_136 a y z₀ + S.convexMeasureDef_136 b y z₁ + S.convexMeasureDef_136 c y core_arithmetic_eq_of_matrix_lem_184 + S.logDef_82 a c y z₀ ≤
      (CoreArithmeticNs226.fin c).depth R * (norm_integral_eq_of_measurable_lem y * (S.CoreArithmeticNs3092 z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 + norm_integral_eq_of_measurable_lem y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.wittSubspaceDef_534 z₀) + (S.D z₁ - τ.wittSubspaceDef_534 z₁) + (S.D core_arithmetic_eq_of_matrix_lem_184 - τ.wittSubspaceDef_534 core_arithmetic_eq_of_matrix_lem_184)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ core_arithmetic_eq_of_matrix_lem_184 y core_arithmetic_eq_of_prime_lem_4 b₀ b₁ bi h_eq_hyp_7280
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.tendsto_eventually_lem_30 τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.convex_measure_exists_lem_448 b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.convex_measure_exists_lem_448 b₁
  obtain ⟨IsMvpolyPolyMvpolyLePred2, sum_le_lem_556, matrixLinearDef_166, ii⟩ := S.convex_measure_exists_lem_448 bi
  obtain ⟨w, rw, primeSpectrumIdealPrimeSpectrumDef_10, IsSumEqZeroPred24⟩ := S.convex_measure_exists_lem_448 h_eq_hyp_7280
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendsto_eq_lem_392 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendsto_eq_lem_392 A₁
  have int : ∀ i v, ConvexMeasureNs2026.ConvexMeasureNs836 (![x₀ i, x₁ i, IsMvpolyPolyMvpolyLePred2 i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (IsSumEqZeroPred24 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.ConvexMeasureReductionNs2 (![x₀ i, x₁ i, IsMvpolyPolyMvpolyLePred2 i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, sum_le_lem_556.1.fin i, rw.1.fin i]
  choose h' core_arithmetic_le_lem_5908 convex_measure_eq_lem_2568 h_step_hyp_51302 core_arithmetic_le_lem_226 using fun i =>
    matrix_linear_le_of_coprime_lem_14 S.hA.val_fld_4254 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 core_arithmetic_eq_of_prime_lem_4] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendsto_eq_lem_396 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.core_arithmetic_eventually_of_tendsto_lem_4 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.core_arithmetic_eventually_of_tendsto_lem_4 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_eq_lem_308 (convex_measure_eq_lem_7514 hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_eq_lem_308 (convex_measure_eq_lem_7514 hc hbc) rw r₁)).add (S.tendsto_eq_lem_308 hc rw sum_le_lem_556)).add real
  have right := (hc.tendsto_log_le_lem_10.1.mul ((rw.tendsto_eq_lem_524.2.1.mul ((S.tendsto_eq_lem_454 r₀ r₁ sum_le_lem_556).add rw.tendsto_eq_lem_524.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim core_arithmetic_eq_of_matrix_lem_184 IsMvpolyPolyMvpolyLePred2 sum_le_lem_556))
  rw [e₀, e₁, matrixLinearDef_166] at right
  rw [primeSpectrumIdealPrimeSpectrumDef_10] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.core_arithmetic_eventually_of_tendsto_lem_4 total (lt_add_of_pos_right _ hε)
    have matrixLinearDef_1370 := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.core_arithmetic_eventually_lem_84,
        R.core_arithmetic_eventually_lem_122 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ matrix_eq_zero_lem_168
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨core_arithmetic_le_lem_5908 i, convex_measure_eq_lem_2568 i, by linarith, (h_step_hyp_51302 i).trans hi⟩)
    filter_upwards [matrixLinearDef_1370, off, range, S.log_le_lem_1068 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.core_arithmetic_eventually_lem_84]
      with i matrixLinearDef_1370 off range err ⟨hl, matrix_eq_zero_lem_168, _⟩
    have := core_arithmetic_le_lem_226 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [det_eq_lem_342]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.disjoint_abs_exists_lem_2 τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.matrix_linear_le_lem_4 (fun i => Real.log (c i)) * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.1 * (_ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.1) + _) + _ + _
  linarith

end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
