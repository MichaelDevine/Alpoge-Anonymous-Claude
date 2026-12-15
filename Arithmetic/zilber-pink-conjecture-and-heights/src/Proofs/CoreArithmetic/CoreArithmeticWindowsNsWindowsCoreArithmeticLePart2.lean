module
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208Part3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs786ConvexMeasureLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786LogSumLePart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLePart2

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
open Heights Heights.CombinatoricsGraphNs786 MatrixLinearNs370

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include hη val_fld_128

theorem core_arithmetic_le_lem_3084 : absDef_16 η ≤ η := by
  linarith [Real.add_one_le_exp (absDef_16 η), CombinatoricsGraphNs638.exp_le_lem_554 hη val_fld_128]

theorem core_arithmetic_le_lem_2878 (hx : 0 < x) : lo η x * absDef_16 η ≤ polynomial_rings_prop_lem_12 η x - lo η x := by
  have ratio : polynomial_rings_prop_lem_12 η x = lo η x * Real.exp (absDef_16 η) := by
    rw [absDef_16, Real.exp_log (div_pos (by linarith) (by linarith)), lo, polynomial_rings_prop_lem_12, mul_assoc,
      mul_div_cancel₀ _ (by linarith)]
  rw [ratio]
  nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (absDef_16 η)) (CombinatoricsGraphNs638.convex_measure_le_lem_4258 val_fld_128 hx).le]

theorem sum_le_lem_802 (hx : 0 < x) : polynomial_rings_prop_lem_12 η x ≤ (1 + η) * lo η x := by
  rw [polynomial_rings_prop_lem_12, lo]
  nlinarith [mul_pos (mul_pos hx hη) (by linarith : (0 : ℝ) < 1 - η)]

private theorem core_arithmetic_le_lem_4964 (hx : 0 < x) : lo η x ^ 2 * absDef_16 η ≤ (polynomial_rings_prop_lem_12 η x ^ 2 - lo η x ^ 2) / 2 ∧
    (polynomial_rings_prop_lem_12 η x ^ 2 - lo η x ^ 2) / 2 ≤ (1 + η) ^ 2 * (lo η x ^ 2 * absDef_16 η) := by
  have a₀ := CombinatoricsGraphNs638.convex_measure_le_lem_4258 val_fld_128 hx
  have h₁ := core_arithmetic_le_lem_2878 hη val_fld_128 hx
  have h₂ := CombinatoricsGraphNs638.convex_measure_le_lem_1408 hη val_fld_128 hx
  have h₃ := sum_le_lem_802 hη val_fld_128 hx
  have s₀ := CombinatoricsGraphNs638.convex_measure_le_lem_3348 hη hx
  have w₀ := CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h₁ a₀.le, sq_nonneg (polynomial_rings_prop_lem_12 η x - lo η x)]
  · nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ polynomial_rings_prop_lem_12 η x + lo η x),
      mul_le_mul_of_nonneg_left (show polynomial_rings_prop_lem_12 η x + lo η x ≤ 2 * ((1 + η) * lo η x) by nlinarith)
        (by positivity : (0 : ℝ) ≤ (1 + η) * lo η x * absDef_16 η)]

theorem sum_le_lem_696 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * absDef_16 η ≤ primeSumDef η Λ ∧
      primeSumDef η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * absDef_16 η := by
  rw [primeSumDef, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => core_arithmetic_le_lem_2878 hη val_fld_128 (hΛ l hl), Finset.sum_le_sum fun l hl =>
    (CombinatoricsGraphNs638.convex_measure_le_lem_1408 hη val_fld_128 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_le_lem_578 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * absDef_16 η ≤ sumDef_208 η Λ ∧
      sumDef_208 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * absDef_16 η := by
  rw [sumDef_208, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => (core_arithmetic_le_lem_4964 hη val_fld_128 (hΛ l hl)).1,
    Finset.sum_le_sum fun l hl => (core_arithmetic_le_lem_4964 hη val_fld_128 (hΛ l hl)).2⟩

end Windows

theorem tendsto_eq_lem_266 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ))
    (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + IsConvexMeasureLePred J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have up : Tendsto (fun J => (1 + IsConvexMeasureLePred J) ^ m * (f J / l J)) atTop (𝓝 κ) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add CombinatoricsGraphNs786.tendsto_eq_lem_274).pow m).mul lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim up ?_ ?_
  · exact h.mono fun J matrix_eq_zero_lem_168 => div_le_div_of_nonneg_right matrix_eq_zero_lem_168.1 (hl J)
  · exact h.mono fun J matrix_eq_zero_lem_168 => (div_le_div_of_nonneg_right matrix_eq_zero_lem_168.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include h0 h1 hη val_fld_128

theorem core_arithmetic_eq_lem_16658 (hL : 0 < L) (small : 3 * η < 1 - θ) : (core_arithmetic_prop_of_inj_lem_46 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro e
  have s := abs_sum_le_lem_46 h0 h1 hη val_fld_128 hL
  rw [e, Finset.sum_empty, zero_sub, abs_neg, abs_of_pos (mul_pos (by linarith) hL)] at s
  nlinarith

theorem core_arithmetic_mem_lem_1272 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) :
    ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p := by
  intro l hl μ hμ
  obtain ⟨low, high⟩ := combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 (by linarith) l hl
  have two : 2 < lo η l := by rw [lo]; nlinarith
  exact ⟨two.trans hμ.1, by linarith [hμ.2]⟩

theorem prime_card_le_lem_6 : (core_arithmetic_prop_of_inj_lem_46 θ η L).card * absDef_16 η ≤ 2 := by
  exact (mul_le_mul (card_sum_le_lem_120 h0 h1 hη val_fld_128) (core_arithmetic_le_lem_3084 hη val_fld_128) (CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128)
    (by positivity)).trans_eq (div_mul_cancel₀ 2 hη.ne')

end Side

structure ConvexMeasureNs1612 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (lam : ℝ≥0) (ζ' ζ : SchemesCurvesNs758 W n) : Prop where
  convex_measure_prop_lem_1608 : ZmodZmodStruct ζ' (sumDef_208 η Λ) (primeSumDef η Λ) lam
  exact : PolynomialRingsNs34 ζ' (sumDef_208 η Λ)
  sum_ne_zero_of_abs_lem : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem ConvexMeasureNs1612.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {lam : ℝ≥0} {ζ' ζ val_fld_48 ξ : SchemesCurvesNs758 W n} (h : ConvexMeasureNs1612 η Λ lam ζ' ζ) (e' : @val_fld_48 = @ζ')
    (e : @ξ = @ζ) : ConvexMeasureNs1612 η Λ lam val_fld_48 ξ := by
  subst e' e
  exact h

theorem core_arithmetic_exists_of_prime_card_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ}
    {Λ : Finset ℝ} {𝒥 : ConvexMeasureNs280 W n η Λ} (h : CoreArithmeticPrimeNs 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (card : Λ.card * absDef_16 η ≤ 2) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) : ∃ ζ', ConvexMeasureNs1612 η Λ lam ζ' (absDef_114 𝒥) := by
  obtain ⟨ζ, zeta, exact, sum_ne_zero_of_abs_lem⟩ := h ne sub lam hl
  refine ⟨ζ, zeta, exact, fun E a hE => ?_⟩
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := sum_ne_zero_of_abs_lem E a hE
    _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by ring

theorem prime_exists_lem_32 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A}
    (hB : primeDef_62 d fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n),
      3 ≤ b ∧
      (∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J) ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          ConvexMeasureNs1612 (IsConvexMeasureLePred J) (Λ J) (IsConvexMeasureLePred94 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => IsPrimeSumMemPred J (Λ J) / IsConvexMeasureLePred94 b J) atTop (𝓝 (1 - θ)) := by
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨b, h_mem_hyp_4052, h_ne_zero_hyp_1932⟩ : ∃ b, 3 ≤ b ∧ b₀ ≤ b := ⟨max b₀ 3, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C, hC⟩ := hb₀ b h_ne_zero_hyp_1932
  have hb : b ≠ 0 := by omega
  have abs_le_lem_2164 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have below : ∀ᶠ J : ℝ in atTop, 2 * Real.log J ^ b ≤ J ^ 10 := by
    filter_upwards [tendsto_log_le_lem_18 b one_pos, eventually_ge_atTop (2 : ℝ)] with J h matrix_eq_zero_lem_168
    rw [Real.rpow_one] at h
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ J) (show 2 ≤ 10 by norm_num)]
  let K (P : Nat.Primes) := SchemesCurvesNs758 (p := P) (A.res P) n
  have : ∀ P, Nonempty (K P) := fun P => by
    dsimp only [K, SchemesCurvesNs758]; exact ⟨fun _ _ => Classical.ofNonempty⟩
  let Λ J := core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred J) (Real.log J ^ b)
  have step : ∀ᶠ J : ℝ in atTop, ∃ z : (∀ P, K P) × (∀ P, K P), ConvexMeasureNs1294 d b C J (Λ J) z.1 ∧
        ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
          ConvexMeasureNs1612 (IsConvexMeasureLePred J) (Λ J) (IsConvexMeasureLePred94 b J) (z.2 P) (z.1 P) := by
    filter_upwards [hC, abs_le_lem_2164, (CombinatoricsGraphNs786.tendsto_eq_lem_274.const_mul 3).eventually_lt_const
      (by linarith : (3 : ℝ) * 0 < 1 - θ), (tendsto_log_prime_eq_lem_2 hb).eventually_ge_atTop 27, below]
      with J matrix_eq_zero_lem_168 h3 hs h_eq_hyp_3496 hp
    obtain ⟨val_fld_3528, val_fld_1200⟩ := log_le_lem_1144 h3
    have hL : 0 < Real.log J ^ b := pow_pos (by linarith) b
    have mem := combinatorics_graph_le_lem_624 h0 h1 val_fld_3528 val_fld_1200 hL
    obtain ⟨𝒥, hK, lifts⟩ := matrix_eq_zero_lem_168 (Λ J)
      (fun l hl => ⟨(mem l hl).1, le_trans (by rw [polynomial_rings_prop_lem_12]; nlinarith [(mem l hl).1]) (mem l hl).2⟩)
      (combinatorics_graph_le_lem_764 h0 val_fld_3528 val_fld_1200 hL)
    have pick : ∀ P : Nat.Primes, ∃ z : K P × K P,
        ∀ h h', @z.1 = @absDef_114 _ _ _ _ _ _ _ (𝒥 P h h') ∧ ConvexMeasureNs1612 (IsConvexMeasureLePred J) (Λ J) (IsConvexMeasureLePred94 b J) z.2 z.1 :=
      fun P => by
        by_cases h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
        · obtain ⟨z, hz⟩ := core_arithmetic_exists_of_prime_card_lem (hK P h.1 h.2).2 val_fld_3528.le
            (core_arithmetic_eq_lem_16658 h0 h1 val_fld_3528 val_fld_1200 hL hs)
            (core_arithmetic_mem_lem_1272 h0 h1 val_fld_3528 val_fld_1200 h_eq_hyp_3496 (by linarith [h.1])) (prime_card_le_lem_6 h0 h1 val_fld_3528 val_fld_1200)
            (lam := IsConvexMeasureLePred94 b J) fun l hl => by
              rw [NNReal.coe_natCast]; exact (mem l hl).2.trans convex_measure_le_lem_3932
          exact ⟨(@absDef_114 _ _ _ _ _ _ _ (𝒥 P h.1 h.2), z), fun _ _ => ⟨rfl, hz⟩⟩
        · exact ⟨Classical.ofNonempty, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    choose z hz using pick
    refine ⟨(fun P => (z P).1, fun P => (z P).2), ⟨h3, fun l hl => ⟨by linarith [(mem l hl).1],
      (mem l hl).2⟩, (card_sum_le_lem_120 h0 h1 val_fld_3528 val_fld_1200).trans_eq ?_, 𝒥, fun P h h' => ⟨(hK P h h').1,
      (hz P h h').1⟩, lifts⟩, fun P h h' => (hz P h h').2⟩
    rw [CombinatoricsGraphNs786.IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
  obtain ⟨z, hz⟩ := Filter.skolem.1 step
  refine ⟨b, C, Λ, fun J => (z J).1, fun J => (z J).2, h_mem_hyp_4052, hz, ?_, ?_⟩
  · exact tendsto_eq_of_log_abs_lem hb 2 (f := fun J => ackermannBound J (Λ J))
      (abs_le_lem_2164.mono fun J ht => abs_sum_le_lem_138 h0 h1 (log_le_lem_1144 ht).1 (log_le_lem_1144 ht).2
        (pow_pos (by linarith) b))
  · simpa only [pow_one] using tendsto_eq_of_log_abs_lem hb 1 (f := fun J => IsPrimeSumMemPred J (Λ J))
      (abs_le_lem_2164.mono fun J ht => by
        simpa only [pow_one] using abs_sum_le_lem_46 h0 h1 (log_le_lem_1144 ht).1 (log_le_lem_1144 ht).2
          (pow_pos (by linarith) b))

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
