module
public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeSum208
public import Proofs.CoreArithmetic.CombinatoricsGraphNs786ConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs786LogSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs638WindowsConvexMeasureLe

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
open Heights Heights.CombinatoricsGraphNs786 MatrixLinearNs370

section Windows
variable {η x : ℝ} {Λ : Finset ℝ} (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include hη val_fld_128

theorem core_arithmetic_le_lem_3084 : absDef_16 η ≤ η := by linarith [Real.add_one_le_exp (absDef_16 η), CombinatoricsGraphNs638.exp_le_lem_554 hη val_fld_128]

theorem core_arithmetic_le_lem_2878 (hx : 0 < x) : lo η x * absDef_16 η ≤ polynomial_rings_prop_lem_12 η x - lo η x := by
  have pos : 0 < 1 - η / 4 := by linarith
  have log := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + η / 2) pos)
  refine (mul_le_mul_of_nonneg_left log (CombinatoricsGraphNs638.convex_measure_le_lem_4258 val_fld_128 hx).le).trans_eq ?_
  rw [lo, polynomial_rings_prop_lem_12, mul_sub, mul_assoc, mul_div_cancel₀ _ pos.ne', mul_one]

theorem sum_le_lem_802 (hx : 0 < x) : polynomial_rings_prop_lem_12 η x ≤ (1 + η) * lo η x := by
  rw [lo, polynomial_rings_prop_lem_12, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le

theorem sum_le_lem_696 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l * absDef_16 η ≤ primeSumDef η Λ ∧ primeSumDef η Λ ≤ (1 + η) * ∑ l ∈ Λ, lo η l * absDef_16 η := by
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun l hl => core_arithmetic_le_lem_2878 hη val_fld_128 (hΛ l hl),
    Finset.sum_le_sum fun l hl => (CombinatoricsGraphNs638.convex_measure_le_lem_1408 hη val_fld_128 (hΛ l hl)).trans_eq (mul_assoc _ _ _)⟩

theorem sum_le_lem_578 (hΛ : ∀ l ∈ Λ, 0 < l) :
    ∑ l ∈ Λ, lo η l ^ 2 * absDef_16 η ≤ sumDef_208 η Λ ∧ sumDef_208 η Λ ≤ (1 + η) ^ 2 * ∑ l ∈ Λ, lo η l ^ 2 * absDef_16 η := by
  rw [Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun l hl => ?_, Finset.sum_le_sum fun l hl => ?_⟩
  all_goals
    have pos := CombinatoricsGraphNs638.convex_measure_le_lem_4258 val_fld_128 (hΛ l hl)
    have le := CombinatoricsGraphNs638.convex_measure_le_lem_3348 hη (hΛ l hl)
    rw [show (polynomial_rings_prop_lem_12 η l ^ 2 - lo η l ^ 2) / 2 = (polynomial_rings_prop_lem_12 η l + lo η l) / 2 * (polynomial_rings_prop_lem_12 η l - lo η l) by ring]
  · rw [sq, mul_assoc]
    exact mul_le_mul (by linarith) (core_arithmetic_le_lem_2878 hη val_fld_128 (hΛ l hl)) (mul_nonneg pos.le (CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128))
      (by linarith)
  · refine (mul_le_mul (show _ ≤ (1 + η) * lo η l by linarith [sum_le_lem_802 hη val_fld_128 (hΛ l hl)])
      (CombinatoricsGraphNs638.convex_measure_le_lem_1408 hη val_fld_128 (hΛ l hl)) (by linarith) (by positivity)).trans_eq (by ring)
end Windows

theorem tendsto_eq_lem_266 {f g l : ℝ → ℝ} {κ : ℝ} (m : ℕ) (hl : ∀ J, 0 ≤ l J)
    (lim : Tendsto (fun J => f J / l J) atTop (𝓝 κ)) (h : ∀ᶠ J in atTop, f J ≤ g J ∧ g J ≤ (1 + IsConvexMeasureLePred J) ^ m * f J) :
    Tendsto (fun J => g J / l J) atTop (𝓝 κ) := by
  have above := ((tendsto_eq_lem_274.const_add 1).pow m).mul lim
  rw [add_zero, one_pow, one_mul] at above
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim above (h.mono fun J matrix_eq_zero_lem_168 => ?_) (h.mono fun J matrix_eq_zero_lem_168 => ?_)
  · exact div_le_div_of_nonneg_right matrix_eq_zero_lem_168.1 (hl J)
  · exact (div_le_div_of_nonneg_right matrix_eq_zero_lem_168.2 (hl J)).trans_eq (mul_div_assoc _ _ _)

section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (val_fld_128 : η < 1 / 4)
include h0 h1 hη val_fld_128

theorem core_arithmetic_eq_lem_16658 (hL : 0 < L) (small : 3 * η < 1 - θ) : (core_arithmetic_prop_of_inj_lem_46 θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := abs_sum_le_lem_46 h0 h1 hη val_fld_128 hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem core_arithmetic_mem_lem_1272 (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ core_arithmetic_prop_of_inj_lem_46 θ η L, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p := by
  intro l hl
  obtain ⟨low, high⟩ := combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [lo]
  nlinarith

theorem prime_card_le_lem_6 : (core_arithmetic_prop_of_inj_lem_46 θ η L).card * absDef_16 η ≤ 2 :=
  (mul_le_mul (card_sum_le_lem_120 h0 h1 hη val_fld_128) (core_arithmetic_le_lem_3084 hη val_fld_128) (CombinatoricsGraphNs638.log_exp_le_lem_174 hη val_fld_128) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

structure ConvexMeasureNs1612 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} (η : ℝ) (Λ : Finset ℝ) (lam : ℝ≥0)
    (ζ' ζ : SchemesCurvesNs758 W n) : Prop where
  convex_measure_prop_lem_1608 : ZmodZmodStruct ζ' (sumDef_208 η Λ) (primeSumDef η Λ) lam
  exact : PolynomialRingsNs34 ζ' (sumDef_208 η Λ)
  sum_ne_zero_of_abs_lem : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
    MatrixLinearNs1134 (fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ √(2 * n) * η * (∑ q, (a q : ℝ)) * lam

theorem ConvexMeasureNs1612.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {lam : ℝ≥0}
    {ζ' ζ val_fld_48 ξ : SchemesCurvesNs758 W n} (h : ConvexMeasureNs1612 η Λ lam ζ' ζ) (e' : @val_fld_48 = @ζ') (e : @ξ = @ζ) : ConvexMeasureNs1612 η Λ lam val_fld_48 ξ := by
  subst e' e
  exact h

theorem core_arithmetic_exists_of_prime_card_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
    {𝒥 : ConvexMeasureNs280 W n η Λ} (h : CoreArithmeticPrimeNs 𝒥) (hη : 0 ≤ η) (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p)
    (card : Λ.card * absDef_16 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, polynomial_rings_prop_lem_12 η l ≤ lam) : ∃ ζ', ConvexMeasureNs1612 η Λ lam ζ' (absDef_114 𝒥) := by
  obtain ⟨ζ', convex_measure_prop_lem_1608, exact, sum_ne_zero_of_abs_lem⟩ := h ne sub lam hl
  refine ⟨ζ', convex_measure_prop_lem_1608, exact, fun E a hE => le_of_sq_le_sq ((sum_ne_zero_of_abs_lem E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

theorem prime_exists_lem_32 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (hB : primeDef_62 d fun p _ _ _ 𝒥 => CoreArithmeticPrimeNs (p := p) 𝒥) (n : ℕ)
    {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) :
    ∃ (b C : ℕ) (Λ : ℝ → Finset ℝ) (ζ ζ' : ℝ → ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n), 3 ≤ b ∧
      (∀ᶠ J in atTop, ConvexMeasureNs1294 d b C J (Λ J) (ζ J) ∧ ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        ConvexMeasureNs1612 (IsConvexMeasureLePred J) (Λ J) (IsConvexMeasureLePred94 b J) (ζ' J P) (ζ J P)) ∧
      Tendsto (fun J => ackermannBound J (Λ J) / (IsConvexMeasureLePred94 b J : ℝ) ^ 2) atTop (𝓝 ((1 - θ ^ 2) / 2)) ∧
      Tendsto (fun J => IsPrimeSumMemPred J (Λ J) / IsConvexMeasureLePred94 b J) atTop (𝓝 (1 - θ)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB n 10 2 le_rfl
  obtain ⟨C, hC⟩ := hb₀ (max b₀ 3) (le_max_left _ _)
  have hb : 3 ≤ max b₀ 3 := le_max_right _ _
  set b := max b₀ 3
  set Λ : ℝ → Finset ℝ := fun J => core_arithmetic_prop_of_inj_lem_46 θ (IsConvexMeasureLePred J) (Real.log J ^ b)
  have abs_le_lem_2164 := Real.tendsto_log_atTop.eventually_ge_atTop 3
  have small : ∀ᶠ J in atTop, 3 * IsConvexMeasureLePred J < 1 - θ :=
    (tendsto_eq_lem_274.const_mul 3).eventually_lt_const (by linarith)
  have val_fld_4452 : ∀ᶠ J in atTop, ∃ ζ : (∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n, ConvexMeasureNs1294 d b C J (Λ J) ζ.1 ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        ConvexMeasureNs1612 (IsConvexMeasureLePred J) (Λ J) (IsConvexMeasureLePred94 b J) (ζ.2 P) (ζ.1 P) := by
    filter_upwards [hC, abs_le_lem_2164, small, tendsto_log_le_lem_18 b one_pos, eventually_ge_atTop 2]
      with J IsAbsExistsPred204 ht small range matrix_eq_zero_lem_168
    obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 ht
    have hL : 0 < Real.log J ^ b := by positivity
    have mem := combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 hL
    have pos : ∀ l ∈ Λ J, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
    obtain ⟨𝒥, hKN, lifts⟩ := IsAbsExistsPred204 (Λ J) (fun l hl => ⟨(mem l hl).1,
      le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (combinatorics_graph_le_lem_764 h0 hη val_fld_128 hL)
    have low : 27 ≤ Real.log J ^ b :=
      le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
    have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
      rw [Real.rpow_one] at range
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
    choose ζ' coreArithmeticDef_1396 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
      core_arithmetic_exists_of_prime_card_lem (hKN P h.1 h.2).2 hη.le (core_arithmetic_eq_lem_16658 h0 h1 hη val_fld_128 hL small)
        (core_arithmetic_mem_lem_1272 h0 h1 hη val_fld_128 low (high.trans h.1)) (prime_card_le_lem_6 h0 h1 hη val_fld_128) (lam := IsConvexMeasureLePred94 b J)
        fun l hl => (mem l hl).2.trans convex_measure_le_lem_3932
    refine ⟨(fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then absDef_114 (𝒥 P h.1 h.2) else fun _ _ => 0,
      fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0),
      ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (card_sum_le_lem_120 h0 h1 hη val_fld_128).trans_eq ?_, 𝒥,
        fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
    · rw [IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · refine (coreArithmeticDef_1396 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  have : ∀ _ : ℝ, Nonempty ((∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) ×
      ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n) := fun _ => ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ => 0⟩
  obtain ⟨ζ, hζ⟩ := val_fld_4452.choice
  refine ⟨b, C, Λ, fun J => (ζ J).1, fun J => (ζ J).2, hb, hζ,
    tendsto_eq_of_log_abs_lem (by omega) 2 (abs_le_lem_2164.mono fun J ht => ?_), ?_⟩
  · exact abs_sum_le_lem_138 h0 h1 (log_le_lem_1144 ht).1 (log_le_lem_1144 ht).2 (by positivity)
  · simpa only [pow_one] using tendsto_eq_of_log_abs_lem (b := b) (by omega) 1 (f := fun J => IsPrimeSumMemPred J (Λ J))
      (abs_le_lem_2164.mono fun J ht => by
        simpa only [pow_one] using abs_sum_le_lem_46 h0 h1 (log_le_lem_1144 ht).1 (log_le_lem_1144 ht).2 (by positivity))

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
