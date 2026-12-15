module
public import Proofs.ConvexMeasure.FullAbsSumZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1230
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem convex_measure_prop_of_prime_zmod_lem_56 {τ' e : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp h_step_hyp_6812 : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) (heq : ∀ P E, MatrixLinearNs1134 E → yp P E = h_step_hyp_6812 P E) : IsLinearRecurrenceExistsPred2 sc τ' y h_step_hyp_6812 e :=
  fun X hX => ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h X hX) le_rfl fun P _ hP E hE hτ => by
    rw [← heq P E hE]
    exact hP E hE hτ

theorem convex_measure_prop_of_prime_zmod_lem_26 {τ' e : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp h_step_hyp_6812 : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) (heq : ∀ P ∈ sc.ω.S, h_step_hyp_6812 P = yp P) : IsLinearRecurrenceExistsPred2 sc τ' y h_step_hyp_6812 e :=
  fun X hX => ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h X hX) le_rfl fun P hP hQ => by
    rw [heq P hP]
    exact hQ

theorem convex_measure_prop_of_prime_zmod_lem_58 {τ' e e' : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : IsLinearRecurrenceExistsPred2 sc τ' y yp e) (he : e ≤ e') : IsLinearRecurrenceExistsPred2 sc τ' y yp e' :=
  fun X hX => ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h X hX) he fun P _ hQ E hE hτ => (hQ E hE hτ).trans he

theorem convex_measure_le_lem_1942 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hba : b ≤ a) {k : ℕ}
    (hk : (k : ℝ) ≤ 5000 * (a - b)) : (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (-b) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ k ≤ T ^ (a - b) := by
    calc (10 : ℝ) ^ k = (10 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (10 : ℝ) ^ (5000 * (a - b)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ (a - b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow (by positivity) hT (by linarith)
  calc (10 : ℝ) ^ k * T ^ (-a) ≤ T ^ (a - b) * T ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg val_fld_2864.le _)
    _ = T ^ (-b) := by
        rw [← Real.rpow_add val_fld_2864]
        ring_nf

theorem convex_measure_le_lem_2120 {Θ : ℝ} (hΘ : 1 ≤ Θ) {N : ℕ} (h : Θ ^ (729 * N) ≤ sc.T) : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-(N : ℝ)) := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have hpos : 0 < Θ ^ (729 * N) := by positivity
  unfold ConvexMeasureNs1482.tendstoDef
  calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ (729 * N)) ^ (-((1 / 3 : ℝ) ^ 6)) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by norm_num)
    _ = Θ ^ (-(N : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]
        push_cast
        ring_nf

theorem convex_measure_le_lem_2440 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    10 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ 10 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧
      1 / sc.T ≤ 10 * ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h1 := convex_measure_le_lem_1942 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := 1 / 400) (by norm_num) (by norm_num)
  have h2 := convex_measure_le_lem_1942 (k := 1) hT.1 (a := (1 / 3 : ℝ) ^ 5) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  rw [pow_one] at h1 h2
  have h5 : sc.T ^ (-(1 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  rw [Real.rpow_neg val_fld_2864.le, Real.rpow_one] at h5
  have h_step_hyp_6076 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by positivity
  unfold ConvexMeasureNs1482.tendstoDef
  refine ⟨h1, h2, ?_⟩
  rw [one_div]
  linarith

theorem convex_measure_le_lem_3448 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Z x : ℝ} {r : ℕ} (h_eq_hyp_2662 : Z ≤ sc.T ^ (1 / 1000 : ℝ)) (h_lin_indep_hyp_70 : (r : ℝ) ≤ Z)
    (hx0 : 0 ≤ x) (h_step_hyp_54742 : x ≤ Z) : 2 * (((10 * r : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 1 * x)) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_diff_hyp : 0 ≤ Z := hr0.trans h_lin_indep_hyp_70
  have hZ2 : Z ^ 2 ≤ sc.T ^ (1 / 500 : ℝ) := by
    calc Z ^ 2 ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ h_diff_hyp h_eq_hyp_2662 2
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_mul_natCast val_fld_2864.le]; norm_num
  have h_step_hyp_2420 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have h_step_hyp_16344 : sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) = sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have hfin := convex_measure_le_lem_1942 (k := 2) hT.1 (a := 1 / 3 - 1 / 500) (b := (1 / 3 : ℝ) ^ 6) (by norm_num)
    (by norm_num)
  have hm : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := by positivity
  have hp : 0 ≤ sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by positivity
  have hrx : (r : ℝ) * x ≤ Z ^ 2 := by rw [sq]; exact mul_le_mul h_lin_indep_hyp_70 h_step_hyp_54742 hx0 h_diff_hyp
  have key : 2 * (((10 * r : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 1 * x)) = 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) := by
    rw [h_step_hyp_2420]
    push_cast
    ring
  rw [key]
  have h3 := mul_le_mul_of_nonneg_right (hrx.trans hZ2) hm
  calc 20 * ((r : ℝ) * x * sc.T ^ (-(1 / 3 : ℝ))) ≤ 20 * (sc.T ^ (1 / 500 : ℝ) * sc.T ^ (-(1 / 3 : ℝ))) := by
        linarith
    _ = 20 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := by rw [h_step_hyp_16344]
    _ ≤ (10 : ℝ) ^ 2 * sc.T ^ (-(1 / 3 - 1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hp
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := hfin
    _ = ConvexMeasureNs1482.tendstoDef sc 6 := rfl

theorem convex_measure_le_of_log_exp_lem {c : ℕ} {g : CoreArithmeticNs2422} (hW : ArtinGaloisNs1314 c sc g sc.T) (hc : 2 ≤ c) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    {ϖ : ℝ≥0} {i₀ : ℕ} (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) :
    sc.T ≤ (ϖ : ℝ) ∧ (ϖ : ℝ) ≤ sc.G ∧ ∃ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 4 := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, h_le_hyp_7728, h_step_hyp_55652, -, -, -, -, -⟩ := hW
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_hyp_3552).trans hG
  have h_le_hyp_5310 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast le_trans (Nat.le_add_right _ _) hK
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_exp_le_hyp_136 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h_le_hyp_5310 g.val_fld_6058.le)).trans h_le_hyp_7728
  have h_le_hyp_7242 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 hc).trans h_step_hyp_55652
  have hbe : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right (by linarith) h_exp_le_hyp_80
  have h_step_hyp_26376 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_13692 val_fld_2864.le
  have h_le_hyp_1090 : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by
    have hb : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_exp_le_hyp_136 (by linarith)
    have h_eq_hyp_8490 := (pow_le_pow_right₀ h_mem_hyp_3552 (by omega : 1 ≤ c)).trans hG
    rw [pow_one] at h_eq_hyp_8490
    rw [hϖ]
    linarith
  refine ⟨h_le_hyp_1090, h_le_hyp_7598, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (ϖ : ℝ) * sc.G ^ 2)
  have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_7598 (sq_nonneg sc.G)
    exact this.trans (le_of_eq (by ring))
  have val_fld_4290 : 1 ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := le_trans h_le_hyp_13692 sc.polynomial_rings_le_lem_1844
  have h4 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h_le_hyp_64 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
  linarith

theorem convex_measure_lt_lem_84 {c : ℕ} {g : CoreArithmeticNs2422} (hW : ArtinGaloisNs1314 c sc g sc.T) (hc : 1 ≤ c) {r : ℕ} (hr : (r : ℝ) ≤ sc.T) :
    ∀ P ∈ sc.ω.S, r < (P : ℕ) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -, hlo, h_step_hyp_14172, -⟩ := hW
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_step_hyp_61750 := pow_le_pow_right₀ h_mem_hyp_3552 hc
  rw [pow_one] at h_step_hyp_61750
  have h_step_hyp_14712 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_11938 : (r : ℝ) ≤ sc.lo := by linarith
  intro P hP
  have h2 := (h_step_hyp_14172 P hP).1
  have h3 : r ≤ ⌊sc.lo⌋₊ := by
    have : (r : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by rw [← hlo]; exact h_le_hyp_11938
    exact_mod_cast this
  omega

theorem convex_measure_le_lem_1888 {Θ : ℝ} (h_le_hyp_11280 : 100 ≤ Θ) (A : ℕ) :
    1000 * Θ ^ (-((A + 5 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) ∧ Θ ^ (-(A : ℝ)) ≤ 1 := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hu0 : 0 ≤ Θ ^ (-(A : ℝ)) := by positivity
  have core_arithmetic_eq_lem_15176 : Θ ^ (-((A + 5 : ℕ) : ℝ)) = Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹ := by
    rw [show (-((A + 5 : ℕ) : ℝ)) = -(A : ℝ) + -((5 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add h_le_hyp_6660, Real.rpow_neg h_le_hyp_6660.le ((5 : ℕ) : ℝ), Real.rpow_natCast]
  have h_le_hyp_3244 : (1000 : ℝ) ≤ Θ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_11280 5)
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A); linarith)⟩
  rw [core_arithmetic_eq_lem_15176]
  calc 1000 * (Θ ^ (-(A : ℝ)) * (Θ ^ 5)⁻¹) = Θ ^ (-(A : ℝ)) * (1000 / Θ ^ 5) := by ring
    _ ≤ Θ ^ (-(A : ℝ)) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 h_le_hyp_3244) hu0
    _ = Θ ^ (-(A : ℝ)) := mul_one _

end ArtinDedekindLSeries.Full.ConvexMeasureNs1230
