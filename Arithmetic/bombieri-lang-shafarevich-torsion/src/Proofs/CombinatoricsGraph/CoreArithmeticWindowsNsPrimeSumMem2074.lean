module
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs638InjZmodEq
import Proofs.ConvexMeasure.TensorLiouvilleNs26ConvexMeasure824

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
open Heights CoreArithmeticNs3666

theorem sum_mem_lem_2074 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Heights.mass_2 n κ a = Heights.mass_2 n 1 a * κ := by
  simp only [Heights.mass_2, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem core_arithmetic_eq_lem_22922 {ζ : SchemesCurvesNs758 W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : ZmodZmodStruct ζ κ κ₁ l) {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ n 1 x y * a y) * κ := by
  rw [← convex_measure_eq_zero_lem_266, h.gram E a a hE]
  simp only [Finset.sum_mul, TensorLiouvilleNs26.core_arithmetic_eq_lem_4392 σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem combinatorics_graph_eq_of_zmod_lem_62 {ζ ζ' : SchemesCurvesNs758 W n} {κ κ' e δ r : ℝ} {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (sum_ne_zero_of_abs_lem : ∀ E : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => E α ω) → norm_integral_eq_of_measurable_lem (ζ E a) ≤ r)
    (h : IsPolynomialRingsEqPred228 ζ κ α γ a k e) :
    IsPolynomialRingsEqPred228 ζ' κ' α γ a k (e + (Heights.mass_2 n 1 (fun j => a (α, j)) - Heights.mass_2 n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, MatrixLinearNs1134 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem isUnit_one (N v)
  have test := CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE coeff_ne_zero_of_val_lem hβ χ
  have inj : Function.Injective fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v)) := CombinatoricsGraphNs638.inj_zmod_eq_lem.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (sum_ne_zero_of_abs_lem E hE)
  have hr : 0 ≤ r := (convex_measure_eq_zero_lem_728 _).trans (size E hE)
  have log_eq_lem_128 : ∀ E : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => E α ω) → norm_integral_eq_of_measurable_lem (ζ' E a) ≤ norm_integral_eq_of_measurable_lem (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [sum_ne_zero_of_abs_lem E hE, show dist (ζ E a) 0 = norm_integral_eq_of_measurable_lem (ζ E a) from rfl])
  obtain ⟨IsSumZmodLePred8, bound⟩ := sum_le_of_inj_lem_14 W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (zmodZmodDef_250 s)
  have h_eq_hyp_6858 := IsSumZmodLePred8.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (sum_ne_zero_of_abs_lem _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_eq_hyp_6858 bound'
  set h := primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (zmodZmodDef_250 s)
  set h' := primeDef_4 p (fun v => zmodZmodDef_250 (zmodZmodDef_120 (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (zmodZmodDef_250 s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : tensorLiouvilleDef_126 h w - tensorLiouvilleDef_126 h w' ≤ k * r * δ := (convex_measure_le_lem_66 h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ sum_ne_zero_of_abs_lem _ test) dist_nonneg (by positivity))
  have second : tensorLiouvilleDef_126 w' h - tensorLiouvilleDef_126 w' h' ≤ (r + δ) * (k * δ) := (convex_measure_le_lem_66 w' h h').trans
    (mul_le_mul ((log_eq_lem_128 _ test).trans (by linarith [size _ test])) h_eq_hyp_6858 dist_nonneg (by positivity))
  have square : norm_integral_eq_of_measurable_lem (ζ' E a) ^ 2 ≤ norm_integral_eq_of_measurable_lem (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (log_eq_lem_128 E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [convex_measure_eq_lem_500 w' h, convex_measure_eq_lem_500 w' h'] at second
  rw [sum_mem_lem_2074 n κ, sum_mem_lem_2074 n κ] at main
  rw [sum_mem_lem_2074 n κ', sum_mem_lem_2074 n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (S.A.res p.2) R.n}

abbrev IsSumZmodPrimeEventuallyPred (ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.primeDef_32, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), MatrixLinearNs1134 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem zmod_le_lem_10 {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.primeDef_32,
    ∀ E : σ → towerBound → ZMod ((p.2 : ℕ) ^ R.n), (MatrixLinearNs1134 fun ω α => E α ω) → norm_integral_eq_of_measurable_lem (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * matrixMatrixDef_4 σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.tendsto_eq_fld_2.comp R.tendsto_eventually_lem_6).const_mul g).eventually_le_const (lt_add_one _), S.convex_measure_prop_lem_1608,
    TensorLiouvilleNs26.tendsto_eventually_lem_46 (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← core_arithmetic_eq_lem_22922 hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem combinatorics_graph_eventually_of_tendsto_lem {abs_ne_zero_lem_140 : ℕ → ℝ} (lim : Tendsto (fun i => abs_ne_zero_lem_140 i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (coeff_ne_zero_of_val_lem : α ≠ γ) (ha : IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.primeDef_32, IsPolynomialRingsEqPred228 (ζ p) (abs_ne_zero_lem_140 p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := zmod_le_lem_10 S a
  set t := ∑ q, (a q : ℝ)
  set m := Heights.mass_2 R.n 1 (fun j => a (α, j)) - Heights.mass_2 R.n 1 fun j => a (γ, j)
  have matrix_det_eq_lem_112 : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const matrix_det_eq_lem_112).and self_mem_nhdsWithin).exists
  have IsLogPrimeEqPred := ((S.tendsto_eq_fld_2.sub lim).const_mul m).comp R.tendsto_eventually_lem_6
  rw [sub_self, mul_zero] at IsLogPrimeEqPred
  filter_upwards [S.polynomialRingsDef_430 α γ a k _ coeff_ne_zero_of_val_lem ha matrix_det_eq_lem_112, sum_ne_zero_of_abs_lem x hx, size, IsLogPrimeEqPred.eventually_le_const matrix_det_eq_lem_112, TensorLiouvilleNs26.tendsto_eventually_lem_46 (S := S)]
    with p core_arithmetic_eq_lem_15082 sum_ne_zero_of_abs_lem size IsLogPrimeEqPred pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (combinatorics_graph_eq_of_zmod_lem_62 coeff_ne_zero_of_val_lem (fun E => sum_ne_zero_of_abs_lem E a) size core_arithmetic_eq_lem_15082 E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at IsLogPrimeEqPred
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem combinatorics_graph_eq_of_prime_zmod_lem_14 (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [sum_ne_zero_of_abs_lem ε hε, hE] with p sum_ne_zero_of_abs_lem hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (sum_ne_zero_of_abs_lem (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem combinatorics_graph_eq_of_prime_zmod_lem (sum_ne_zero_of_abs_lem : IsSumZmodPrimeEventuallyPred S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → towerBound → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.primeDef_32, MatrixLinearNs1134 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (combinatorics_graph_eq_of_prime_zmod_lem_14 sum_ne_zero_of_abs_lem hE j))

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs
