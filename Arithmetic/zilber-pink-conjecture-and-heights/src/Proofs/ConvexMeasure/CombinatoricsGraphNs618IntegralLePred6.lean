module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsIntegralLePred6 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem convex_measure_le_lem_2394 {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ IsIntegralLePred6 l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem convex_measure_le_lem_990 {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : ConvexMeasureNs1166 l e) : IsIntegralLePred6 l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, h_step_hyp_60530⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, h_step_hyp_60530⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold IsIntegralLePred6
  nlinarith [hle, hint]

def IsLogGaloisLePred (c : ℕ) : Prop :=
  ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀] (e : ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → ConvexMeasureNs1166 l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsWittSubspaceExistsPred156 w ω S l e q₀ B err →
    IsWittSubspaceExistsPred156 w ω S l (convex_measure_eq_lem_5644 k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (convex_measure_eq_lem_5644 k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S)

def IsArtinGaloisLePred144 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G l : ℝ) : Prop :=
  ∀ (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), ConvexMeasureNs1166 l e →
    ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G → err ≤ 1 →
    IsWittSubspaceExistsPred156 w ω S l e q B err → IsWittSubspaceExistsPred156 w ω S l e q' (B + 2 * S ^ 45) (err + 2 / S)

structure MatrixLinearNs708 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l : ℝ) (b cont_deriv_norm_eq_lem_4 K : ℕ) : Prop where
  reg : ConvexMeasureNs2052 ω S G
  PolynomialRingsNs1298 : 3 ≤ K
  CombinatoricsGraphNs258 : (K : ℝ) ≤ L ^ 2
  prop_fld_954 : 100 ≤ L
  matrixLinearDef_298 : Real.log S ≤ L
  log_le_fld_14 : ∀ P ∈ ω.S, Real.log P ≤ L
  prop_fld_1932 : L ^ cont_deriv_norm_eq_lem_4 ≤ S
  prop_fld_1110 : S ^ 60 ≤ l
  prop_fld_1360 : l ^ 2 ≤ G
  artinGaloisDef_1300 : ∀ P ∈ ω.S, l ^ 2 ≤ P
  prop_fld_976 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * L
  step : IsLogGaloisLePred cont_deriv_norm_eq_lem_4
  shrink : IsArtinGaloisLePred144 w ω S G l

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem artin_galois_le_lem_1160 : 100 ≤ S := hs.reg.1

theorem log_le_lem_440 : 0 < l := lt_of_lt_of_le (by have := hs.artin_galois_le_lem_1160; positivity) hs.prop_fld_1110

theorem IsPrimeExistsPred186 {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ} (he : ConvexMeasureNs1166 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S) (h_sum_hyp_8 : err ≤ S ^ (-(1 / 2) : ℝ))
    (hq₀ : q₀ = Nat.sqrt q * b) (h : IsWittSubspaceExistsPred156 w ω S l e q₀ B err) :
    IsWittSubspaceExistsPred156 w ω S l (convex_measure_eq_lem_5644 K e) q
      (B + Real.log (Nat.sqrt q) * (2 * IsIntegralLePred6 l (convex_measure_eq_lem_5644 K e) - IsIntegralLePred6 l e) + l * L ^ cont_deriv_norm_eq_lem_4)
      (err + 10 / S) :=
  hs.step w ω S G L l B err K b q q₀ e hs.reg (by linarith [hs.prop_fld_954]) hs.prop_fld_1932 hs.matrixLinearDef_298 hs.log_le_fld_14 hs.prop_fld_1110
    hs.prop_fld_1360 he hs.artinGaloisDef_1300 hs.PolynomialRingsNs1298 hs.CombinatoricsGraphNs258 hs.prop_fld_976 hs.bL hbq hq hB h_sum_hyp_8 hq₀ h

end MatrixLinearNs708

def MatrixLinearNs92 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (X E : ℝ) : Prop :=
  ∃ B err, IsWittSubspaceExistsPred156 w ω S l e q B err ∧ B ≤ IsIntegralLePred6 l e * Real.log q + X ∧ err ≤ E

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem log_prop_lem_24 {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ} (he : ConvexMeasureNs1166 l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : IsIntegralLePred6 l e * Real.log q₀ + X ≤ l * S)
    (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : MatrixLinearNs92 w ω S l e q₀ X E) :
    MatrixLinearNs92 w ω S l (convex_measure_eq_lem_5644 K e) q (X + IsIntegralLePred6 l e * Real.log b + l * L ^ cont_deriv_norm_eq_lem_4) (E + 10 / S) := by
  obtain ⟨B, err, hH, h_eq_hyp_8844, h_sum_hyp_8⟩ := h
  refine ⟨_, _, hs.IsPrimeExistsPred186 he hbq hq (h_eq_hyp_8844.trans hB) (h_sum_hyp_8.trans hE) hq₀ hH, ?_, by linarith⟩
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have h_ne_zero_hyp_604 : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have diff_on_diff_exists_lem_8 : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast h_ne_zero_hyp_604) (by exact_mod_cast polynomial_rings_eq_lem_496)
  have key := core_arithmetic_le_lem_452 (B := B) (d := IsIntegralLePred6 l e) (d' := IsIntegralLePred6 l (convex_measure_eq_lem_5644 K e))
    (h_step_hyp_14860 := Real.log (Nat.sqrt q)) (h_le_hyp_5312 := Real.log b) (h_step_hyp_31324 := Real.log q) (ex := X)
    (by rw [← diff_on_diff_exists_lem_8]; exact h_eq_hyp_8844) (log_abs_le_lem_90 q) (convex_measure_le_lem_2394 hs.log_le_lem_440.le _)
  linarith

theorem log_prop_lem_10 {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ} (he : ConvexMeasureNs1166 l e)
    (hq : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q)) (hq' : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q')) (h_step_hyp_62604 : (q' : ℝ) * S ^ 20 ≤ q)
    (hG : IsIntegralLePred6 l e * Real.log q + X ≤ G) (hE : E ≤ 1) (h : MatrixLinearNs92 w ω S l e q X E) :
    MatrixLinearNs92 w ω S l e q' (X + IsIntegralLePred6 l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, h_eq_hyp_8844, h_sum_hyp_8⟩ := h
  refine ⟨_, _, hs.shrink e q q' B err he hq hq' h_step_hyp_62604 (h_eq_hyp_8844.trans hG) (h_sum_hyp_8.trans hE) hH, ?_, by linarith⟩
  have : IsIntegralLePred6 l e * Real.log q' + (X + IsIntegralLePred6 l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      IsIntegralLePred6 l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end MatrixLinearNs708

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem artin_galois_le_lem_2186 : 1 ≤ S := by linarith [hs.artin_galois_le_lem_1160]

theorem artin_galois_le_lem_3222 : S ≤ l :=
  le_trans (le_self_pow₀ hs.artin_galois_le_lem_2186 (by norm_num)) hs.prop_fld_1110

theorem artin_galois_le_lem_356 : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.artin_galois_le_lem_2186 (by norm_num)) hs.prop_fld_1110

theorem artin_galois_le_lem_1152 : l * S ≤ G := by
  have := hs.artin_galois_le_lem_3222
  have := hs.log_le_lem_440
  nlinarith [hs.prop_fld_1360]

theorem schemes_curves_nonempty_of_mvpoly_poly_lem : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.artin_galois_eq_of_sum_lem_26; rw [h] at this; simp at this
  · exact h

theorem artin_galois_le_lem_2378 : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.schemes_curves_nonempty_of_mvpoly_poly_lem
  have h1 := hs.prop_fld_976 P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.artin_galois_le_lem_2186; positivity
  nlinarith

theorem artin_galois_le_lem_2964 : 1 ≤ b := by
  have h := hs.artin_galois_le_lem_2378
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.artin_galois_le_lem_2186
  exact_mod_cast this.trans h

theorem log_le_lem_1448 : 1 ≤ Real.log b := by
  have h := hs.artin_galois_le_lem_2378
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.artin_galois_le_lem_1160]) (le_self_pow₀ hs.artin_galois_le_lem_2186 (by norm_num))
  have h_mem_hyp_4052 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) h_mem_hyp_4052
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem artin_galois_eq_of_log_card_lem_2 {n : ℕ} (hn : b ≤ n) (hln : Real.log n ≤ S) : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.prop_fld_976 P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.artin_galois_le_lem_2186 (by norm_num)
  have core_arithmetic_prop_lem_3428 : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.artin_galois_le_lem_2186; positivity
  nlinarith

def U (_hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K) : ℝ := l * (360 * L + 2 + L ^ cont_deriv_norm_eq_lem_4)

theorem log_le_lem_1082 {e : ℝ → ℝ≥0} (he : ConvexMeasureNs1166 l e) :
    IsIntegralLePred6 l e * Real.log b + l * L ^ cont_deriv_norm_eq_lem_4 ≤ hs.U := by
  have hm := convex_measure_le_lem_990 hs.log_le_lem_440 he
  have hm0 := convex_measure_le_lem_2394 hs.log_le_lem_440.le e
  have hlb := hs.bL
  have h_ne_zero_hyp_782 : 0 ≤ Real.log b := le_trans zero_le_one hs.log_le_lem_1448
  have hl := hs.log_le_lem_440
  have hL := hs.prop_fld_954
  unfold U
  nlinarith [mul_le_mul hm hlb h_ne_zero_hyp_782 (by linarith)]

theorem artin_galois_le_of_log_lem_6 {e : ℝ → ℝ≥0} (he : ConvexMeasureNs1166 l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    IsIntegralLePred6 l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := convex_measure_le_lem_990 hs.log_le_lem_440 he
  have hm0 := convex_measure_le_lem_2394 hs.log_le_lem_440.le e
  have hlb := hs.bL
  have hl := hs.log_le_lem_440
  have hL := hs.prop_fld_954
  have h_le_hyp_3688 := hs.artin_galois_le_lem_356
  have hLc : 0 ≤ L ^ cont_deriv_norm_eq_lem_4 := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end MatrixLinearNs708

end Chain2
end AnalyticZeroFree
