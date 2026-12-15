module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart17
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart28

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ}
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3150 (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.T) :
    ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 0 < s.convexMeasureDef_126 (c + 1) ∧ k * s.convexMeasureDef_126 (c + 1) ≤ s.convexMeasureDef_126 c ∧ s.convexMeasureDef_126 c ≤ 1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 k 0 c hT,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.convexMeasureDef_126] using anti (Nat.zero_le c)⟩
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_prime_lem_2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (h_le_hyp_4588 : b + 2 * c + 1 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => s.lam ^ b * f p.1 ≤ s.convexMeasureDef_126 c ^ 2 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_436 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (b + 2 * c) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s IsPrimeCardLePred hc hb matrix_eq_zero_lem_168 hl f h0 sum
  clear h_le_hyp_4588
  rw [one_mul] at hc hb
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have convexMeasureDef_126 : s.convexMeasureDef_126 c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (ConvexMeasureNs2124.convex_measure_prop_of_log_prime_lem f h0 (inv_pos.2 h_lt_hyp_1466) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.convexMeasureDef_126 c * s.J⁻¹ * MatrixLinearNs370.IsPrimeCardLePred C₀ s.J := by rw [convexMeasureDef_126]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.convexMeasureDef_126 c ^ 2 := by rw [convexMeasureDef_126]; field
variable (hA : IsLogLePred30 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_432 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → norm_integral_eq_of_measurable_lem (A.F x) ^ 2 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_368 (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3150 2 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 121 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (2 * C) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1788 C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear h_le_hyp_4588
  have hn : norm_integral_eq_of_measurable_lem (A.F x) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have log_eventually_lem_8 : 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * norm_integral_eq_of_measurable_lem (A.F x) ≤ a := by
    have root : 11 ≤ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * norm_integral_eq_of_measurable_lem (A.F x) ≤ 10 * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by gcongr
      _ ≤ ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) - 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (convex_measure_eq_lem_3174 hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) log_eventually_lem_8
  obtain ⟨fin, height⟩ := hA.coreArithmeticDef_2316 x _ 0 δ₀ a hx
  have sum_ne_zero_of_abs_lem : dist (((A.F x).convex_measure_prop_lem _ 0 δ₀).convex_measure_le_lem_8 a) (A.F x) ≤ s.convexMeasureDef_126 c := by
    have IsSumZmodLePred8 := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul (A.F x) ((A.F x).convex_measure_prop_lem _ 0 δ₀)
    have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) δ₀ (A.F x)
    rw [convex_measure_eq_lem_2252 A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at IsSumZmodLePred8
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).convex_measure_prop_lem _ 0 δ₀).convex_measure_le_lem_8 a) (A.F x) ((A.F x).convex_measure_le_lem_8 a)]
  obtain ⟨matrix_linear_eq_lem_3254, mean⟩ := abs_le_lem_1176 (convex_measure_eq_lem_2252 A) (((A.F x).convex_measure_prop_lem _ 0 δ₀).convex_measure_le_lem_8 a) (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).1
  refine ⟨_, (IsRat.matrix_linear_eq_lem_3254 hA fin (convex_measure_eq_lem_1712 a _)).mono (by linarith) (height.trans ?_), matrix_linear_eq_lem_3254.trans sum_ne_zero_of_abs_lem⟩
  have := mul_le_mul_of_nonneg_left (show norm_integral_eq_of_measurable_lem (A.F x) + s.convexMeasureDef_126 (c + 1) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_56 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {Γ : Type} (Z : towerBound → Γ), Loc Z → H Z ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (s.lam ^ C') ∧ dist w (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ s.convexMeasureDef_126 c) :=
  ⟨1, rfl, (Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_432 hA c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))).mono fun _ h _ _ IsConvexMeasureExistsPred82 hH => h _ (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82) ((convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82).trans_le hH)⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_290 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 4 * c + 5 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ I : Finset CombinatoricsGraphNs16, H (IsPrimeLePred116 I) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) (s.lam ^ C') ∧ dist w (convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ s.convexMeasureDef_126 c) :=
  ⟨1, rfl, (Arithmetic2.ConvexMeasureBoxNs.convex_measure_exists_lem_432 hA c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))).mono fun _ h I hH => h _ (convex_measure_eq_lem_3806 I) ((convex_measure_eq_lem_1878 I).2.trans_le hH)⟩
include h₀
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_5538 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 4 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.convexMeasureDef_126 (c + 1) ∧ dist z' z ≤ 2 * s.convexMeasureDef_126 (c + 1) ∧ A.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧
      ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * s.convexMeasureDef_126 (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 (c + 1)) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 (y' ⊞₂ z')) (A.primeDef_126 p.1 y' ⊞₂ A.primeDef_126 p.1 z') ≤ s.convexMeasureDef_126 (c + 1) ∧
        dist y' z' ≤ dist (A.primeDef_126 p.1 y') (A.primeDef_126 p.1 z') + s.convexMeasureDef_126 (c + 1) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_prime_lem_2 h₀ (c + 1) (c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3150 2 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 (8 * C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1590 C),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (3 * c + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s convexMeasureDef_102 ⟨δ₀, δ₁, δ₂⟩ hl hC h_le_hyp_4776 matrix_eq_zero_lem_168 y z R R' B B' hy hz hR hR' hB hB'
  clear h_le_hyp_4588
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    log_prime_sum_exists_lem (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have matrix_linear_le_lem_536 : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.convexMeasureDef_126 (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.convexMeasureDef_126, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (convexMeasureDef_102 f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.convexMeasureDef_126 (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.primeDef_126 p.1 y') (y := A.primeDef_126 p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 4 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (A.primeDef_126 p.1 y ⊞₂ A.primeDef_126 p.1 z) ≤ s.convexMeasureDef_126 c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_5538 hA h₀ c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3150 9 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear h_le_hyp_4588
  obtain ⟨y', z', ny, nz, fin, range, height, convexMeasureDef_102⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have sum_ne_zero_of_abs_lem := convex_measure_eq_lem_7224 y' z' y z
  obtain ⟨matrix_linear_eq_lem_3254, mean⟩ := abs_le_lem_1176 (convex_measure_eq_lem_2252 A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.matrix_linear_eq_lem_3254 hA fin range).mono (by linarith) height, by linarith,
    convexMeasureDef_102.mono (by linarith) fun p hp => ?_⟩
  have shift := convex_measure_le_lem_2554 p.1 (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y' ⊞₂ z')
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_2252 A), abs_neg, ← FilteredRingGrading.matrix_linear_eq_lem_3254] at shift
  linarith [hp.1, convex_measure_le_lem_2554 p.1 y' y, convex_measure_le_lem_2554 p.1 z' z,
    convex_measure_eq_lem_7224 (A.primeDef_126 p.1 y') (A.primeDef_126 p.1 z') (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 z),
    dist_triangle4 (A.primeDef_126 p.1 (y' ⊞₂ z').matrix_linear_eq_lem_3254) (A.primeDef_126 p.1 (y' ⊞₂ z')) (A.primeDef_126 p.1 y' ⊞₂ A.primeDef_126 p.1 z')
      (A.primeDef_126 p.1 y ⊞₂ A.primeDef_126 p.1 z)]
private theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4308 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 6 * c + 7 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (abs_eq_zero_lem_246 u N) ≤ N * s.convexMeasureDef_126 (2 * c + 1) ∧
      ConvexMeasureNs2124 (N * s.convexMeasureDef_126 (2 * c + 1)) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 w) (abs_eq_zero_lem_246 (fun i => A.primeDef_126 p.1 (u i)) N) ≤ N * s.convexMeasureDef_126 (2 * c + 1)) := by
  obtain ⟨C', h_step_hyp_24334, box⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2242 hA h₀ (2 * c + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 3 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 C' (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s box hl hc hC matrix_eq_zero_lem_168 u N R B hu hN hR hB
  clear h_le_hyp_4588 h_step_hyp_24334
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.mvpoly_poly_eq_lem_20 hA, by simp [abs_eq_zero_lem_246], .core_arithmetic_eq_lem_180 (by simp) fun p => ?_⟩
    simpa [abs_eq_zero_lem_246] using convex_measure_iff_lem_82.1 ((convex_measure_eq_lem_1674 (A := A) p.1 0).2.trans convex_measure_iff_lem_362)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, sum_ne_zero_of_abs_lem, convexMeasureDef_102⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', linear_recurrence_eq_lem_644, mvpoly_poly_val_iff_lem_2, h_step_hyp_48182⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [abs_eq_zero_lem_246, Nat.cast_succ]
    refine ⟨w', linear_recurrence_eq_lem_644.mono (by linarith) (by linarith), ?_, (convexMeasureDef_102.core_arithmetic_eq_lem_264 h_step_hyp_48182).mono (by linarith) fun p hp => ?_⟩
    · have := convex_measure_eq_lem_7224 w (u N) (abs_eq_zero_lem_246 u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (abs_eq_zero_lem_246 u N ⊞₂ u N)]
    · have := convex_measure_eq_lem_7224 (A.primeDef_126 p.1 w) (A.primeDef_126 p.1 (u N)) (abs_eq_zero_lem_246 (fun i => A.primeDef_126 p.1 (u i)) N) (A.primeDef_126 p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.primeDef_126 p.1 w') (A.primeDef_126 p.1 w ⊞₂ A.primeDef_126 p.1 (u N))
        (abs_eq_zero_lem_246 (fun i => A.primeDef_126 p.1 (u i)) N ⊞₂ A.primeDef_126 p.1 (u N))]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1316 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 6 * c + 7 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (convexMeasureDef_132 u N) ≤ s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (convexMeasureDef_132 (fun i => A.primeDef_126 p.1 (u i)) N) ≤ s.convexMeasureDef_126 c) := by
  obtain ⟨C', h_step_hyp_24334, sums⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4308 hA h₀ c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sums,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_106 1 c c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288] with s sums small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear h_le_hyp_4588 h_step_hyp_24334
  obtain ⟨w, rat, sum_ne_zero_of_abs_lem, convexMeasureDef_102⟩ := sums u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.convexMeasureDef_126 (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.convexMeasureDef_126 c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).trans_le (mean _ sum_ne_zero_of_abs_lem), convexMeasureDef_102.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).trans_le (mean _ hp)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_290 (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 4 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B → IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist y z ≤ dist (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 z) + s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eq_lem_5538 hA h₀ c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3150 9 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s pair ⟨δ₀, δ₁, _⟩ y z R B hy hz hR hB
  clear h_le_hyp_4588
  obtain ⟨y', z', ny, nz, -, -, -, convexMeasureDef_102⟩ := pair y z R R B B hy hz hR hR hB hB
  refine convexMeasureDef_102.mono (by linarith) fun p hp => ?_
  linarith [hp.2, convex_measure_le_lem_2554 p.1 y' y, convex_measure_le_lem_2554 p.1 z' z, dist_triangle4_left y' z' y z,
    dist_triangle4_right (A.primeDef_126 p.1 y') (A.primeDef_126 p.1 z') (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 z)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_sum_lem (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 2 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k), (E.PolynomialRingsNs1248 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ E' : ConvexMeasureNs2026.Data2 (A.res p.1).M k, E.ArtinGaloisNs1788 p.1 E' →
      ∀ x : ℤ × ℤ, E'.MatrixLinearNs2764 (x.1, x.2) →
      dist (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef x))) (E'.convex_measure_eq_lem_120 (x.1, x.2)) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_prime_lem_2 h₀ (c + 1) c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 4 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 C (3 * c) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s convexMeasureDef_102 hl hc hC matrix_eq_zero_lem_168 ⟨_, _, pos, _⟩ k E hR diff_on_diff_exists_lem_8 hD
  clear h_le_hyp_4588
  obtain ⟨IsSumPrimeExistsPred2, h_step_hyp_50882, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have matrix_linear_le_lem_536 : C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.J ^ 4 :=
    calc C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ C * E.PolynomialRingsNs1248 ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ matrix_eq_zero_lem_168 four_ne_zero)
  refine (convexMeasureDef_102 IsSumPrimeExistsPred2 h_step_hyp_50882 fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.PolynomialRingsNs1248 * (∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))
        ≤ 2 * E.PolynomialRingsNs1248 * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.PolynomialRingsNs1248 * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ matrix_eq_zero_lem_168 (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (h_step_hyp_50882 _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end PlacedTensorLiouville.MatrixLinearNs370
