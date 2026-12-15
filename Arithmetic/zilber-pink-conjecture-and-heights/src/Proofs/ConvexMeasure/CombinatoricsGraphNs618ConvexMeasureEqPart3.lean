module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart15
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Add
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MonoPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart37

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.convex_measure_eq_of_log_card_lem_10 {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : ConvexMeasureNs10) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).integrable_integral_eq_of_tendsto_lem = 0)
    (hx : ∀ i ∈ s, w.ConvexMeasureNs14 (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (h_le_hyp_3900 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.ConvexMeasureNs2124 e₁ fun P => dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 s fun i => c i • x i)) (core_arithmetic_prop_lem_1546 s fun i => c i • w.A.primeDef_126 P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_step_hyp_26958⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with h_step_hyp_47006
  set m := 2000 * S * Real.log (2 * S / e₀) with h_step_hyp_22828
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  have val_fld_3972 : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_hyp_15364 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_le_hyp_11796 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_1950.le
  have h_dvd_hyp_98 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_le_hyp_1950 2)
  have hK : 0 < K := by rw [h_step_hyp_26958]; exact div_pos (pow_pos he₁ 2) h_dvd_hyp_98
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [h_step_hyp_47006]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.integrable_integral_eq_of_tendsto_lem| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.abs_le_lem_1328 (w.convex_measure_prop_lem_1710 (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨artinGaloisDef_670, sumDef_106, PolynomialRingsNs2250, h_step_hyp_40260, detDef_12, h_step_hyp_36314⟩ := w.convex_measure_prop_of_log_abs_lem ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ h_le_hyp_15364 hR₁ h_le_hyp_11796 hK rfl (le_of_eq (by rw [h_step_hyp_47006]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254, ?_, ?_⟩, ?_⟩
  · have hr : ConvexMeasureExactNs ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold ConvexMeasureNs1194 at sumDef_106
      unfold ConvexMeasureExactNs
      exact ⟨sumDef_106.2.1, sumDef_106.2.2⟩
    refine (IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 artinGaloisDef_670 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_le_hyp_11796
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := PolynomialRingsNs2250
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_step_hyp_47006, h_step_hyp_22828]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).matrix_linear_eq_lem_3254 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (core_arithmetic_prop_lem_1546 s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ detDef_12
          rw [ConvexMeasureNs64.abs_le_lem_2408 (convex_measure_eq_lem_2252 w.A)]
          exact h_step_hyp_40260
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have h_le_hyp_15132 : √(8 * S * K) = e₁ / N := by
      rw [h_step_hyp_26958, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_le_hyp_1950.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_le_hyp_1950).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_step_hyp_34028 : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have h_le_hyp_94 : 0 < K * ω.Λ := mul_pos hK ω.val_fld_550
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg h_ne_zero_hyp_280 h_le_hyp_94.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_le_hyp_94, h_step_hyp_26958,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_dvd_hyp_98]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_36314 h_step_hyp_34028 fun P _ hP => ?_
    have h1 : dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 s fun i => c i • x i)) (w.A.primeDef_126 P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans ?_
      rw [dist_comm]
      exact detDef_12
    have h3 : dist ((s.toList.map fun i => w.A.primeDef_126 P (z i)).foldr (· ⊞₂ ·) 0)
        (core_arithmetic_prop_lem_1546 s fun i => c i • w.A.primeDef_126 P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (core_arithmetic_prop_lem_1546 s fun i => w.A.primeDef_126 P (z i)) _ ≤ _
      refine (sum_le_lem_206 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.primeDef_126 P (z i)) (c i • w.A.primeDef_126 P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]
            exact (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_le_hyp_1950).le
        _ = e₁ := by field_simp
    rw [h_le_hyp_15132] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.primeDef_126 P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.primeDef_126 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem CombinatoricsGraphNs232.convex_measure_prop_of_log_card_lem_48 {ω : ConvexMeasureNs10} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.ArtinGaloisNs814 ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, ConvexMeasureNs1910 n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_le_hyp_3900 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.ArtinGaloisNs814 ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : MatrixLinearNs1134 X) => w.convex_measure_eq_of_log_card_lem_10 s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ h_le_hyp_3900 he₁ hS hΛ
  refine ⟨{ Y := fun X => core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.artin_galois_eq_zero_lem_582 s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • core_arithmetic_prop_lem_1546 s (fun i => c i • (J i).Y E) = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y (convex_measure_eq_lem_1760 g E)
    rw [abs_eq_lem_178]
    exact congrArg (core_arithmetic_prop_lem_1546 s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • core_arithmetic_prop_lem_1546 s (fun i => c i • (J i).Y X) = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X
    rw [abs_eq_lem_178]
    exact congrArg (core_arithmetic_prop_lem_1546 s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω s (fun _ => ε₀)
      (fun i P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), ConvexMeasureNs634 τ E (core_arithmetic_iff_lem_206 X) → dist (w.A.primeDef_126 P ((J i).Y X)) (w.cone_2 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω core_arithmetic_eq_lem_7230 (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X)) (w.cone_2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.sum_le_of_matrix_abs_lem_4 P s a c ha hE.1]
      have h3 : dist (core_arithmetic_prop_lem_1546 s fun i => c i • w.A.primeDef_126 P ((J i).Y X)) (core_arithmetic_prop_lem_1546 s fun i => c i • w.cone_2 P n (a i) E) ≤
          s.card * e₀ := by
        refine (sum_le_lem_206 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.primeDef_126 P ((J i).Y X)) (c i • w.cone_2 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (core_arithmetic_prop_lem_1546 s fun i => c i • w.A.primeDef_126 P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem CombinatoricsGraphNs232.convex_measure_prop_of_log_card_lem {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.ArtinGaloisNs814 sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, ConvexMeasureNs1910 sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (prod_prop_lem : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.ConvexMeasureNs1206 sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = core_arithmetic_prop_lem_1546 s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have h_lt_hyp_36 := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 := sc.tot_deg_le_lem_36
  have h_step_hyp_7808 := sc.prop_fld_1558
  have val_fld_4070 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have val_fld_2864 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_ideal_eq_hyp_18.trans (by rw [div_le_one val_fld_2864]; linarith)
  have h_le_hyp_3900 : e₀ ≤ 1 := by nlinarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have h_step_hyp_44056 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_dvd_hyp_186 : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left h_step_hyp_44056 (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with h_step_hyp_43226
  have hS0 : 0 < S := by rw [h_step_hyp_43226]; nlinarith
  have val_fld_3972 : S ≤ 3 * N * G₀ := by rw [h_step_hyp_43226]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have h_log_le_hyp_632 : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have core_arithmetic_eq_lem_23628 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have h_lt_hyp_1554 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos core_arithmetic_eq_lem_23628
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) h_lt_hyp_1554.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left val_fld_3972 (by positivity)) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have h_step_hyp_6958 : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_hyp_7808
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have prop_fld_854 : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ val_fld_4070 (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have h_step_hyp_57512 : S ≤ sc.G := by linarith
    have h_norm_lt_hyp_74 : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_step_hyp_57512 (by norm_num)) prop_fld_854 (by positivity)
              (by positivity)) hH h_norm_lt_hyp_74 (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have h_eq_hyp_1590 : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum h_eq_hyp_1590.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self h_ne_zero_hyp_1506.le h_lt_hyp_36 he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos h_ne_zero_hyp_1506 h_lt_hyp_36).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos h_ne_zero_hyp_1506 h_lt_hyp_36).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self h_ne_zero_hyp_1506.le h_lt_hyp_36 he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.convex_measure_prop_of_log_card_lem_48 s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ h_le_hyp_3900 (half_pos h_lt_hyp_36) h_step_hyp_43226 hΛ
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    h_step_hyp_6958 hH (by linarith) le_rfl (by linarith)
  have h_eq_hyp_9734 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toArtinGaloisNs814 := val_fld_1388, convex_measure_eq_lem_2594 := ?_, le_one := hle, supp := ?_, hat := prod_prop_lem, log_le_fld_12 := hq }, fun X => ?_⟩
  · rw [h_eq_hyp_9734]
    exact convex_measure_prop_lem_1396 _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul coeff_ne_zero_of_val_lem)
  · show val_fld_1388.Y X = _
    rw [h_step_hyp_40812]
    exact hJ' X

theorem CombinatoricsGraphNs232.ArtinGaloisNs814.core_arithmetic_prop_lem_18 {ω : ConvexMeasureNs10} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 1 a)
    {R B e τ ε : ℝ} (J : w.ArtinGaloisNs814 ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.ArtinGaloisNs814 ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have val_fld_2826 : MatrixLinearNs1134 (zmodZmodDef (P : ℕ) 1 ∘ E) := hE.1.comp (inj_zmod_eq_lem_18 (p := (P : ℕ)) hn)
  have h_step_hyp_26672 : ∀ ω', E ω' = matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) ω' → (zmodZmodDef (P : ℕ) 1 ∘ E) ω' = matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, matrixLinearDef_666, zmodZmodDef]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : card_abs_prod_le_lem (fun ω' => (zmodZmodDef (P : ℕ) 1 ∘ E) ω' ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 X) ω') ≤
      card_abs_prod_le_lem (fun ω' => E ω' ≠ matrixLinearDef_666 ((P : ℕ) ^ n) (core_arithmetic_iff_lem_206 X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (h_step_hyp_26672 ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.cone_2 P n a E = w.cone_2 P 1 a (zmodZmodDef (P : ℕ) 1 ∘ E) := by
    unfold CombinatoricsGraphNs232.cone_2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.convex_measure_eq_lem_5850 (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨val_fld_2826, hpr.trans hE.2⟩

end AnalyticZeroFree
