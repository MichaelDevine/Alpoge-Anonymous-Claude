import Proofs.ComplexAnalytic.ComplexAnalyticNs10PolynomialRingsEq

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs10
open PureShimura PureShimura.PolynomialRingsNs280 Matrix Complex Metric Filter Topology K MatrixLinearNs1216.PolynomialRingsNs1260
open ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {R b : ℕ}

def PolynomialRingsNs2010 (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x)
theorem matrix_linear_eq_lem_662 : ∀ᶠ u in atTop, PolynomialRingsNs2010 c u := by
  obtain ⟨K, -, h⟩ := core_arithmetic_eq_lem_236 c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.convex_measure_mem_lem_12) (hC _ m.convex_measure_mem_lem_12)).trans l'), fun η k k' => ?_⟩
  exact m'.IsConvexMeasureExistsPred2 ▸ h v η (m.diff_deriv_eq_lem ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem core_arithmetic_le_lem_3474 {s : Sc} [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] [complexAnalyticDef_62 s D 0] [K.LinearRecurrenceNs138 ℝ s c.B 1] : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) (PolynomialRingsNs2010 c) := by
  unfold PolynomialRingsNs2010
  exact matrix_linear_prop_lem_1002 s 99

theorem matrix_linear_eq_lem_192 {K : ℝ} (K0 : 0 < K) (h : PolynomialRingsNs2010 c K) (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := ComplexAnalyticNs6.MatrixLinearNs984.left c
  obtain ⟨a, ha, e⟩ := mvpoly_poly_eq_lem_4 (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (convex_measure_mem_lem_4 ha.1 _).1
  have k := fun u hu => h _ _ _ (complex_analytic_mem_lem_60 ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022) (complex_analytic_mem_lem_60 (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((MatrixLinearNs806.Ab.abelian_heights_lt_lem_46 c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (matrix_linear_eq_lem_6810 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := complex_analytic_mem_lem_154 ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (convex_measure_mem_lem_4 ha.1 _).2] at this

open H (Eqv) in
theorem log_card_sum_le_lem {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : IsAnalyticNormMemPred2 D c := fun β z R m matrix_linear_eq_lem_6810 t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have norm_sum_eq_lem_28 : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [norm_sum_eq_lem_28] at l hn ⊢
  have polynomial_rings_lt_lem_158 := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact complex_analytic_eq_lem_126
  | succ k ih =>
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) polynomial_rings_lt_lem_158
    have linear_recurrence_eq_lem_500 : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have abelianHeightsDef_526 : 0 < r := by linarith
    have MatrixLinearNs1918 : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, norm_sum_eq_lem_28]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (matrix_linear_eq_lem_6810.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ abelianHeightsDef_526]; linarith)
    rw [add_sub_cancel_left] at this
    have := complex_analytic_eq_lem_154 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (matrix_linear_eq_lem_4676 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self abelianHeightsDef_526))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div abelianHeightsDef_526.ne', div_le_div_iff₀ abelianHeightsDef_526 r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ abelianHeightsDef_526.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem complex_analytic_eq_lem_294 (h : ArtinGaloisNs818 D R) (l : A 208 R ≤ b) : IsAnalyticNormMemPred2 D b := by
  obtain ⟨c, a⟩ := small h
  have h' := matrix_linear_le_lem_2262 h (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl (j := 106))
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 h'.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h'.1) D 0 := ⟨h'⟩
  have := complex_analytic_eq_lem_530 (s := coreArithmeticDef_2880 h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 h.1 (a := 1) (by omega))
  refine log_card_sum_le_lem (mul_pos K0 K0) (matrix_linear_eq_lem_192 c K0 (core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h'.1 (j := 99)) (core_arithmetic_le_lem_3474 c (s := coreArithmeticDef_2880 h'.1)) (matrix_linear_eq_lem_662 c) (by rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, ArtinGaloisNs2270.core_arithmetic_le_lem_2860]))) ?_
  exact_mod_cast (absDef (coreArithmeticDef_2880 h.1) (2 * ((coreArithmeticDef_2880 h.1).convex_measure_le_lem_54 206 * (coreArithmeticDef_2880 h.1).convex_measure_le_lem_54 206)) 208).trans l
theorem complex_analytic_eq_lem_156 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : complexAnalyticDef_104 (IsCombinatoricsGraphLePred60 F) := fun _ R _ h l => complex_analytic_eq_lem_294 h ((core_arithmetic_le_lem_2526 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs10
