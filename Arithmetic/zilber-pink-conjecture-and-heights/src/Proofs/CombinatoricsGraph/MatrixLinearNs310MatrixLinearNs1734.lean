import Proofs.CoreArithmetic.ConvexMeasureNs670FinrankSubmoduleAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310
open Metric Set PureShimura.ConvexMeasureNs670
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} (S : IsMultiplicativeSpectrumPoint G X e d)

structure MatrixLinearNs1734 (η N : ℝ) : Prop where
  combinatoricsGraphDef_634 : 4 ≤ S.c
  mvpoly_poly_eq_lem_1066 : e ≤ S.c
  hη : 1 ≤ S.c * η
  MatrixLinearNs996 : 0 ≤ N
  one : 1 ∈ S.N 0
  mul : ∀ r s, 0 ≤ r → r ≤ 1 → 0 ≤ s → ∀ u ∈ S.N r, ∀ v ∈ S.N s, u * v ∈ S.N (r + 2 * s)
  sec : ∀ s x, 0 ≤ s → s ≤ 1 → S.q S.y x ≤ s ^ 2 → ∃ g ∈ S.N (S.c * s), g • S.y = x
  val_lt_lem_128 : ∀ r, ∀ u ∈ S.N r, ∀ κ : G, κ • S.y = S.y → κ⁻¹ * u * κ ∈ S.N r
  mvpoly_poly_deriv_eq_lem_24 : ∀ (v : G → ℂ) ε, (∀ κ p : G, κ • S.y = S.y → p • S.y = S.y → κ⁻¹ * p ∈ S.N (S.c ^ 9)⁻¹ → ‖v p - v κ‖ ≤ ε) →
    ∀ p : G, p • S.y = S.y → ‖v p - v 1‖ ≤ N * ε
  artin_galois_eq_of_matrix_lem : ∀ a, ∃ b : ∀ i, Fin (d i) → ℂ, S.B 0 (b 0) + S.B 1 (b 1) = a ∧ ∀ i, ‖b i‖ ≤ S.c * ‖a‖
  matrix_linear_le_lem_1332 : ∀ i b, ‖S.B i b‖ ≤ S.c * ‖b‖

theorem tensorPower {c x : ℝ} (combinatoricsGraphDef_634 : 4 ≤ c) (x0 : 0 ≤ x) {i j : ℕ} (h : i < j) : 4 * (c ^ i * x) ≤ c ^ j * x := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right combinatoricsGraphDef_634 (by positivity)).trans ((pow_succ' c i).ge.trans
    (pow_le_pow_right₀ (by linarith) h))) x0
theorem polynomial_rings_eq_lem_5700 {ρ ε r : ℝ} (h0 : 0 < ρ) (hρ : S.c * S.c * (4 * ρ) ≤ 1) (abelianHeightsDef_526 : 0 ≤ r) (r1 : S.c * r ≤ ρ) (r2 : S.c * (S.c * r) ≤ ε * ρ)
    {u : G} (hu : u ∈ S.N r) (i : Fin 2) : ∀ a ∈ ball 0 ρ, S.c * S.q S.y (u • S.ψ i a) < 1 ∧
    ∀ b ∈ ball 0 ρ, ‖S.A (u • S.ψ i a) - S.A (u • S.ψ i b) - S.B i (a - b)‖ ≤ ε * ‖a - b‖ := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  have h4 : S.c * (4 * ρ) ≤ 1 := by nlinarith [mul_pos c0 h0]
  have h5 : 4 * ρ ≤ 1 := by nlinarith
  have sub : ball (0 : Fin (d i) → ℂ) (3 * ρ) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have H : ∀ a ∈ ball 0 (3 * ρ), S.c * S.q S.y (u • S.ψ i a) < 1 ∧ ‖S.A (u • S.ψ i a) - S.B i a‖ ≤ ε * ρ := fun a ha => by
    obtain ⟨-, a2, -, polynomial_rings_le_lem_1128⟩ := S.norm_le_fld_4 i a (sub ha)
    have polynomial_rings_le_lem_1056 := polynomial_rings_le_lem_1128.trans_lt (mem_ball_zero_iff.1 ha)
    have polynomial_rings_exists_lem_148 := S.euclid_norm_eq_lem_8 r abelianHeightsDef_526 u hu _ (show S.q S.y (S.ψ i a) ≤ 1 by linarith)
    have a7 : S.c * S.q S.y (u • S.ψ i a) < 1 := by
      have := S.core_arithmetic_eq_lem_856 S.y (S.ψ i a) (u • S.ψ i a) (by linarith)
      refine lt_of_lt_of_le ?_ hρ
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (this.trans_lt (mul_lt_mul_of_pos_left (by linarith) c0)) c0
    refine ⟨a7, a2 ▸ (S.IsSumZmodLePred8 a7 ((mul_lt_mul_of_pos_left (by linarith) c0).trans_le h4)).trans ?_⟩
    rw [S.qs]; exact (mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_148 c0.le).trans r2
  refine fun a ha => ⟨(H a (ball_subset_ball (by linarith) ha)).1, fun b hb => ?_⟩
  have s2 : ball b (2 * ρ) ⊆ ball 0 (3 * ρ) := ball_subset_ball' (by linarith [mem_ball.1 hb])
  have := matrix_linear_eq_lem_2540 (f := fun a => S.A (u • S.ψ i a) - S.B i a) (((S.hA u i).sub (S.B i).differentiableOn).mono (s2.trans sub))
    (fun x hx => (H x (s2 hx)).2) (z := a) (by
      rw [mem_ball] at *; linarith [dist_triangle_right a b 0])
  rw [show 2 * (ε * ρ) / (2 * ρ) = ε by field_simp] at this
  rw [map_sub]; convert this using 2; abel

variable {S} {η N : ℝ} (Q : MatrixLinearNs1734 S η N)
include Q
theorem MatrixLinearNs1734.rho : ∃ ρ > 0, ρ ≤ 1 ∧ S.c * S.c * (4 * ρ) ≤ 1 ∧ S.c ^ 3 * ρ = 1 := by
  have c0 := S.coeff_eq_lem_2
  obtain ⟨ρ, h0, h⟩ : ∃ ρ > 0, S.c ^ 3 * ρ = 1 := ⟨(S.c ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  exact ⟨ρ, h0, by linarith [tensorPower Q.combinatoricsGraphDef_634 h0.le (show 0 < 3 by omega)], by linarith [tensorPower Q.combinatoricsGraphDef_634 h0.le (show 2 < 3 by omega)], h⟩
theorem MatrixLinearNs1734.combinatorics_graph_exists_lem_98 {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (h_dvd_hyp_98 : S.c ^ 8 * r ≤ 1) : ∀ u ∈ S.N r, ∀ v ∈ S.N r, ∃ x ∈ S.Λ 0, ∃ z ∈ S.Λ 1, u • x = v • z ∧
    S.q S.y (u • x) ≤ S.c ^ 4 * (S.q S.y (u • S.y) + S.q S.y (v • S.y)) := fun u mu v mv => by
  have c0 := S.coeff_eq_lem_2
  have combinatoricsGraphDef_634 := Q.combinatoricsGraphDef_634
  obtain ⟨ρ, h0, h1, h2, h3⟩ := Q.rho
  have hr : S.c ^ 5 * r ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have p1 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526 (show 1 < 3 by omega)
  have core_arithmetic_ne_zero_lem_70 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526 (show 3 < 4 by omega)
  have matrix_linear_le_lem_512 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526 (show 4 < 5 by omega)
  have p0 := mul_nonneg c0.le abelianHeightsDef_526
  have h := fun u (m : u ∈ S.N r) => polynomial_rings_eq_lem_5700 S (ε := S.c⁻¹ / 4) h0 h2 abelianHeightsDef_526 (by linarith) (by
    rw [div_mul_eq_mul_div, le_div_iff₀ four_pos, le_inv_mul_iff₀ c0]; linarith) m
  choose b hb hb' using Q.artin_galois_eq_of_matrix_lem
  obtain ⟨R, hR⟩ : ∃ R : ((S.B 0).coprod (-S.B 1)).NonlinearRightInverse, (R.nnnorm : ℝ) = S.c :=
    ⟨⟨fun a => (b a 0, -b a 1), ⟨S.c, c0.le⟩, fun a => norm_prod_le_iff.2 ⟨hb' a 0, (norm_neg _).trans_le (hb' a 1)⟩,
      fun a => by simpa using hb a⟩, rfl⟩
  have hu := h u mu
  have core_arithmetic_eq_lem_15176 := h v mv
  have hu' := S.convex_measure_exists_lem_6 abelianHeightsDef_526 mu
  have hv' := S.convex_measure_exists_lem_6 abelianHeightsDef_526 mv
  have m : ∀ p : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ), p ∈ ball 0 ρ → p.1 ∈ ball 0 ρ ∧ p.2 ∈ ball 0 ρ := fun p hp => by
    simp only [mem_ball_zero_iff] at *
    exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩
  have ap : ApproximatesLinearOn (fun p => S.A (u • S.ψ 0 p.1) - S.A (v • S.ψ 1 p.2)) ((S.B 0).coprod (-S.B 1)) (ball 0 ρ)
      (R.nnnorm⁻¹ / 2) := fun p hp p' hp' => by
    have a := ((hu 0 _ (m p hp).1).2 _ (m p' hp').1).trans (mul_le_mul_of_nonneg_left (norm_fst_le (p - p')) (by positivity))
    have b := ((core_arithmetic_eq_lem_15176 1 _ (m p hp).2).2 _ (m p' hp').2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - p')) (by positivity))
    refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le a b).trans (le_of_eq ?_))
    · congr 1; simp; abel
    · push_cast; rw [hR]; ring
  have witt_subspace_eq_lem_336 := S.q0 S.y (u • S.y)
  have core_arithmetic_exists_lem_182 := S.q0 S.y (v • S.y)
  obtain ⟨s, hs⟩ : ∃ s, s = S.q S.y (u • S.y) + S.q S.y (v • S.y) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have sub : closedBall (0 : (Fin (d 0) → ℂ) × (Fin (d 1) → ℂ)) (2 * S.c * S.c * s) ⊆ ball 0 ρ := closedBall_subset_ball (by
    linarith [mul_le_mul_of_nonneg_left (show s ≤ 2 * (S.c * r) by linarith) (show 0 ≤ 2 * S.c * S.c by positivity)])
  obtain ⟨p, hp, e⟩ := ap.surjOn_closedBall_of_nonlinearRightInverse R (by positivity) sub (show (0 : Fin e → ℂ) ∈ _ by
    have a := (hu 0 0 (mem_ball_self h0)).1
    have b := (core_arithmetic_eq_lem_15176 1 0 (mem_ball_self h0)).1
    rw [mem_closedBall, dist_zero_left]
    refine (norm_sub_le_of_le (S.norm_le_lem_1164 a) (S.norm_le_lem_1164 b)).trans (le_of_eq ?_)
    rw [S.polynomial_rings_eq_lem_1186, S.polynomial_rings_eq_lem_1186, hs]; push_cast; rw [hR]; field_simp; ring)
  obtain ⟨p1', p2⟩ := m p (sub hp)
  obtain ⟨a1, -, -, polynomial_rings_le_lem_1128⟩ := S.norm_le_fld_4 0 _ (ball_subset_ball h1 p1')
  refine ⟨_, a1, _, (S.norm_le_fld_4 1 _ (ball_subset_ball h1 p2)).1, ?_, ?_⟩
  · rw [← (S.core_arithmetic_eq_lem_90 (hu 0 _ p1').1).2, ← (S.core_arithmetic_eq_lem_90 (core_arithmetic_eq_lem_15176 1 _ p2).1).2, sub_eq_zero.1 e]
  · refine (S.core_arithmetic_eq_lem_856 _ (u • S.y) _ (by linarith)).trans ?_
    rw [S.sumDef_142, ← hs, pow_succ', mul_assoc]
    have := polynomial_rings_le_lem_1128.trans ((norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp))
    exact mul_le_mul_of_nonneg_left (by linarith [tensorPower combinatoricsGraphDef_634 s0 (show 0 < 2 by omega), tensorPower combinatoricsGraphDef_634 s0 (show 2 < 3 by omega)]) c0.le

variable {Ω : Set X} {ι : Type} {s : ι → Fin 2} {L : ι → Set X} {MatrixLinearNs718 : ι → G → Prop} {f : ι → X → ℂ}
theorem MatrixLinearNs1734.complex_analytic_eq_lem_4 {r ρ ε : ℝ} (h0 : 0 ≤ r) (h1 : S.c * r ≤ ρ) (h2 : S.c ^ 20 * ρ ≤ 1) (W : S.CoreArithmeticNs632 Ω η r s L MatrixLinearNs718 f) (hy : S.y ∈ Ω) (e0 : 0 ≤ ε)
    (ho : ∀ a, ∀ x ∈ L a, ∀ z ∈ L a, S.q S.y x ≤ S.c ^ 6 * ρ → S.q S.y z ≤ S.c ^ 6 * ρ → ‖f a z - f a x‖ ≤ ε) :
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q S.y x ≤ ρ → S.q S.y z ≤ ρ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * ε := by
  have c0 := S.coeff_eq_lem_2
  have combinatoricsGraphDef_634 := Q.combinatoricsGraphDef_634
  have hN := Q.mvpoly_poly_deriv_eq_lem_24
  obtain ⟨r₁, abelianHeightsDef_526, r1⟩ : ∃ r₁ > 0, S.c ^ 9 * r₁ = 1 := ⟨(S.c ^ 9)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  rw [inv_eq_of_mul_eq_one_right r1] at hN
  have core_arithmetic_eq_lem_23628 : r ≤ ρ := by nlinarith
  have IsCoreArithmeticExistsPred468 := h0.trans core_arithmetic_eq_lem_23628
  have linear_recurrence_eq_lem_476 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526.le (show 0 < 1 by omega)
  have linear_recurrence_eq_lem_486 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526.le (show 1 < 8 by omega)
  have linear_recurrence_eq_lem_500 := tensorPower combinatoricsGraphDef_634 abelianHeightsDef_526.le (show 8 < 9 by omega)
  have convexMeasureDef_642 := tensorPower combinatoricsGraphDef_634 IsCoreArithmeticExistsPred468 (show 0 < 4 by omega)
  have l1 := tensorPower combinatoricsGraphDef_634 IsCoreArithmeticExistsPred468 (show 4 < 5 by omega)
  have sqrtNormIntegralDef := tensorPower combinatoricsGraphDef_634 IsCoreArithmeticExistsPred468 (show 5 < 6 by omega)
  have core_arithmetic_le_lem_1308 := tensorPower combinatoricsGraphDef_634 IsCoreArithmeticExistsPred468 (show 6 < 9 by omega)
  have core_arithmetic_le_lem_2090 := tensorPower combinatoricsGraphDef_634 IsCoreArithmeticExistsPred468 (show 9 < 20 by omega)
  have hT := Q.combinatorics_graph_exists_lem_98 (r := r₁ + 2 * r₁) (by positivity) (by linarith)
  have hη : r₁ + 2 * r₁ ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h5 : 2 * (S.c ^ 4 * ρ) ≤ η := le_of_mul_le_mul_left (le_trans (by linarith) Q.hη) c0
  have h3 : ρ ≤ r₁ := le_of_mul_le_mul_left (show S.c ^ 9 * _ ≤ S.c ^ 9 * _ by linarith) (by positivity)
  have PolynomialRingsNs1990 : ∀ κ : G, κ⁻¹ * κ ∈ S.N r₁ := fun κ => (inv_mul_cancel κ).symm ▸ S.nm abelianHeightsDef_526.le Q.one
  have hV := Q.mul r₁ r₁ abelianHeightsDef_526.le (by linarith) abelianHeightsDef_526.le
  have h7 : ρ ≤ S.c ^ 6 * ρ := by linarith
  have h_step_hyp_17590 : ∀ κ : G, κ • S.y = S.y → ∀ x, S.q S.y (κ • x) = S.q S.y x := fun κ h x => by rw [← S.sumDef_142 κ S.y x, h]
  let P := fun (κ : G) a g => κ⁻¹ * g ∈ S.N (r₁ + 2 * r₁) ∧ MatrixLinearNs718 a g ∧ S.q S.y (g • S.y) ≤ ρ
  have H1 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → s a = 0 → s b = 1 →
      ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 2 * ε := fun κ hκ a g b g' ⟨a1, a3, polynomial_rings_le_lem_1128⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ polynomialRingsDef_692 artin_galois_le_lem_2234 => by
    obtain ⟨x, hx, z, hz, e, hq⟩ := hT _ a1 _ mvpoly_poly_eq_lem_1986
    simp only [mul_smul, smul_left_cancel_iff, h_step_hyp_17590 κ⁻¹ (inv_smul_eq_iff.2 hκ.symm)] at e hq
    have hq' := hq.trans (mul_le_mul_of_nonneg_left (add_le_add polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690) (by positivity))
    obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, complexAnalyticDef_128, complexAnalyticDef_66⟩ := W.core_arithmetic_eq_lem_11764 κ (hκ.symm ▸ hy) a b polynomialRingsDef_692 artin_galois_le_lem_2234 _ (S.nm hη a1) _ (S.nm hη mvpoly_poly_eq_lem_1986) (by rwa [mul_inv_cancel_left])
      (by rwa [mul_inv_cancel_left]) (g • x) ⟨(W.fr a g a3 x).2 (polynomialRingsDef_692 ▸ hx), e ▸ (W.fr b g' polynomial_rings_eq_lem_3516 z).2 (artin_galois_le_lem_2234 ▸ hz)⟩
      (by rw [hκ]; linarith)
    have h_le_hyp_11112 : S.q S.y w ≤ S.c ^ 6 * ρ := (S.core_arithmetic_eq_lem_856 _ (g • x) _ (by linarith)).trans (by
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le)
    have u1 := ho a w abelianHeightsDef_260 _ (W.IsConvexMeasureExistsPred2 a3) h_le_hyp_11112 (polynomial_rings_le_lem_1128.trans h7)
    have core_arithmetic_eq_lem_20322 := ho b _ (W.IsConvexMeasureExistsPred2 polynomial_rings_eq_lem_3516) w complexAnalyticDef_38 (polynomial_rings_exists_lem_690.trans h7) h_le_hyp_11112
    rw [← complexAnalyticDef_66] at core_arithmetic_eq_lem_20322
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f a w) (f b (g' • S.y))]
  have H0 : ∀ p : G, p • S.y = S.y → ∀ i, ∃ a g, s a = i ∧ ∀ κ, κ⁻¹ * p ∈ S.N r₁ → P κ a g := fun p hp i => by
    obtain ⟨a, polynomialRingsDef_692, u, hu, fa⟩ := W.den p (hp.symm ▸ hy) i
    exact ⟨a, p * u, polynomialRingsDef_692, fun κ hκ => ⟨mul_assoc κ⁻¹ p u ▸ hV _ hκ _ (S.nm (core_arithmetic_eq_lem_23628.trans h3) hu), fa, by
      rw [mul_smul, h_step_hyp_17590 p hp]; exact (S.convex_measure_exists_lem_6 h0 hu).trans h1⟩⟩
  have H2 : ∀ κ : G, κ • S.y = S.y → ∀ a g b g', P κ a g → P κ b g' → ‖f a (g • S.y) - f b (g' • S.y)‖ ≤ 4 * ε :=
    fun κ hκ a g b g' ha hb => by
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two (s a) with polynomialRingsDef_692 | polynomialRingsDef_692 <;> rcases two (s b) with artin_galois_le_lem_2234 | artin_galois_le_lem_2234
    · obtain ⟨o, u, matrix_linear_le_lem_1054, h⟩ := H0 κ hκ 1
      have h := h κ (PolynomialRingsNs1990 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ ha h polynomialRingsDef_692 matrix_linear_le_lem_1054,
        H1 κ hκ _ _ _ _ hb h artin_galois_le_lem_2234 matrix_linear_le_lem_1054, norm_sub_rev (f o (u • S.y)) (f b (g' • S.y))]
    · linarith [H1 κ hκ _ _ _ _ ha hb polynomialRingsDef_692 artin_galois_le_lem_2234]
    · linarith [H1 κ hκ _ _ _ _ hb ha artin_galois_le_lem_2234 polynomialRingsDef_692, norm_sub_rev (f a (g • S.y)) (f b (g' • S.y))]
    · obtain ⟨o, u, matrix_linear_le_lem_1054, h⟩ := H0 κ hκ 0
      have h := h κ (PolynomialRingsNs1990 κ)
      linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f o (u • S.y)) (f b (g' • S.y)), H1 κ hκ _ _ _ _ h ha matrix_linear_le_lem_1054 polynomialRingsDef_692,
        H1 κ hκ _ _ _ _ h hb matrix_linear_le_lem_1054 artin_galois_le_lem_2234, norm_sub_rev (f a (g • S.y)) (f o (u • S.y))]
  intro a b
  have : Nonempty ι := ⟨a⟩
  choose! o u _ hu using fun p hp => H0 p hp 0
  have MatrixLinearNs1458 : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ ρ → ‖f a x - f (o 1) (u 1 • S.y)‖ ≤ (4 + 4 * N) * ε := fun a x hx hq => by
    obtain ⟨g, rfl, hg⟩ := W.cls a x hx
    obtain ⟨g', m, e⟩ := Q.sec (r₁ / S.c) _ (by positivity) ((div_le_one c0).2 (by linarith)) (hq.trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := (S.c ^ 9) ^ 2) ?_ (by positivity)
      rw [← mul_pow, r1]; linarith))
    have hκ : (g'⁻¹ * g) • S.y = S.y := by rw [mul_smul, ← e, inv_smul_smul]
    have h := Q.val_lt_lem_128 _ _ m _ hκ
    rw [mul_div_cancel₀ _ c0.ne', mul_assoc, mul_inv_cancel_left] at h
    generalize g'⁻¹ * g = κ at h hκ
    have u1 := H2 κ hκ a g _ _ ⟨S.nm (by linarith) h, hg, hq⟩ (hu κ hκ κ (PolynomialRingsNs1990 κ))
    have core_arithmetic_eq_lem_20322 := hN (fun p => f (o p) (u p • S.y)) (4 * ε) (fun κ p hκ hp m =>
      H2 κ hκ _ _ _ _ (hu p hp κ m) (hu κ hκ κ (PolynomialRingsNs1990 κ))) κ hκ
    linarith [norm_sub_le_norm_sub_add_norm_sub (f a (g • S.y)) (f (o κ) (u κ • S.y)) (f (o 1) (u 1 • S.y))]
  intro x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  linarith [norm_sub_le_norm_sub_add_norm_sub (f a x) (f (o 1) (u 1 • S.y)) (f b z), MatrixLinearNs1458 a x hx witt_subspace_eq_lem_336, MatrixLinearNs1458 b z hz core_arithmetic_exists_lem_182,
    norm_sub_rev (f b z) (f (o 1) (u 1 • S.y))]

theorem MatrixLinearNs1734.IsSubmoduleAbsExistsPred20 {δ τ : ℝ} (t0 : 0 < τ) (s1 : S.c ^ 9 * δ < 1) (t1 : S.c * τ ≤ δ) (t2 : S.c ^ 20 * τ ≤ 1)
    (W : S.CoreArithmeticNs632 Ω η (τ ^ 2) s L MatrixLinearNs718 f) : ∀ p ∈ Ω, (∀ a, ∀ x ∈ L a, S.q p x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1) →
    ∀ a b, ∀ x ∈ L a, ∀ z ∈ L b, S.q p x ≤ δ * τ → S.q p z ≤ δ * τ → ‖f a x - f b z‖ ≤ (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) :=
    fun p hp hb a b x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 => by
  have c0 := S.coeff_eq_lem_2
  have combinatoricsGraphDef_634 := Q.combinatoricsGraphDef_634
  have d0 := (mul_pos c0 t0).trans_le t1
  have matrix_linear_le_lem_2088 := tensorPower combinatoricsGraphDef_634 t0.le (show 0 < 20 by omega)
  have d1 := tensorPower combinatoricsGraphDef_634 d0.le (show 0 < 6 by omega)
  have d2 := tensorPower combinatoricsGraphDef_634 d0.le (show 6 < 9 by omega)
  have d3 := tensorPower combinatoricsGraphDef_634 (mul_pos d0 t0).le (show 8 < 9 by omega)
  have core_arithmetic_le_lem_3474 : 0 ≤ S.c ^ 8 * (δ * τ) := by positivity
  obtain ⟨g, rfl⟩ := S.tr p
  obtain ⟨x, rfl⟩ : ∃ z', x = g • z' := ⟨g⁻¹ • x, by simp⟩
  obtain ⟨z, rfl⟩ : ∃ z', z = g • z' := ⟨g⁻¹ • z, by simp⟩
  have l : S.c ^ 6 * (δ * τ) ≤ τ := by rw [← mul_assoc]; exact mul_le_of_le_one_left t0.le (by linarith)
  have := Q.complex_analytic_eq_lem_4 (ρ := δ * τ) (ε := 2 * (S.c ^ 9 * δ)) (sq_nonneg τ) (by nlinarith) ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    t0.le (by linarith)) (by positivity)).trans t2) (W.matrix_linear_eq_lem_120 g (m := 1) fun _ _ =>
    differentiableOn_const 1) hp (by positivity) (fun a x hx z hz witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 => by
      simp only [Pi.one_apply, mul_one]
      refine W.absDef_2 hx hz t0 (by linarith) s1 (fun w hw hq => hb a w hw ((S.core_arithmetic_eq_lem_856 _ (g • x) _ (by rw [S.sumDef_142]; linarith)).trans ?_)) ?_
      · rw [S.sumDef_142]; nlinarith
      · have := S.core_arithmetic_eq_lem_856 x S.y z (by rw [S.qs]; linarith)
        rw [S.qs x S.y] at this
        rw [S.sumDef_142]
        linarith [mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_left (add_le_add witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182) c0.le)) c0.le])
    a b x hx z hz (S.sumDef_142 g _ _ ▸ witt_subspace_eq_lem_336) (S.sumDef_142 g _ _ ▸ core_arithmetic_exists_lem_182)
  simpa using this

theorem MatrixLinearNs1734.matrix_linear_prop_of_mvpoly_poly_lem_16 : ∃ (m : ℕ) (i : Fin m → Fin 2) (b : ∀ j, Fin (d (i j)) → ℂ) (T : (Fin m → ℂ) →L[ℂ] (Fin e → ℂ))
    (T' : (Fin e → ℂ) →L[ℂ] (Fin m → ℂ)), e * 2 = m ∧ (∀ a, T (T' a) = a ∧ ‖T' a‖ ≤ ‖a‖) ∧ (∀ w, ‖T w‖ ≤ S.c ^ 4 * ‖w‖) ∧
    ∀ j, ‖b j‖ ≤ S.c ^ 4 ∧ T (Pi.single j 1) = S.B (i j) (b j) := by
  have c0 := S.coeff_eq_lem_2
  choose b hb hb' using Q.artin_galois_eq_of_matrix_lem
  let E := (finProdFinEquiv : Fin e × Fin 2 ≃ _)
  let b' := fun j => b (Pi.single (E.symm j).1 1) (E.symm j).2
  let T : (Fin (e * 2) → ℂ) →L[ℂ] (Fin e → ℂ) := ∑ j, (ContinuousLinearMap.proj j).smulRight (S.B (E.symm j).2 (b' j))
  have hT : ∀ w, T w = ∑ j, w j • S.B (E.symm j).2 (b' j) := fun w => by simp [T]
  have n : ∀ j, ‖b' j‖ ≤ S.c := fun j => (hb' _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])
  refine ⟨_, fun j => (E.symm j).2, b', T, ContinuousLinearMap.pi fun j => .proj (E.symm j).1, rfl, fun a => ⟨?_, ?_⟩, fun w => ?_,
    fun j => ⟨(n j).trans (le_self_pow₀ S.c1 four_ne_zero), ?_⟩⟩
  · rw [hT]
    refine (E.symm.sum_comp fun p => a p.1 • S.B p.2 (b (Pi.single p.1 1) p.2)).trans ?_
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← smul_add, hb]
    exact (pi_eq_sum_univ' a).symm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm a _
  · rw [hT]
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le (mul_le_mul (norm_le_pi_norm w j) ((Q.matrix_linear_le_lem_1332 _ _).trans
      (mul_le_mul_of_nonneg_left (n j) c0.le)) (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
    linarith [mul_le_mul_of_nonneg_right Q.mvpoly_poly_eq_lem_1066 (show 0 ≤ S.c ^ 2 * ‖w‖ by positivity), tensorPower Q.combinatoricsGraphDef_634 (norm_nonneg w) (show 3 < 4 by omega),
      show 0 ≤ S.c ^ 3 * ‖w‖ by positivity]
  · rw [hT, Finset.sum_eq_single j (fun k _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

omit Q in
def IsFinrankSubmoduleAbsExistsPred8 : Prop := ∀ (e : ℕ) (δ : ℝ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) → (∀ x ∈ ball 0 2, ∀ j, ∃ φ : ℂ → ℂ,
  DifferentiableOn ℂ φ (ball 0 2) ∧ ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) → 0 < δ →
    ∃ Φ, DifferentiableOn ℂ Φ (ball 0 1) ∧ ∀ x ∈ ball 0 1, ‖Ψ x - Φ x‖ ≤ 3 ^ (e + 1) * δ
variable (ap : IsFinrankSubmoduleAbsExistsPred8) {R B σ δ τ : ℝ} (ArtinGaloisNs1956 : 1 ≤ R) (hB : B = S.c * R * (S.c ^ 4 * 2)) (s0 : 0 < σ) (hδ : δ = S.c ^ 8 * σ * B)
  (s1 : S.c ^ 9 * δ < 1) (t0 : 0 < τ) (t1 : B * τ ≤ σ ^ 2) (W : S.CoreArithmeticNs632 Ω η (τ ^ 2) s L MatrixLinearNs718 f)
include ArtinGaloisNs1956 hB s0 hδ s1 t0 t1
theorem MatrixLinearNs1734.artin_galois_eq_lem_3910 : S.c * R ≤ B ∧ 1 ≤ B ∧ R ≤ B ∧ S.c ^ 8 * σ ≤ δ ∧ S.c ^ 17 * σ < 1 ∧ B * τ ≤ σ ∧ τ ≤ B * τ := by
  have c0 := S.coeff_eq_lem_2
  have a : R ≤ S.c * R := le_mul_of_one_le_left (by linarith) S.c1
  have b : S.c * R ≤ B := hB ▸ le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ S.c1 (n := 4)])
  have c : S.c ^ 8 * σ ≤ δ := hδ ▸ le_mul_of_one_le_right (by positivity) (by linarith)
  have d : S.c ^ 17 * σ < 1 := by linarith [mul_le_mul_of_nonneg_left c (show 0 ≤ S.c ^ 9 by positivity)]
  exact ⟨b, by linarith, a.trans b, c, d, t1.trans (pow_le_of_le_one s0.le (by linarith [tensorPower Q.combinatoricsGraphDef_634 s0.le (show 0 < 17 by omega)])
    two_ne_zero), le_mul_of_one_le_left t0.le (by linarith)⟩
theorem MatrixLinearNs1734.matrix_linear_le_lem_1556 {ρ : ℝ} (h_step_hyp_18308 : ρ ≤ 1) (h_eq_hyp_936 : S.c ^ 3 * ρ = 1) : (0 < δ ∧ δ ≤ 2 * S.c ∧ B * τ < ρ ∧ σ ≤ 1 ∧ S.c * σ ≤ 1) ∧
    (S.c * σ + 2 * τ ^ 2 ≤ 2 * (S.c * σ) ∧ S.c * (B * τ) < 1 ∧ S.c * R * τ < 1 ∧ S.c ^ 2 * τ ≤ δ / 2) ∧ S.c * τ ≤ δ ∧
    S.c ^ 20 * τ ≤ 1 ∧ S.c * (2 * (S.c * σ)) ≤ ρ ∧ S.c * (S.c * (2 * (S.c * σ))) ≤ S.c ^ 8 * σ / 2 * ρ := by
  have c0 := S.coeff_eq_lem_2
  have combinatoricsGraphDef_634 := Q.combinatoricsGraphDef_634
  obtain ⟨a1, a2, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := Q.artin_galois_eq_lem_3910 ArtinGaloisNs1956 hB s0 hδ s1 t0 t1
  have linear_recurrence_eq_lem_476 := tensorPower combinatoricsGraphDef_634 s0.le (show 0 < 1 by omega)
  have linear_recurrence_eq_lem_486 := tensorPower combinatoricsGraphDef_634 s0.le (show 1 < 2 by omega)
  have linear_recurrence_eq_lem_500 := tensorPower combinatoricsGraphDef_634 s0.le (show 2 < 3 by omega)
  have linear_recurrence_eq_lem_320 := tensorPower combinatoricsGraphDef_634 s0.le (show 3 < 5 by omega)
  have linear_recurrence_eq_lem_372 := tensorPower combinatoricsGraphDef_634 s0.le (show 5 < 6 by omega)
  have core_arithmetic_le_of_matrix_zmod_lem := tensorPower combinatoricsGraphDef_634 s0.le (show 6 < 8 by omega)
  have core_arithmetic_eq_lem_17608 := tensorPower combinatoricsGraphDef_634 s0.le (show 8 < 17 by omega)
  have core_arithmetic_eq_lem_21820 : S.c ^ 3 * σ ≤ ρ := le_of_mul_le_mul_left (show S.c ^ 3 * _ ≤ S.c ^ 3 * _ by linarith) (by positivity)
  have d0 : 0 < δ := by linarith
  have d1 := tensorPower combinatoricsGraphDef_634 d0.le (show 0 < 9 by omega)
  have t2 : B * τ < ρ := by linarith
  have matrix_linear_le_lem_2088 : τ ^ 2 ≤ τ := pow_le_of_le_one t0.le (by linarith) two_ne_zero
  have matrix_linear_eq_lem_12402 := mul_le_mul_of_nonneg_left (polynomial_rings_exists_lem_148.trans polynomial_rings_le_lem_1056) (show 0 ≤ S.c ^ 2 by positivity)
  have matrix_linear_prop_lem_1706 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1056 c0.le
  have matrix_linear_eq_lem_1684 : S.c * R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a1 t0.le]
  have t8 := mul_le_mul_of_nonneg_left (polynomial_rings_exists_lem_148.trans t1) (show 0 ≤ S.c ^ 20 by positivity)
  have t9 := mul_le_one₀ polynomial_rings_le_lem_1128.le (show 0 ≤ S.c ^ 3 * σ by positivity) (core_arithmetic_eq_lem_21820.trans h_step_hyp_18308)
  exact ⟨⟨d0, by linarith, t2, by linarith, by linarith⟩, ⟨by linarith, by linarith, matrix_linear_eq_lem_1684, by linarith⟩,
    by linarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_148 c0.le], by linarith, by linarith,
    by linarith [congrArg (S.c ^ 5 * σ * ·) h_eq_hyp_936]⟩
include ap W
theorem MatrixLinearNs1734.core_arithmetic_eq_lem_236 (h_step_hyp_61992 : ∀ x, S.q S.y x ≤ 1 → x ∈ Ω) (hf : ∀ a, ∀ x ∈ L a, S.q S.y x ≤ S.c * (B + 2 * S.c) * τ → ‖f a x‖ ≤ 1) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ z, S.q S.y z < R * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ →
      ‖f a x - φ (S.A z)‖ ≤ (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) := by
  have c0 := S.coeff_eq_lem_2
  have combinatoricsGraphDef_634 := Q.combinatoricsGraphDef_634
  have MatrixLinearNs996 := Q.MatrixLinearNs996
  obtain ⟨m, i, b, T, T', hm, hT, matrix_linear_mem_lem_2576, hb⟩ := Q.matrix_linear_prop_of_mvpoly_poly_lem_16
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, h_step_hyp_18308, matrix_linear_eq_zero_lem_828, h_eq_hyp_936⟩ := Q.rho
  obtain ⟨⟨d0, d1, t2, a1, a2⟩, ⟨a3, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, matrix_linear_eq_lem_12402⟩, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := Q.matrix_linear_le_lem_1556 ArtinGaloisNs1956 hB s0 hδ s1 t0 t1 h_step_hyp_18308 h_eq_hyp_936
  have ho := Q.IsSubmoduleAbsExistsPred20 t0 s1 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 W
  rw [hm]
  have prop_fld_754 : 0 < (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) := by positivity
  generalize (8 + 8 * N) * (2 * (S.c ^ 9 * δ)) = ω at ho prop_fld_754
  have hV := fun u (m : u ∈ S.N (2 * (S.c * σ))) => polynomial_rings_eq_lem_5700 S IsCoreArithmeticExistsPred468 matrix_linear_eq_zero_lem_828 (by positivity) polynomial_rings_exists_lem_148 a7 m
  have h_ne_zero_hyp_1158 : 0 ≤ S.c ^ 4 := by positivity
  clear polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 matrix_linear_eq_zero_lem_828 h_eq_hyp_936 s1
  generalize S.c ^ 4 = β at hB matrix_linear_mem_lem_2576 hb h_ne_zero_hyp_1158
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ‖κ‖ = S.c * R * τ := ⟨(S.c * R * τ : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have h_step_hyp_51258 : 0 < ‖κ‖ := by rw [hκ]; positivity
  have polynomial_rings_eq_lem_418 : ∀ x : ℝ, x ≤ β * 2 → ‖κ‖ * x ≤ B * τ := fun x h => (mul_le_mul_of_nonneg_left h h_step_hyp_51258.le).trans (le_of_eq (by
    rw [hκ, hB]; ring))
  have hp : ∀ w ∈ ball 0 2, κ • T w ∈ ball 0 1 ∧ S.q S.y (S.χ (κ • T w)) ≤ B * τ := fun w hw => by
    have n : ‖κ • T w‖ ≤ B * τ := norm_smul κ (T w) ▸ polynomial_rings_eq_lem_418 _ ((matrix_linear_mem_lem_2576 w).trans (by gcongr; exact (mem_ball_zero_iff.1 hw).le))
    have h := mem_ball_zero_iff.2 (show ‖κ • T w‖ < 1 by linarith)
    exact ⟨h, (S.norm_le_lem_1006 h).trans n⟩
  have core_arithmetic_eq_lem_15176 : ∀ z, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (S.q S.y z ≤ B * τ → ∀ a, ∀ x ∈ L a, S.q z x ≤ δ * τ → ‖f a x - v‖ ≤ ω) := fun z => by
    by_cases h : S.q S.y z ≤ B * τ ∧ ∃ a, ∃ x ∈ L a, S.q z x ≤ δ * τ
    · obtain ⟨h, a, x, hx, hq⟩ := h
      have combinatoricsGraphDef_40 : ∀ a, ∀ x ∈ L a, S.q z x ≤ 2 * S.c * τ → ‖f a x‖ ≤ 1 := fun a x hx hq => hf a x hx
        ((S.core_arithmetic_eq_lem_856 _ z _ (by linarith)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le))
      exact ⟨f a x, combinatoricsGraphDef_40 a x hx (hq.trans (mul_le_mul_of_nonneg_right d1 t0.le)), fun _ a' x' hx' hq' =>
        ho z (h_step_hyp_61992 z (by linarith)) combinatoricsGraphDef_40 a' a x' hx' x hx hq' hq⟩
    · exact ⟨0, by simp, fun h1 a x hx hq => (h ⟨h1, a, x, hx, hq⟩).elim⟩
  choose val v1 v2 using core_arithmetic_eq_lem_15176
  obtain ⟨Φ, hΦ, h_step_hyp_48670⟩ := ap _ ω (fun w => val (S.χ (κ • T w))) (fun w => v1 _) (fun w hw j => by
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hp _ (matrix_eq_lem_724 hw j (mem_ball_self two_pos))
    obtain ⟨g, hg, e⟩ := Q.sec σ _ s0.le a1 (complexAnalyticDef_38.trans t1)
    obtain ⟨a, polynomialRingsDef_692, u, hu, fa⟩ := W.den g (h_step_hyp_61992 _ (by rw [e]; linarith)) (i j)
    have mv := hV _ (S.nm a3 (Q.mul _ _ (by positivity) a2 (sq_nonneg τ) g hg u hu)) (i j)
    have nb : ∀ t ∈ ball (0 : ℂ) 2, ‖t • κ • b j‖ ≤ B * τ := fun t ht => by
      rw [smul_comm, norm_smul, norm_smul, mul_comm ‖t‖]
      exact polynomial_rings_eq_lem_418 _ (mul_le_mul (hb j).1 (mem_ball_zero_iff.1 ht).le (norm_nonneg _) h_ne_zero_hyp_1158)
    have coreArithmeticDef_2492 : ∀ t ∈ ball (0 : ℂ) 2, t • κ • b j ∈ ball 0 ρ := fun t ht => mem_ball_zero_iff.2 ((nb t ht).trans_lt t2)
    refine ⟨_, (W.artin_galois_prop_lem_1672 a (g * u) (i j)).comp (f := fun t : ℂ => t • κ • b j) (by fun_prop)
      fun t ht => ball_subset_ball h_step_hyp_18308 (coreArithmeticDef_2492 t ht), fun t ht => ?_⟩
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := mv _ (coreArithmeticDef_2492 t ht)
    obtain ⟨p1, p2⟩ := hp _ (matrix_eq_lem_724 hw j ht)
    rw [norm_sub_rev]
    refine v2 _ p2 a _ ((W.fr a _ fa _).2 (by rw [polynomialRingsDef_692]; exact (S.norm_le_fld_4 _ _ (ball_subset_ball h_step_hyp_18308 (coreArithmeticDef_2492 t ht))).1)) ?_
    have abelian_heights_eq_lem_2914 := log_sum_prod_exists_lem 0 (mem_ball_self IsCoreArithmeticExistsPred468)
    have val_fld_1812 := S.IsSumZmodLePred8 (mv 0 (mem_ball_self IsCoreArithmeticExistsPred468)).1 (z := g • S.y) (by rw [e]; linarith [mul_le_mul_of_nonneg_left complexAnalyticDef_38 c0.le])
    have val_fld_5106 := S.convex_measure_exists_lem_6 (sq_nonneg τ) hu
    rw [S.polynomial_rings_eq_lem_1186] at abelian_heights_eq_lem_2914 val_fld_1812
    rw [sub_zero] at abelian_heights_eq_lem_2914
    rw [show S.q ((g * u) • S.y) (g • S.y) = S.q S.y (u • S.y) by rw [mul_smul, S.sumDef_142, S.qs], e, (S.norm_le_fld_2 _ abelianHeightsDef_260).1] at val_fld_1812
    have val_fld_2816 : S.c ^ 8 * σ / 2 * ‖t • κ • b j‖ ≤ δ / 2 * τ :=
      (mul_le_mul_of_nonneg_left (nb t ht) (by positivity)).trans (le_of_eq (by rw [hδ]; ring))
    have e2 : Function.update w j t = Function.update w j 0 + t • Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    rw [← (S.core_arithmetic_eq_lem_90 m1).2]
    refine ((S.norm_le_fld_2 _ p1).2 _ (S.core_arithmetic_eq_lem_90 m1).1).2.trans ?_
    rw [norm_sub_rev]
    refine le_trans (le_of_eq ?_) ((norm_add_le_of_le abelian_heights_eq_lem_2914 val_fld_1812).trans (by
      linarith [mul_le_mul_of_nonneg_left val_fld_5106 c0.le, mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12402 t0.le]))
    rw [e2, map_add, map_smul, map_smul, map_smul, (hb j).2, smul_add, smul_comm κ t]
    congr 1; abel) prop_fld_754
  have hw : ∀ z, S.q S.y z < R * τ → κ⁻¹ • T' (S.A z) ∈ ball 0 1 ∧ S.χ (κ • T (κ⁻¹ • T' (S.A z))) = z := fun z hz => by
    have h : S.c * S.q S.y z < S.c * R * τ := by linarith [mul_lt_mul_of_pos_left hz c0]
    refine ⟨?_, by rw [map_smul, smul_inv_smul₀ (norm_pos_iff.1 h_step_hyp_51258), (hT _).1, (S.core_arithmetic_eq_lem_90 (h.trans matrix_linear_eq_lem_1684)).2]⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, inv_mul_lt_one₀ h_step_hyp_51258, hκ]
    exact ((hT _).2.trans (S.norm_le_lem_1164 (h.trans matrix_linear_eq_lem_1684))).trans_lt h
  refine ⟨fun ξ => Φ (κ⁻¹ • T' ξ), hΦ.comp (f := fun ξ => κ⁻¹ • T' ξ) (by fun_prop) (by
    rintro _ ⟨z, hz, rfl⟩; exact (hw z hz).1), fun z hz a x hx hq => ?_⟩
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hw z hz
  have u1 := h_step_hyp_48670 _ abelianHeightsDef_260
  have core_arithmetic_eq_lem_20322 := (hp _ (ball_subset_ball one_le_two abelianHeightsDef_260)).2
  rw [complexAnalyticDef_38] at u1 core_arithmetic_eq_lem_20322
  linarith [v2 z core_arithmetic_eq_lem_20322 a x hx hq, norm_sub_le_norm_sub_add_norm_sub (f a x) (val z) (Φ (κ⁻¹ • T' (S.A z)))]

theorem MatrixLinearNs1734.fin {j : G → X → ℂ} {w : X → ℝ} (J : S.MatrixLinearNs44 j w) {V ε : ℝ} (hV : Real.exp (S.c * (S.c * (B + 2 * S.c)) ^ 2) ≤ V)
    (hε : Real.exp S.c * (2 * V * S.c * δ) + (1 + 3 ^ (e * 2 + 1)) * ((8 + 8 * N) * (2 * (S.c ^ 9 * δ))) * V ≤ ε) {k : ℕ}
    (hk : k * τ ^ 2 = 1) (hf : ∀ a, ∀ x ∈ L a, ‖f a x‖ ^ 2 * w x ^ k ≤ 1) (p : G) (h_step_hyp_61992 : ∀ x, S.q (p • S.y) x ≤ 1 → x ∈ Ω) :
    ∃ φ, DifferentiableOn ℂ φ (S.A '' {z | S.q S.y z < R * τ}) ∧ ∀ g : G, S.q S.y (g • S.y) < R * τ →
      (∃ a x, (p * g) • x ∈ L a ∧ S.q S.y x < δ * τ) ∧ ∀ a x, (p * g) • x ∈ L a → S.q S.y x < δ * τ →
        ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c ∧
        ‖f a ((p * g) • x) / j (p * g) x ^ k * j g S.y ^ k - φ (S.A (g • S.y))‖ ≤ ε := by
  have c0 := S.coeff_eq_lem_2
  have c1 := S.c1
  obtain ⟨-, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := Q.artin_galois_eq_lem_3910 ArtinGaloisNs1956 hB s0 hδ s1 t0 t1
  have linear_recurrence_eq_lem_476 := tensorPower Q.combinatoricsGraphDef_634 s0.le (show 0 < 1 by omega)
  have linear_recurrence_eq_lem_486 := tensorPower Q.combinatoricsGraphDef_634 s0.le (show 1 < 8 by omega)
  have core_arithmetic_eq_lem_17608 := tensorPower Q.combinatoricsGraphDef_634 s0.le (show 8 < 17 by omega)
  have core_arithmetic_le_lem_3474 : 0 < δ := by linarith
  have d2 : S.c * δ < 1 := by linarith [tensorPower Q.combinatoricsGraphDef_634 core_arithmetic_le_lem_3474.le (show 1 < 9 by omega), mul_pos c0 core_arithmetic_le_lem_3474]
  have h_eq_hyp_3670 : S.c * τ < δ := by linarith [mul_le_mul_of_nonneg_left (polynomial_rings_exists_lem_148.trans polynomial_rings_le_lem_1056) c0.le]
  have t2 : R * τ < 1 := by linarith [mul_le_mul_of_nonneg_right a2 t0.le]
  have matrix_linear_le_lem_2088 : τ < 1 := by linarith
  have matrix_linear_eq_zero_lem_172 := (Real.exp_pos _).trans_le hV
  obtain ⟨M, hM⟩ : ∃ M : ℂ, ‖M‖ = V := ⟨V, Complex.norm_of_nonneg matrix_linear_eq_zero_lem_172.le⟩
  have MatrixLinearNs328 := norm_pos_iff.1 (hM ▸ matrix_linear_eq_zero_lem_172)
  obtain ⟨φ, hφ, h⟩ := Q.core_arithmetic_eq_lem_236 ap ArtinGaloisNs1956 hB s0 hδ s1 t0 t1 (W.matrix_linear_eq_lem_120 p (m := fun x => (j p x ^ k * M)⁻¹) fun g i =>
    (((J.h1 p g i).pow k).mul_const M).inv fun a _ => mul_ne_zero (pow_ne_zero _ (J.matrix_linear_ne_zero_of_matrix_lem_2 _ _)) MatrixLinearNs328)
    (fun x hx => h_step_hyp_61992 _ (by rwa [S.sumDef_142])) fun a x hx hq => by
      rw [← div_eq_mul_inv, ← div_div, norm_div, hM, div_le_one matrix_linear_eq_zero_lem_172]
      exact (J.IsMvpolyPolyCardExistsPred10 hk hq (hf a _ hx)).trans hV
  refine ⟨fun ξ => φ ξ * M, hφ.mul_const M, fun g hg => ⟨?_, fun a x hx hq => ?_⟩⟩
  · obtain ⟨a, -, u, hu, fa⟩ := W.den (p * g) (h_step_hyp_61992 _ (by rw [mul_smul, S.sumDef_142]; linarith)) 0
    exact ⟨a, u • S.y, mul_smul (p * g) u S.y ▸ W.IsConvexMeasureExistsPred2 fa, (S.convex_measure_exists_lem_6 (sq_nonneg τ) hu).trans_lt (by
      linarith [mul_lt_mul_of_pos_right h_eq_hyp_3670 t0])⟩
  have convexMeasureDef_642 : S.c * S.q S.y x ≤ S.c * δ * τ := by linarith [mul_lt_mul_of_pos_left hq c0]
  have l1 : S.c * δ * τ < τ := mul_lt_of_lt_one_left t0 d2
  have sqrtNormIntegralDef : S.c * S.q S.y x < 1 := by linarith
  have mvpoly_poly_eq_lem_1986 : ‖f a ((p * g) • x) / j (p * g) x ^ k‖ ≤ Real.exp S.c := by
    simpa using J.IsMvpolyPolyCardExistsPred10 (R := 1) hk (by linarith [le_mul_of_one_le_left (S.q0 S.y x) c1]) (hf a _ hx)
  refine ⟨mvpoly_poly_eq_lem_1986, ?_⟩
  have polynomial_rings_eq_lem_4406 := matrix_linear_eq_lem_2540 (f := fun a => j g (S.χ a) ^ k) (ρ := τ) (M := V) (((J.h2 g).pow k).mono (ball_subset_ball (by linarith)))
    (fun a ha => (J.cont_measurable_norm_eq_lem (x := g • S.χ a) (R := S.c * (B + 2 * S.c)) hk ((S.core_arithmetic_eq_lem_856 _ (g • S.y) _ (by linarith)).trans (by
      have := (S.norm_le_lem_1006 (ball_subset_ball (by linarith) ha)).trans (mem_ball_zero_iff.1 ha).le
      rw [S.sumDef_142, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right a2 t0.le, le_mul_of_one_le_left t0.le c1]) c0.le)) (by
      rw [norm_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_pow, mul_comm, J.norm_sum_eq_lem_28]
      exact pow_le_one₀ (J.polynomial_rings_lt_lem_158 _).1.le (J.polynomial_rings_lt_lem_158 _).2.1)).trans hV) (z := S.A x) (mem_ball_zero_iff.2 (by linarith [S.norm_le_lem_1164 sqrtNormIntegralDef]))
  rw [(S.core_arithmetic_eq_lem_90 sqrtNormIntegralDef).2, S.prop_fld_28, sub_zero, norm_sub_rev] at polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : 2 * V / τ * ‖S.A x‖ ≤ 2 * V * S.c * δ :=
    (mul_le_mul_of_nonneg_left ((S.norm_le_lem_1164 sqrtNormIntegralDef).trans convexMeasureDef_642) (by positivity)).trans (le_of_eq (by field_simp))
  have polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_right (h (g • S.y) hg a (g • x) (by rwa [mul_smul] at hx) (by rw [S.sumDef_142]; exact hq.le)) (norm_nonneg M)
  rw [← norm_mul, hM] at polynomial_rings_exists_lem_690
  have core_arithmetic_le_lem_4402 := mul_le_mul mvpoly_poly_eq_lem_1986 (polynomial_rings_eq_lem_4406.trans polynomial_rings_eq_lem_3516) (norm_nonneg _) (Real.exp_pos _).le
  rw [← norm_mul] at core_arithmetic_le_lem_4402
  refine le_trans (le_of_eq ?_) ((norm_add_le_of_le core_arithmetic_le_lem_4402 polynomial_rings_exists_lem_690).trans hε)
  have n1 := J.matrix_linear_ne_zero_of_matrix_lem_2 p (g • x)
  have polynomial_rings_not_lem_24 := J.matrix_linear_ne_zero_of_matrix_lem_2 g x
  rw [J.mul, mul_smul, mul_pow]
  congr 1
  field_simp
  ring
end PureShimuraBounds.MatrixLinearNs310
