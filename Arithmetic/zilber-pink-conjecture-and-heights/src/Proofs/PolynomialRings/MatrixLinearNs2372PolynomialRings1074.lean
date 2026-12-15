import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PolynomialRingsNs1926

theorem polynomial_rings_prop_lem_1074 {g : ℕ} {c c' : ℝ} {τ : ArtinGaloisNs1088 g} (h : CombinatoricsGraphNs10 c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    CombinatoricsGraphNs10 c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem abs_le_lem_1508 {g : ℕ} {c : ℝ} {τ : ArtinGaloisNs1088 g} (h : CombinatoricsGraphNs10 c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ sumDef_590 τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ sumDef_590 τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem core_arithmetic_eq_lem_6808 {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |witt_subspace_exists_lem_2 S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [witt_subspace_exists_lem_2, hB, h]

end PolynomialRingsNs1926

open PolynomialRingsNs1926 in
theorem polynomial_rings_eq_lem_4468 (h_step_hyp_36654 : ArtinGaloisNs94) (val_fld_1558 : PolynomialRingsNs136) (h_step_hyp_41988 : MatrixLinearNs2) : IsExpNormAbsExistsPred2 := by
  intro g M 𝒯 hlv
  obtain ⟨prop_fld_1538, -, c, c', η, h_poly_hyp_90, h_lt_hyp_1382, -, h_step_hyp_26672, -, hbase⟩ := hlv
  have hc0 : 0 < c := h_poly_hyp_90.trans_le h_lt_hyp_1382
  obtain ⟨C, δ, hδ, h_exists_hyp_268⟩ := hbase.decay
  obtain ⟨c'', h_step_hyp_56826, hS⟩ := val_fld_1558 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have h_lt_hyp_1914 : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hτ
  set σ := arithmeticAction γ.1 τ with hσ
  have hσ' : CombinatoricsGraphNs10 c' σ := polynomial_rings_prop_lem_1074 hγ h_lt_hyp_1382 h_poly_hyp_90.le
  obtain ⟨⟨i₀, hi₀⟩, h_step_hyp_9860, h_step_hyp_60940⟩ := h_exists_hyp_268 σ hσ'
  obtain ⟨π, ζ, hζ, h_step_hyp_41560, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, h_step_hyp_55310⟩ := hmono τ hτ
  have h_step_hyp_52534 : ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ (π i) = s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := h_step_hyp_55310
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ‖ ≤ ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ j = s * ζ (π.symm j) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π.symm j) := by
      rw [← h_step_hyp_55310, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) _) (norm_nonneg _)
  have h_norm_hyp_100 : ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ := by
    simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [h_step_hyp_52534, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := h_step_hyp_60940 _ (h_step_hyp_41560 T hT)
  have h_norm_le_hyp_6 : δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ‖ := hi₀.trans (norm_le_pi_norm (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (h_step_hyp_9860 i₀))
  set t := sumDef_590 σ with ht
  have primeSpectrumIdealPrimeDef : (∑ i, (σ i i).im) = t := rfl
  rw [primeSpectrumIdealPrimeDef] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have linear_recurrence_eq_lem_486 : δ ^ N ≤ (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖) ^ N := pow_le_pow_left₀ hδ.le (h_norm_le_hyp_6.trans hn) N
    have linear_recurrence_eq_lem_500 : Real.exp (-Y) * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖) ^ N ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M (T.map π.toEmbedding) σ‖ := by
      rw [h_norm_hyp_100]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (Real.exp_pos _).le
      _ ≤ _ := linear_recurrence_eq_lem_500
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have core_arithmetic_le_lem_5742 : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := core_arithmetic_le_lem_5742
  have matrix_linear_eq_lem_9940 : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have matrix_linear_eq_lem_662 : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_9940
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have linear_recurrence_eq_lem_486 : |(artinGaloisDef_132 σ + witt_subspace_exists_lem_2 (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ h_step_hyp_56826, mul_comm]
      exact hS2 i j
    have linear_recurrence_eq_lem_500 : |witt_subspace_exists_lem_2 (σ.map im) i j| ≤ t / c :=
      core_arithmetic_eq_lem_6808 _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact abs_le_lem_1508 hγ hc0 a b) i j
    have linear_recurrence_eq_lem_320 : |artinGaloisDef_132 σ i j| ≤ |(artinGaloisDef_132 σ + witt_subspace_exists_lem_2 (σ.map im)) i j| + |witt_subspace_exists_lem_2 (σ.map im) i j| := by
      have := abs_sub (artinGaloisDef_132 σ i j + witt_subspace_exists_lem_2 (σ.map im) i j) (witt_subspace_exists_lem_2 (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have linear_recurrence_eq_lem_844 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have linear_recurrence_eq_lem_372 : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end MatrixLinearNs2372
