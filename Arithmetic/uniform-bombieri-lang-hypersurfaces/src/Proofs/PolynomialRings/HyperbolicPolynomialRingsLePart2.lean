import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs878DiffDeriv
import Proofs.PolynomialRings.PolynomialRingsNs1278PolynomialRingsNs1056Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3574ConvexMeasureLe

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic
open PolynomialRingsNs1278

variable {n : ℕ}

private theorem polynomial_rings_le_lem_1180 (ξ : Space2 n) : 0 ≤ matrixNormSumDef ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_le_lem_494 (ξ : Space2 n) : 1 + ‖ξ‖ ≤ 2 + matrixNormSumDef ξ := by
  have h0 := polynomial_rings_le_lem_1180 ξ
  have h : ‖ξ‖ ≤ 1 + matrixNormSumDef ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem polynomial_rings_le_lem_570 (ξ : Space2 n) : 2 ≤ 2 + matrixNormSumDef ξ := by
  linarith [polynomial_rings_le_lem_1180 ξ]

private theorem polynomial_rings_le_lem_962 {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (h_step_hyp_31332 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul h_step_hyp_31332 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans h_step_hyp_31332)

private theorem poly_eq_of_mvpoly_lem_74 (c : MvPolynomial (Fin n) ℂ) (q : Space2 n × ℂ) :
    abelianHeightsDef_36 (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem mvpoly_poly_norm_exists_lem_2 (x y : Space2 n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem norm_exists_of_mvpoly_poly_lem_16 {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (CoreArithmeticNs782 : ℝ) (AbelianHeightsNs490 : ℕ), 1 ≤ CoreArithmeticNs782 ∧ ∀ i (p₀ q q' : Space2 n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖abelianHeightsDef_36 (Q i) p₀‖ ≤ CoreArithmeticNs782 * (1 + ‖p₀‖) ^ AbelianHeightsNs490 ∧
      ‖abelianHeightsDef_36 (Q i) q - abelianHeightsDef_36 (Q i) q'‖ ≤ CoreArithmeticNs782 * (1 + ‖p₀‖) ^ AbelianHeightsNs490 * ‖q - q'‖ := by
  choose C D hC supp_coeff_le_of_mvpoly_poly_lem_80 using fun i => mvpoly_poly_eq_lem_2246 (Q i)
  choose C' D' hC' hloc using fun i => (mvpoly_poly_eq_lem_2246 (Q i)).mvpoly_poly_exists_of_ideal_prime_lem_4
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have h_step_hyp_44032 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have h_le_hyp_12454 : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((supp_coeff_le_of_mvpoly_poly_lem_80 i p₀ p₀).1).trans
      (polynomial_rings_le_lem_962 (hC i) h_step_hyp_44032 (by linarith [norm_nonneg p₀]) le_rfl h_le_hyp_12454)
  · have h_step_hyp_44032 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have h_le_hyp_12454 : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (polynomial_rings_le_lem_962 (hC' i) h_step_hyp_44032 (by linarith [norm_nonneg p₀]) le_rfl h_le_hyp_12454) (norm_nonneg _))

private theorem mvpoly_poly_norm_exists_lem_4 (Z : CombinatoricsGraphNs30 n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
    ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ≤ C * (2 + matrixNormSumDef p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + matrixNormSumDef p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := mvpoly_poly_eq_lem_1640 Z.matrix_linear_eq_lem_10600
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := mvpoly_poly_norm_eq_zero_lem_2 Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (polynomial_rings_le_lem_962 hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_lem_494 p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (polynomial_rings_le_lem_962 hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_lem_494 p.1) (by omega))

private theorem norm_le_lem_572 (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem polynomial_rings_le_lem_1182 {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (prop_fld_734 : ε ≤ 1) (hδ : δ = ε * M) (prop_fld_1140 : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (h_eq_hyp_322 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have h_step_hyp_17680 : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have h_le_hyp_3812 : ε ≤ ε * M := by nlinarith
  have h_le_hyp_3650 : ε / 2 ≤ δ' := by rw [hδ] at prop_fld_1140; linarith
  have h_le_hyp_8056 : ε ≤ δ := by rw [hδ]; exact h_le_hyp_3812
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have h_le_hyp_2962 : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le prop_fld_734 (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le prop_fld_734 (by omega)
  have h_le_hyp_11032 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) prop_fld_734
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le h_le_hyp_3650 e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right h_le_hyp_11032 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this h_le_hyp_2962 hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le h_le_hyp_8056 e) (pow_le_pow_left₀ hq.le h_le_hyp_3650 e) (by positivity)
        (pow_nonneg (hε.le.trans h_le_hyp_8056) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem mvpoly_poly_exists_lem_302 (Z : CombinatoricsGraphNs30 n) : Z.matrix_linear_nonempty_lem_12.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space2 n, MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.matrix_linear_ne_zero_lem_192 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have IsPolyCoeffNatDegLePred6 : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ IsPolyCoeffNatDegLePred6
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [abelianHeightsDef_36, Polynomial.eval_map] using hs


private theorem polynomial_rings_prop_of_mvpoly_poly_lem_50 (Z : CombinatoricsGraphNs30 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {h_poly_hyp_58 : Space2 n} {s₀ : ℂ} (hp : (h_poly_hyp_58, s₀) ∈ Z.matrix_linear_nonempty_lem_12) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (prop_fld_734 : ε ≤ 1) (h_le_hyp_7184 : ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ = ε * M)
    (h_deriv_norm_le_hyp_8 : ε ≤ ‖abelianHeightsDef_36 Z.eqn.derivative (h_poly_hyp_58, s₀)‖)
    (h_eq_hyp_322 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (polynomial_rings_eq_lem_4016 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 Z.eqn q - abelianHeightsDef_36 Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (h_step_hyp_12028 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 Z.eqn.derivative q - abelianHeightsDef_36 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (h_step_hyp_38536 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 - MvPolynomial.eval q'.1 Z.matrix_linear_eq_lem_10600‖ ≤ M * ‖q - q'‖)
    (h_step_hyp_14720 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 ^ e - MvPolynomial.eval q'.1 Z.matrix_linear_eq_lem_10600 ^ e‖ ≤ M * ‖q - q'‖)
    (artinGaloisDef_1354 : ∀ i, ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 (S i) q - abelianHeightsDef_36 (S i) q'‖ ≤ M * ‖q - q'‖)
    (matrix_linear_mem_lem_962 : ∀ i, ‖abelianHeightsDef_36 (S i) (h_poly_hyp_58, s₀)‖ ≤ M) :
    ∃ t : Space2 n → ℂ, ∃ ρ > 0, (Z.IsDiffOnDiffMemPred (ball h_poly_hyp_58 r) t ∧ t h_poly_hyp_58 = s₀ ∧
        ∀ ξ ∈ ball h_poly_hyp_58 r, ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ∧
          ‖Z.artin_galois_eq_lem_56 S e (ξ, t ξ) - Z.artin_galois_eq_lem_56 S e (h_poly_hyp_58, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball h_poly_hyp_58 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → abelianHeightsDef_36 Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : abelianHeightsDef_36 Z.eqn (h_poly_hyp_58, s₀) = 0 := hp.1
  have prop_fld_1538 : 0 < M := by linarith
  have ideal_mem_lem_130 : ‖(h_poly_hyp_58, s₀) - (h_poly_hyp_58, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ with h_step_hyp_17576
  have prop_fld_1244 : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := abelianHeightsDef_36 Z.eqn.derivative (h_poly_hyp_58, s₀) with h_step_hyp_62112
  have h_le_hyp_11608 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at h_deriv_norm_le_hyp_8; linarith
  have h_norm_lt_hyp_22 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have h_step_hyp_2120 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le prop_fld_734 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_2120 (mul_pos (pow_pos prop_fld_1538 2) hr).le]
  have h_step_hyp_15482 : ε ^ 2 ≤ ε := by nlinarith
  have h_step_hyp_6688 : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos prop_fld_1538 hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos prop_fld_1538 2) hr).le
    nlinarith
  have h_le_hyp_15422 : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with h_step_hyp_18288
  have h_lt_hyp_894 : 0 < ρ := div_pos hε0 (by linarith)
  have h_exp_norm_lt_hyp : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_le_hyp_10326 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_norm_le_hyp_96 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [h_step_hyp_18288]; field_simp
    linarith
  have diff_deriv_eq_lem_12 : ∀ x ∈ ball h_poly_hyp_58 r, ∀ s ∈ closedBall s₀ ρ,
      ‖abelianHeightsDef_36 Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (h_poly_hyp_58, s₀)‖ ≤ ρ := by rw [mvpoly_poly_norm_exists_lem_2]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (h_poly_hyp_58, s₀)‖ := h_step_hyp_12028 _ _ (hd.trans h_le_hyp_10326) ideal_mem_lem_130
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd prop_fld_1538.le
      _ ≤ _ := h_norm_le_hyp_96
  have h_step_hyp_18170 : ∀ x y : Space2 n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [mvpoly_poly_norm_exists_lem_2, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have h_ne_zero_hyp_1302 : ∀ x ∈ ball h_poly_hyp_58 r, ‖abelianHeightsDef_36 Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := polynomial_rings_eq_lem_4016 (x, s₀) (h_poly_hyp_58, s₀) (by rw [h_step_hyp_18170]; linarith) ideal_mem_lem_130
    rw [hp1, sub_zero, h_step_hyp_18170] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le prop_fld_1538.le)
  have hstart : ∀ x ∈ ball h_poly_hyp_58 r, 2 * ‖abelianHeightsDef_36 Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (h_ne_zero_hyp_1302 x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [h_step_hyp_18288, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right h_deriv_norm_le_hyp_8 hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have core_arithmetic_eq_lem_23628 : 2 * ‖abelianHeightsDef_36 Z.eqn (x, s₀)‖ * (4 * M) = ‖abelianHeightsDef_36 Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball h_poly_hyp_58 r, ∀ y ∈ ball h_poly_hyp_58 r, ∀ s ∈ closedBall s₀ ρ,
      ‖abelianHeightsDef_36 Z.eqn (x, s) - abelianHeightsDef_36 Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (h_poly_hyp_58, s₀)‖ ≤ 1 := by rw [mvpoly_poly_norm_exists_lem_2]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (h_poly_hyp_58, s₀)‖ ≤ 1 := by rw [mvpoly_poly_norm_exists_lem_2]; exact max_le (by linarith) (by linarith)
    have := polynomial_rings_eq_lem_4016 _ _ h1 h2
    rwa [h_step_hyp_18170] at this
  obtain ⟨t, htd, ht⟩ := CoreArithmeticNs878.polynomial_rings_ne_zero_lem_2 (F := fun q : Space2 n × ℂ => abelianHeightsDef_36 Z.eqn q)
    (F' := fun q => abelianHeightsDef_36 Z.eqn.derivative q) (diff_eq_of_mvpoly_poly_lem_2 Z.eqn)
    (fun x s => has_deriv_deriv_eq_of_mvpoly_poly_lem Z.eqn x s) h_le_hyp_11608 diff_deriv_eq_lem_12 hstart hlip
  have matrix_linear_exists_lem_1318 : t h_poly_hyp_58 = s₀ := ((ht h_poly_hyp_58 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self h_lt_hyp_894.le) hp1).symm
  have h_step_hyp_15696 : ∀ ξ ∈ ball h_poly_hyp_58 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 - MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ ≤ M * ‖(ξ, s₀) - (h_poly_hyp_58, s₀)‖ :=
      h_step_hyp_38536 (ξ, s₀) (h_poly_hyp_58, s₀) (by rw [h_step_hyp_18170]; linarith) ideal_mem_lem_130
    rw [h_step_hyp_18170] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600) (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - h_poly_hyp_58‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le prop_fld_1538.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [h_le_hyp_7184]; linarith
    linarith
  have h_exists_hyp_148 : Z.IsDiffOnDiffMemPred (ball h_poly_hyp_58 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := h_step_hyp_15696 ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, h_lt_hyp_894, ⟨h_exists_hyp_148, matrix_linear_exists_lem_1318, fun ξ hξ => ⟨h_step_hyp_15696 ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have h_step_hyp_30254 := mem_ball_iff_norm.1 hξ
  have val_prod_le_lem_4 := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := h_ne_zero_hyp_1302 ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left h_deriv_norm_le_hyp_8 (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, CombinatoricsGraphNs30.artin_galois_eq_lem_56]
  have h_eq_hyp_3386 : MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600 ^ e ≠ 0 := pow_ne_zero _ hp.2
  have h_le_hyp_11480 : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ^ e ≠ 0 := pow_ne_zero _ (h_exists_hyp_148.2.2 ξ hξ).2
  refine (norm_le_lem_572 _ _ _ _ h_eq_hyp_3386 h_le_hyp_11480).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (h_poly_hyp_58, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [mvpoly_poly_norm_exists_lem_2]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have h_step_hyp_47996 : ‖(ξ, t ξ) - (h_poly_hyp_58, s₀)‖ ≤ 1 := by
    rw [mvpoly_poly_norm_exists_lem_2]; exact max_le (by linarith) hτ1
  have ha := (artinGaloisDef_1354 i (ξ, t ξ) (h_poly_hyp_58, s₀) h_step_hyp_47996 ideal_mem_lem_130).trans (mul_le_mul_of_nonneg_left hd prop_fld_1538.le)
  have hc : ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600 ^ e - MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600 ^ e - MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ^ e‖ ≤
        M * ‖(h_poly_hyp_58, s₀) - (ξ, s₀)‖ := h_step_hyp_14720 (h_poly_hyp_58, s₀) (ξ, s₀) ideal_mem_lem_130 (by rw [h_step_hyp_18170]; linarith)
    rw [h_step_hyp_18170, norm_sub_rev h_poly_hyp_58 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left h_step_hyp_30254.le prop_fld_1538.le)
  exact polynomial_rings_le_lem_1182 e hM1 hr.le hε0 prop_fld_734 h_le_hyp_7184 (by linarith [h_step_hyp_15696 ξ hξ]) hτ h_eq_hyp_322 (norm_nonneg _) ha (matrix_linear_mem_lem_962 i)
    (norm_nonneg _) hc


private theorem polynomial_rings_eventually_of_diff_on_diff_lem_2 (Z : CombinatoricsGraphNs30 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ K / (C * (2 + matrixNormSumDef p.1) ^ D) →
      ∃ t : Space2 n → ℂ, ∃ ρ > 0, (Z.IsDiffOnDiffMemPred (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600‖ ∧
          ‖Z.artin_galois_eq_lem_56 S e (ξ, t ξ) - Z.artin_galois_eq_lem_56 S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → abelianHeightsDef_36 Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.artin_galois_eq_lem_1140
  obtain ⟨CoreArithmeticNs782, AbelianHeightsNs490, prop_fld_2190, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := norm_exists_of_mvpoly_poly_lem_16
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.matrix_linear_eq_lem_10600, Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e), B])
  obtain ⟨ArtinGaloisNs842, MatrixLinearRingNs4, h_mem_hyp_258, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := mvpoly_poly_norm_eq_zero_lem_2 Z.eqn Z.monic
  have h_le_hyp_8794 : 0 < CoreArithmeticNs782 := by linarith
  refine ⟨2 ^ (e + 4) * (CoreArithmeticNs782 * (2 + ArtinGaloisNs842) ^ AbelianHeightsNs490) ^ (2 * e + 4), (MatrixLinearRingNs4 + 1) * AbelianHeightsNs490 * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos h_le_hyp_8794 (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨h_poly_hyp_58, s₀⟩ hp r hr h_card_le_hyp_374
  dsimp only at h_card_le_hyp_374 ⊢
  have hp1 : abelianHeightsDef_36 Z.eqn (h_poly_hyp_58, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + matrixNormSumDef h_poly_hyp_58 := polynomial_rings_le_lem_570 h_poly_hyp_58
  set u := 2 + matrixNormSumDef h_poly_hyp_58 with h_step_hyp_27284
  set W := 1 + ‖(h_poly_hyp_58, s₀)‖ with h_step_hyp_22118
  have val_fld_3716 : 1 ≤ W := by linarith [norm_nonneg (h_poly_hyp_58, s₀)]
  have h_le_hyp_8298 : W ≤ (2 + ArtinGaloisNs842) * u ^ (MatrixLinearRingNs4 + 1) := by
    have h1 : ‖(h_poly_hyp_58, s₀)‖ ≤ ‖h_poly_hyp_58‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg h_poly_hyp_58])
    have h2 : 1 + ‖h_poly_hyp_58‖ ≤ u := norm_le_lem_494 h_poly_hyp_58
    have h3 : ‖s₀‖ ≤ ArtinGaloisNs842 * u ^ MatrixLinearRingNs4 :=
      (witt_subspace_prop_of_mvpoly_poly_lem_138 h_poly_hyp_58 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 MatrixLinearRingNs4) h_mem_hyp_258)
    have h4 : u ≤ u ^ (MatrixLinearRingNs4 + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (MatrixLinearRingNs4 + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : ArtinGaloisNs842 * u ^ MatrixLinearRingNs4 ≤ ArtinGaloisNs842 * u ^ (MatrixLinearRingNs4 + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) h_mem_hyp_258
    have core_arithmetic_eq_lem_23628 : 0 ≤ u ^ (MatrixLinearRingNs4 + 1) := by positivity
    nlinarith
  set M := CoreArithmeticNs782 * W ^ AbelianHeightsNs490 with h_step_hyp_46418
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le prop_fld_2190 (one_le_pow₀ val_fld_3716)
  have prop_fld_1538 : 0 < M := by linarith
  have h_det_hyp_42 : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (CoreArithmeticNs782 * (2 + ArtinGaloisNs842) ^ AbelianHeightsNs490) ^ (2 * e + 4) * u ^ ((MatrixLinearRingNs4 + 1) * AbelianHeightsNs490 * (2 * e + 4)) := by
    have : M ≤ CoreArithmeticNs782 * (2 + ArtinGaloisNs842) ^ AbelianHeightsNs490 * u ^ ((MatrixLinearRingNs4 + 1) * AbelianHeightsNs490) := by
      rw [h_step_hyp_46418, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_le_hyp_8298 AbelianHeightsNs490) h_le_hyp_8794.le
    rw [mul_assoc, pow_mul _ ((MatrixLinearRingNs4 + 1) * AbelianHeightsNs490), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ prop_fld_1538.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ with h_step_hyp_17576
  have prop_fld_1244 : 0 < δ := norm_pos_iff.mpr hp.2
  have ideal_mem_lem_130 : ‖(h_poly_hyp_58, s₀) - (h_poly_hyp_58, s₀)‖ ≤ 1 := by simp
  have polynomial_rings_eq_lem_4016 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 Z.eqn q - abelianHeightsDef_36 Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 0) (h_poly_hyp_58, s₀) q q' hq hq').2
  have h_step_hyp_12028 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 Z.eqn.derivative q - abelianHeightsDef_36 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 1) (h_poly_hyp_58, s₀) q q' hq hq').2
  have h_step_hyp_38536 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 - MvPolynomial.eval q'.1 Z.matrix_linear_eq_lem_10600‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖abelianHeightsDef_36 (Polynomial.C Z.matrix_linear_eq_lem_10600) q - abelianHeightsDef_36 (Polynomial.C Z.matrix_linear_eq_lem_10600) q'‖ ≤ M * ‖q - q'‖ :=
      (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 2) (h_poly_hyp_58, s₀) q q' hq hq').2
    rwa [poly_eq_of_mvpoly_lem_74, poly_eq_of_mvpoly_lem_74] at h
  have h_step_hyp_14720 : ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 ^ e - MvPolynomial.eval q'.1 Z.matrix_linear_eq_lem_10600 ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖abelianHeightsDef_36 (Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e)) q - abelianHeightsDef_36 (Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 3) (h_poly_hyp_58, s₀) q q' hq hq').2
    rwa [poly_eq_of_mvpoly_lem_74, poly_eq_of_mvpoly_lem_74, map_pow, map_pow] at h
  have artinGaloisDef_1354 : ∀ i, ∀ q q' : Space2 n × ℂ, ‖q - (h_poly_hyp_58, s₀)‖ ≤ 1 → ‖q' - (h_poly_hyp_58, s₀)‖ ≤ 1 →
      ‖abelianHeightsDef_36 (S i) q - abelianHeightsDef_36 (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inl i) (h_poly_hyp_58, s₀) q q' hq hq').2
  have matrix_linear_eq_of_cont_lem_18 : ‖abelianHeightsDef_36 B (h_poly_hyp_58, s₀)‖ ≤ M := (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 4) (h_poly_hyp_58, s₀) _ _ ideal_mem_lem_130 ideal_mem_lem_130).1
  have matrix_linear_mem_lem_962 : ∀ i, ‖abelianHeightsDef_36 (S i) (h_poly_hyp_58, s₀)‖ ≤ M := fun i => (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inl i) (h_poly_hyp_58, s₀) _ _ ideal_mem_lem_130 ideal_mem_lem_130).1
  have h_le_hyp_4696 : δ ≤ M := by
    have h : ‖abelianHeightsDef_36 (Polynomial.C Z.matrix_linear_eq_lem_10600) (h_poly_hyp_58, s₀)‖ ≤ M := (supp_coeff_le_of_mvpoly_poly_lem_80 (Sum.inr 2) (h_poly_hyp_58, s₀) _ _ ideal_mem_lem_130 ideal_mem_lem_130).1
    rwa [poly_eq_of_mvpoly_lem_74] at h
  set lam := abelianHeightsDef_36 Z.eqn.derivative (h_poly_hyp_58, s₀) with h_step_hyp_62112
  have h_step_hyp_22856 : MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600 = abelianHeightsDef_36 B (h_poly_hyp_58, s₀) * lam := by
    have h := congrArg (fun Q => abelianHeightsDef_36 Q (h_poly_hyp_58, s₀)) hAB
    simp only [abelianHeightsDef_36, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have val_fld_4140 : δ ≤ M * ‖lam‖ := by
    rw [h_step_hyp_17576, h_step_hyp_22856, norm_mul]; exact mul_le_mul_of_nonneg_right matrix_linear_eq_of_cont_lem_18 (norm_nonneg _)
  have h_le_hyp_11608 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at val_fld_4140; linarith
  set ε := δ / M with h_step_hyp_42006
  have hε0 : 0 < ε := div_pos prop_fld_1244 prop_fld_1538
  have prop_fld_734 : ε ≤ 1 := (div_le_one prop_fld_1538).2 h_le_hyp_4696
  have h_deriv_norm_le_hyp_8 : ε ≤ ‖lam‖ := (div_le_iff₀ prop_fld_1538).2 (by linarith [val_fld_4140])
  have h_le_hyp_7184 : δ = ε * M := by rw [h_step_hyp_42006]; field_simp
  have h_eq_hyp_322 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have h_eq_hyp_7768 : 0 < 2 ^ (e + 4) * (CoreArithmeticNs782 * (2 + ArtinGaloisNs842) ^ AbelianHeightsNs490) ^ (2 * e + 4) * u ^ ((MatrixLinearRingNs4 + 1) * AbelianHeightsNs490 * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos h_le_hyp_8794 (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left h_det_hyp_42 hr.le).trans ((le_div_iff₀ h_eq_hyp_7768).1 h_card_le_hyp_374)
    rw [h_le_hyp_7184, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos prop_fld_1538 _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact polynomial_rings_prop_of_mvpoly_poly_lem_50 Z N e S hp hr hM1 hε0 prop_fld_734 h_le_hyp_7184 h_deriv_norm_le_hyp_8 h_eq_hyp_322 polynomial_rings_eq_lem_4016 h_step_hyp_12028 h_step_hyp_38536 h_step_hyp_14720 artinGaloisDef_1354 matrix_linear_mem_lem_962

theorem ArtinGaloisNs1302 : LinearRecurrenceNs140 := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := polynomial_rings_eventually_of_diff_on_diff_lem_2 Z N e S
  obtain ⟨C₀, D₀, h_finrank_le_hyp_142⟩ := mvpoly_poly_norm_exists_lem_4 Z
  refine ⟨mvpoly_poly_exists_lem_302 Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ := norm_pos_iff.mpr hp.2
    have hu := polynomial_rings_le_lem_570 p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ K / (C * (2 + matrixNormSumDef p.1) ^ D) := by
      have : 0 < 2 + matrixNormSumDef p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : Space2 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ K /
          (C * (2 + matrixNormSumDef p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : Space2 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ K /
          (C * (2 + matrixNormSumDef p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : Space2 n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : Space2 n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : Space2 n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : Space2 n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3, hq4⟩ hq
    rw [huniq q.1 polynomial_rings_eq_lem_774 q.2 norm_le_lem_540 hq.1, huniq q.1 polynomial_rings_eq_lem_774 (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [CoreArithmeticNs3574.core_arithmetic_le_lem_2052 C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ := norm_pos_iff.mpr hp.2
    have hu := polynomial_rings_le_lem_570 p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (h_finrank_le_hyp_142 p hp).1
    refine ⟨h2, (h_finrank_le_hyp_142 p hp).2.trans h1, ?_⟩
    have val_fld_2332 : 0 < Z.abelian_heights_eq_lem_3072 a p.1 := by
      have : 0 < 2 + matrixNormSumDef p.1 := by linarith
      unfold CombinatoricsGraphNs30.abelian_heights_eq_lem_3072; positivity
    obtain ⟨t, ρ, hρ, h_step_hyp_2004, -⟩ := hloc p hp (Z.abelian_heights_eq_lem_3072 a p.1) val_fld_2332 h3
    exact ⟨t, h_step_hyp_2004⟩

end Arithmetic2.Hyperbolic
