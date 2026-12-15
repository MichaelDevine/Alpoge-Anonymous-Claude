import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1024PolyNatDeg
import Proofs.PolynomialRings.PolynomialRingsNs2028MvpolyPolyNorm
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs202PolyCoeffSum

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs1024 ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028
  ConvexMeasureNs1032.PolynomialRingsNs1950.CombinatoricsGraphNs202

variable {n : ℕ}

private def IsMvpolyPolyCoeffLtPred8 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    if j < k then Polynomial.C (P.coeff k) * Polynomial.X ^ (k - 1 - j) else 0

private def mvpolyPolyMvpolyDef_352 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (ξ : Space2 n) : Polynomial ℂ :=
  P.map (MvPolynomial.eval ξ)

private def mvpolyPolyDef_1404 (Z : CombinatoricsGraphNs30 n) (b : Polynomial (MvPolynomial (Fin n) ℂ)) (h : Space2 n × ℂ → ℂ) (j : ℕ)
    (ξ : Space2 n) : ℂ :=
  ∑ r ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset, h (ξ, r) * abelianHeightsDef_36 b (ξ, r) * abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) (ξ, r)

private theorem nat_deg_eq_of_mvpoly_poly_lem_8 (P : Polynomial (MvPolynomial (Fin n) ℂ)) (j : ℕ) (ξ : Space2 n) (r : ℂ) :
    abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 P j) (ξ, r) = IsPolyCoeffSumLtPred2 (mvpolyPolyMvpolyDef_352 P ξ) P.natDegree j r := by
  simp only [abelianHeightsDef_36, IsMvpolyPolyCoeffLtPred8, IsPolyCoeffSumLtPred2, mvpolyPolyMvpolyDef_352, Polynomial.eval₂_finsetSum, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

private theorem nat_deg_eq_lem_64 (Z : CombinatoricsGraphNs30 n) (ξ : Space2 n) :
    (mvpolyPolyMvpolyDef_352 Z.eqn ξ).natDegree = Z.eqn.natDegree :=
  Z.monic.natDegree_map _

private theorem mvpoly_poly_ne_zero_lem_34 (Z : CombinatoricsGraphNs30 n) (ξ : Space2 n) : mvpolyPolyMvpolyDef_352 Z.eqn ξ ≠ 0 :=
  (Z.monic.map _).ne_zero

private theorem combinatorics_graph_mem_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) {ξ : Space2 n} {r : ℂ} (hξ : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0)
    (hr : r ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset) : (ξ, r) ∈ Z.matrix_linear_nonempty_lem_12 := by
  refine ⟨?_, hξ⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (mvpoly_poly_ne_zero_lem_34 Z ξ), Polynomial.IsRoot.def] at hr
  simpa [abelianHeightsDef_36, mvpolyPolyMvpolyDef_352, Polynomial.eval_map] using hr

private theorem combinatorics_graph_mem_lem_388 (Z : CombinatoricsGraphNs30 n) {p : Space2 n × ℂ} (hp : p ∈ Z.matrix_linear_nonempty_lem_12) :
    p.2 ∈ (mvpolyPolyMvpolyDef_352 Z.eqn p.1).roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (mvpoly_poly_ne_zero_lem_34 Z p.1), Polynomial.IsRoot.def]
  simpa [abelianHeightsDef_36, mvpolyPolyMvpolyDef_352, Polynomial.eval_map] using hp.1

private theorem mvpoly_poly_nat_deg_mem_lem (Z : CombinatoricsGraphNs30 n) (a b : Polynomial (MvPolynomial (Fin n) ℂ))
    (hab : a * Z.eqn + b * Z.eqn.derivative = Polynomial.C Z.matrix_linear_eq_lem_10600) (h : Space2 n × ℂ → ℂ) (p : Space2 n × ℂ)
    (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : ∑ j ∈ Finset.range Z.eqn.natDegree, mvpolyPolyDef_1404 Z b h j p.1 * p.2 ^ j =
      MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 * h p := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (mvpolyPolyMvpolyDef_352 Z.eqn p.1).IsRoot p.2 := by
    have := combinatorics_graph_mem_lem_388 Z hp
    rwa [Multiset.mem_toFinset, Polynomial.mem_roots (mvpoly_poly_ne_zero_lem_34 Z p.1)] at this
  have hb : abelianHeightsDef_36 b p * (mvpolyPolyMvpolyDef_352 Z.eqn p.1).derivative.eval p.2 = MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 := by
    have := congrArg (fun q => (q.map (MvPolynomial.eval p.1)).eval p.2) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at this
    have h0 : (Z.eqn.map (MvPolynomial.eval p.1)).eval p.2 = 0 := witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [h0, mul_zero, zero_add] at this
    simpa [abelianHeightsDef_36, mvpolyPolyMvpolyDef_352, Polynomial.eval_map] using this
  have key := deriv_sum_mem_of_poly_nat_deg_lem_2 (nat_deg_eq_lem_64 Z p.1).le (mvpoly_poly_ne_zero_lem_34 Z p.1)
    (fun r => h (p.1, r) * abelianHeightsDef_36 b (p.1, r)) witt_subspace_prop_of_mvpoly_poly_lem_138
  simp only [mvpolyPolyDef_1404, nat_deg_eq_of_mvpoly_poly_lem_8]
  rw [key, mul_assoc, Prod.mk.eta, hb, mul_comm]


private theorem polynomial_rings_le_lem_1180 (ξ : Space2 n) : 0 ≤ matrixNormSumDef ξ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_sum_le_lem_18 (ξ : Space2 n) : matrixNormSumDef ξ ≤ n * (1 + ‖ξ‖) ^ 2 := by
  have h1 : matrixNormSumDef ξ ≤ n * ‖ξ‖ ^ 2 := by
    unfold matrixNormSumDef
    calc ∑ i, ‖ξ i‖ ^ 2 ≤ ∑ _i : Fin n, ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
      _ = n * ‖ξ‖ ^ 2 := by simp
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  calc matrixNormSumDef ξ ≤ n * ‖ξ‖ ^ 2 := h1
    _ ≤ n * (1 + ‖ξ‖) ^ 2 := by gcongr

private theorem norm_exists_lem_58 (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) : ∃ a₀ : ℕ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
    ‖p.2‖ ≤ (2 + matrixNormSumDef p.1) ^ a₀ ∧ ∃ t, Z.IsDiffOnDiffMemPred (ball p.1 (Z.abelian_heights_eq_lem_3072 a₀ p.1)) t ∧ t p.1 = p.2 := by
  obtain ⟨-, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a₀, ha₀⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  refine ⟨a₀, fun p hp => ⟨(ha₀ p hp).2.1, ?_⟩⟩
  obtain ⟨t, ht, ht₀, -⟩ := (ha₀ p hp).2.2
  exact ⟨t, ht, ht₀⟩

private theorem norm_exists_of_mvpoly_poly_lem_10 (M : Polynomial (MvPolynomial (Fin n) ℂ)) (a₀ : ℕ) : ∃ (K : ℝ) (k : ℕ), 0 ≤ K ∧
    ∀ (ξ : Space2 n) (r : ℂ), ‖r‖ ≤ (2 + matrixNormSumDef ξ) ^ a₀ → ‖abelianHeightsDef_36 M (ξ, r)‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, hC⟩ := mvpoly_poly_norm_exists_lem_10 M
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0 0)
  refine ⟨C * (2 * (n + 2) ^ a₀) ^ k, k + 2 * a₀ * k, by positivity, fun ξ r hr => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h2 : 2 + matrixNormSumDef ξ ≤ (n + 2) * (1 + ‖ξ‖) ^ 2 := by
    have := norm_sum_le_lem_18 ξ
    nlinarith [one_le_pow₀ (n := 2) hu]
  have h3 : (2 + matrixNormSumDef ξ) ^ a₀ ≤ ((n + 2) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    pow_le_pow_left₀ (by linarith [polynomial_rings_le_lem_1180 ξ]) h2 a₀
  have h4 : 1 ≤ ((n + 2 : ℝ) * (1 + ‖ξ‖) ^ 2) ^ a₀ :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 2) hu])
  have h5 : 1 + ‖r‖ ≤ 2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀) := by
    rw [mul_pow, ← pow_mul] at h3 h4
    linarith
  calc ‖abelianHeightsDef_36 M (ξ, r)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖r‖) ^ k := hC ξ r
    _ ≤ C * (1 + ‖ξ‖) ^ k * (2 * (n + 2) ^ a₀ * (1 + ‖ξ‖) ^ (2 * a₀)) ^ k := by gcongr
    _ = C * (2 * (n + 2) ^ a₀) ^ k * (1 + ‖ξ‖) ^ (k + 2 * a₀ * k) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring

private theorem mvpoly_poly_norm_exists_lem_24 (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space2 n × ℂ → ℂ) (hg : ∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖h p‖ ≤ B * (1 + matrixNormSumDef p.1) ^ a) (j : ℕ) :
    ∃ (K : ℝ) (k : ℕ), ∀ ξ, MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0 → ‖mvpolyPolyDef_1404 Z b h j ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := by
  obtain ⟨B, a, hB⟩ := hg
  obtain ⟨a₀, ha₀⟩ := norm_exists_lem_58 hS Z
  obtain ⟨AlgClosureLoc6, coreArithmeticDef_352, h_step_hyp_28306, h_le_hyp_9416⟩ := norm_exists_of_mvpoly_poly_lem_10 b a₀
  obtain ⟨matrixLinearDef_710, matrix_linear_eq_lem_6312, h_step_hyp_13072, h_ideal_prime_le_hyp_2⟩ := norm_exists_of_mvpoly_poly_lem_10 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) a₀
  set L : ℝ := |B| * (n + 1) ^ a * AlgClosureLoc6 * matrixLinearDef_710
  refine ⟨Z.eqn.natDegree * L, 2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312, fun ξ hξ => ?_⟩
  have hu : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have h_abs_hyp_36 : ∀ r ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset,
      ‖h (ξ, r) * abelianHeightsDef_36 b (ξ, r) * abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) (ξ, r)‖ ≤ L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312) := by
    intro r hr
    have hp := combinatorics_graph_mem_of_mvpoly_poly_lem Z hξ hr
    have hr₀ : ‖r‖ ≤ (2 + matrixNormSumDef ξ) ^ a₀ := (ha₀ _ hp).1
    have hh : ‖h (ξ, r)‖ ≤ |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by
      have h1 : 1 + matrixNormSumDef ξ ≤ (n + 1) * (1 + ‖ξ‖) ^ 2 := by
        have := norm_sum_le_lem_18 ξ
        nlinarith [one_le_pow₀ (n := 2) hu]
      calc ‖h (ξ, r)‖ ≤ B * (1 + matrixNormSumDef ξ) ^ a := hB _ hp
        _ ≤ |B| * (1 + matrixNormSumDef ξ) ^ a := by
          gcongr
          · exact pow_nonneg (by linarith [polynomial_rings_le_lem_1180 ξ]) a
          · exact le_abs_self B
        _ ≤ |B| * ((n + 1) * (1 + ‖ξ‖) ^ 2) ^ a := by
          gcongr
          linarith [polynomial_rings_le_lem_1180 ξ]
        _ = |B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a) := by rw [mul_pow, ← pow_mul]; ring
    rw [norm_mul, norm_mul]
    calc ‖h (ξ, r)‖ * ‖abelianHeightsDef_36 b (ξ, r)‖ * ‖abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) (ξ, r)‖
        ≤ (|B| * (n + 1) ^ a * (1 + ‖ξ‖) ^ (2 * a)) * (AlgClosureLoc6 * (1 + ‖ξ‖) ^ coreArithmeticDef_352) * (matrixLinearDef_710 * (1 + ‖ξ‖) ^ matrix_linear_eq_lem_6312) := by
          gcongr
          · exact h_le_hyp_9416 ξ r hr₀
          · exact h_ideal_prime_le_hyp_2 ξ r hr₀
      _ = L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312) := by simp only [L, pow_add]; ring
  have hcard : ((mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset.card : ℝ) ≤ Z.eqn.natDegree := by
    have := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (mvpolyPolyMvpolyDef_352 Z.eqn ξ))
    rw [nat_deg_eq_lem_64] at this
    exact_mod_cast this
  have hL : 0 ≤ L := by positivity
  calc ‖mvpolyPolyDef_1404 Z b h j ξ‖ ≤ ∑ r ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset,
        ‖h (ξ, r) * abelianHeightsDef_36 b (ξ, r) * abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) (ξ, r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset, L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312) := Finset.sum_le_sum h_abs_hyp_36
    _ = (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset.card * (L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Z.eqn.natDegree * (L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312)) := by gcongr
    _ = Z.eqn.natDegree * L * (1 + ‖ξ‖) ^ (2 * a + coreArithmeticDef_352 + matrix_linear_eq_lem_6312) := by ring

private theorem separable_prop_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) {ξ : Space2 n} (hξ : MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0) :
    (mvpolyPolyMvpolyDef_352 Z.eqn ξ).Separable := by
  obtain ⟨a, b, hab⟩ := Z.artin_galois_eq_lem_1140
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (Polynomial.map (MvPolynomial.eval ξ)) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map] at mvpoly_poly_coeff_eq_lem_106
  unfold Polynomial.Separable IsCoprime
  refine ⟨Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * a.map (MvPolynomial.eval ξ),
    Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * b.map (MvPolynomial.eval ξ), ?_⟩
  calc Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * a.map (MvPolynomial.eval ξ) * mvpolyPolyMvpolyDef_352 Z.eqn ξ +
        Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * b.map (MvPolynomial.eval ξ) *
          Polynomial.derivative (mvpolyPolyMvpolyDef_352 Z.eqn ξ)
      = Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * (a.map (MvPolynomial.eval ξ) * mvpolyPolyMvpolyDef_352 Z.eqn ξ +
          b.map (MvPolynomial.eval ξ) * Polynomial.derivative (mvpolyPolyMvpolyDef_352 Z.eqn ξ)) := by ring
    _ = Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600)⁻¹ * Polynomial.C (MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600) := by
      rw [mvpolyPolyMvpolyDef_352, mvpoly_poly_coeff_eq_lem_106]
    _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hξ, Polynomial.C_1]

private theorem diff_prop_of_mvpoly_poly_lem_10 (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) (b : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : Space2 n × ℂ → ℂ) (hh : Z.IsDiffOnDiffEqPred h) (j : ℕ) (h_poly_hyp_58 : Space2 n) (hξ : MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600 ≠ 0) :
    DifferentiableAt ℂ (mvpolyPolyDef_1404 Z b h j) h_poly_hyp_58 := by
  obtain ⟨a₀, ha₀⟩ := norm_exists_lem_58 hS Z
  obtain ⟨R, hR⟩ : ∃ R, R = (mvpolyPolyMvpolyDef_352 Z.eqn h_poly_hyp_58).roots.toFinset := ⟨_, rfl⟩
  obtain ⟨ρ, h_step_hyp_49854⟩ : ∃ ρ, ρ = Z.abelian_heights_eq_lem_3072 a₀ h_poly_hyp_58 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    have h1 : 0 < ‖MvPolynomial.eval h_poly_hyp_58 Z.matrix_linear_eq_lem_10600‖ := norm_pos_iff.2 hξ
    have h2 : 0 < 2 + matrixNormSumDef h_poly_hyp_58 := by linarith [polynomial_rings_le_lem_1180 h_poly_hyp_58]
    rw [h_step_hyp_49854, CombinatoricsGraphNs30.abelian_heights_eq_lem_3072]
    positivity
  have hcard : R.card = Z.eqn.natDegree := by
    rw [hR, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (separable_prop_of_mvpoly_poly_lem Z hξ)),
      IsAlgClosed.card_roots_eq_natDegree, nat_deg_eq_lem_64]
  have hex : ∀ r : R, ∃ t, Z.IsDiffOnDiffMemPred (ball h_poly_hyp_58 ρ) t ∧ t h_poly_hyp_58 = r := fun r => by
    obtain ⟨t, h1, h2⟩ := (ha₀ (h_poly_hyp_58, r.1) (combinatorics_graph_mem_of_mvpoly_poly_lem Z hξ (hR ▸ r.2))).2
    exact ⟨t, h_step_hyp_49854 ▸ h1, h2⟩
  choose t ht ht₀ using hex
  have hcont : ∀ r, ContinuousAt (t r) h_poly_hyp_58 := fun r =>
    ((ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).continuousAt
  have coeff_ne_zero_of_val_lem : ∀ᶠ ξ in 𝓝 h_poly_hyp_58, ∀ r r' : R, r ≠ r' → t r ξ ≠ t r' ξ := by
    refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun r' => ?_
    by_cases h_eq_hyp_2206 : r = r'
    · exact Filter.Eventually.of_forall fun _ h' => absurd h_eq_hyp_2206 h'
    · have : t r h_poly_hyp_58 ≠ t r' h_poly_hyp_58 := by
        rw [ht₀, ht₀]; exact fun e => h_eq_hyp_2206 (Subtype.ext e)
      exact ((hcont r).sub (hcont r')).eventually_ne (sub_ne_zero.2 this) |>.mono
        fun _ h' _ e => h' (sub_eq_zero.2 e)
  have hball : ∀ᶠ ξ in 𝓝 h_poly_hyp_58, ξ ∈ ball h_poly_hyp_58 ρ := isOpen_ball.mem_nhds (mem_ball_self hρ)
  have heq : mvpolyPolyDef_1404 Z b h j =ᶠ[𝓝 h_poly_hyp_58] fun ξ => ∑ r : R,
      h (ξ, t r ξ) * abelianHeightsDef_36 b (ξ, t r ξ) * abelianHeightsDef_36 (IsMvpolyPolyCoeffLtPred8 Z.eqn j) (ξ, t r ξ) := by
    filter_upwards [coeff_ne_zero_of_val_lem, hball] with ξ h_step_hyp_45566 h_mem_hyp_2296
    have hinj : Function.Injective fun r : R => t r ξ := fun r r' e => by
      by_contra h_eq_hyp_2206; exact h_step_hyp_45566 r r' h_eq_hyp_2206 e
    have hsub : Finset.univ.image (fun r : R => t r ξ) ⊆ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset := by
      intro s hs
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
      have hp : (ξ, t r ξ) ∈ Z.matrix_linear_nonempty_lem_12 := (ht r).2.2 ξ h_mem_hyp_2296
      show t r ξ ∈ (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (mvpoly_poly_ne_zero_lem_34 Z ξ), Polynomial.IsRoot.def]
      simpa [abelianHeightsDef_36, mvpolyPolyMvpolyDef_352, Polynomial.eval_map] using hp.1
    have h_closed_hyp_32 : Finset.univ.image (fun r : R => t r ξ) = (mvpolyPolyMvpolyDef_352 Z.eqn ξ).roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hcard]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nat_deg_eq_lem_64 Z ξ).le)
    unfold mvpolyPolyDef_1404
    rw [← h_closed_hyp_32, Finset.sum_image fun r _ r' _ e => hinj e]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  refine DifferentiableAt.fun_sum fun r _ => ?_
  have htd : DifferentiableAt ℂ (t r) h_poly_hyp_58 := (ht r).2.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have h_nat_deg_le_hyp_12 : DifferentiableAt ℂ (fun ξ => h (ξ, t r ξ)) h_poly_hyp_58 :=
    (hh _ _ (ht r)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  exact (h_nat_deg_le_hyp_12.mul (mvpoly_poly_diff_eq_lem_8 b htd)).mul (mvpoly_poly_diff_eq_lem_8 _ htd)

private theorem mvpoly_poly_diff_eq_lem (f : Space2 n → ℂ) (D : MvPolynomial (Fin n) ℂ)
    (hd : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → DifferentiableAt ℂ f ξ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    Differentiable ℂ fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ := by
  intro h_poly_hyp_58
  have hu := mvpoly_poly_eq_lem_712 D
  by_cases h₀ : MvPolynomial.eval h_poly_hyp_58 D = 0
  · have hball : ∀ᶠ ξ in 𝓝 h_poly_hyp_58, ‖MvPolynomial.eval ξ D * f ξ‖ ≤
        (|K| * (2 + ‖h_poly_hyp_58‖) ^ k) * ‖MvPolynomial.eval ξ D‖ := by
      filter_upwards [Metric.ball_mem_nhds h_poly_hyp_58 one_pos] with ξ hξ
      by_cases h_step_hyp_19986 : MvPolynomial.eval ξ D = 0
      · simp [h_step_hyp_19986]
      · rw [norm_mul, mul_comm]
        gcongr
        have hle : ‖ξ‖ ≤ ‖h_poly_hyp_58‖ + 1 := by
          have := norm_le_norm_add_norm_sub' ξ h_poly_hyp_58
          rw [mem_ball, dist_eq_norm] at hξ
          linarith
        calc ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k := hK ξ h_step_hyp_19986
          _ ≤ |K| * (1 + ‖ξ‖) ^ k := by gcongr; exact le_abs_self K
          _ ≤ |K| * (2 + ‖h_poly_hyp_58‖) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) (abs_nonneg K)
    have h_step_hyp_29690 : (fun ξ => MvPolynomial.eval ξ D * f ξ) =O[𝓝 h_poly_hyp_58] fun ξ => MvPolynomial.eval ξ D :=
      Asymptotics.IsBigO.of_bound _ hball
    have ht : Tendsto (fun ξ => MvPolynomial.eval ξ D) (𝓝 h_poly_hyp_58) (𝓝 0) := by
      simpa [h₀] using (hu h_poly_hyp_58).continuousAt.tendsto
    have ho₁ : (fun ξ => MvPolynomial.eval ξ D) =o[𝓝 h_poly_hyp_58] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 ht
    have h_mvpoly_poly_eq_hyp_16 : (fun ξ => MvPolynomial.eval ξ D) =O[𝓝 h_poly_hyp_58] fun ξ => ‖ξ - h_poly_hyp_58‖ := by
      simpa [h₀] using (hu h_poly_hyp_58).hasFDerivAt.isBigO_sub.norm_right
    have h_eq_hyp_1326 : (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) =o[𝓝 h_poly_hyp_58] fun ξ => ‖ξ - h_poly_hyp_58‖ * 1 :=
      (h_mvpoly_poly_eq_hyp_16.mul_isLittleO (h_step_hyp_29690.trans_isLittleO ho₁)).congr_left fun ξ => by ring
    have hfd : HasFDerivAt (fun ξ => MvPolynomial.eval ξ D ^ 2 * f ξ) (0 : Space2 n →L[ℂ] ℂ) h_poly_hyp_58 := by
      rw [hasFDerivAt_iff_isLittleO]
      simp only [h₀, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
        zero_apply]
      have h₂ : (fun ξ : Space2 n => ‖ξ - h_poly_hyp_58‖ * 1) =O[𝓝 h_poly_hyp_58] fun ξ => ξ - h_poly_hyp_58 := by
        simpa using (Asymptotics.isBigO_refl (fun ξ : Space2 n => ξ - h_poly_hyp_58) (𝓝 h_poly_hyp_58)).norm_left
      simpa using h_eq_hyp_1326.trans_isBigO h₂
    exact hfd.differentiableAt
  · exact ((hu h_poly_hyp_58).pow 2).mul (hd h_poly_hyp_58 h₀)

private theorem mvpoly_poly_norm_exists_lem_26 (f : Space2 n → ℂ) (D : MvPolynomial (Fin n) ℂ) (K : ℝ) (k : ℕ)
    (hK : ∀ ξ, MvPolynomial.eval ξ D ≠ 0 → ‖f ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    ∃ (K' : ℝ) (k' : ℕ), ∀ ξ, ‖MvPolynomial.eval ξ D ^ 2 * f ξ‖ ≤ K' * (1 + ‖ξ‖) ^ k' := by
  obtain ⟨C, m, hC⟩ := mvpoly_poly_tot_deg_le_lem_186 D
  refine ⟨C ^ 2 * |K|, 2 * m + k, fun ξ => ?_⟩
  have h1 : 0 ≤ 1 + ‖ξ‖ := by positivity
  by_cases hξ : MvPolynomial.eval ξ D = 0
  · simp only [hξ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_zero]
    positivity
  · rw [norm_mul, norm_pow]
    have hf : ‖f ξ‖ ≤ |K| * (1 + ‖ξ‖) ^ k := (hK ξ hξ).trans (by gcongr; exact le_abs_self K)
    have hD : ‖MvPolynomial.eval ξ D‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 := by
      gcongr
      exact hC ξ
    calc ‖MvPolynomial.eval ξ D‖ ^ 2 * ‖f ξ‖ ≤ (C * (1 + ‖ξ‖) ^ m) ^ 2 * (|K| * (1 + ‖ξ‖) ^ k) := by
          gcongr
      _ = C ^ 2 * |K| * (1 + ‖ξ‖) ^ (2 * m + k) := by ring

theorem combinatorics_graph_eq_lem_6016 : PolynomialRingsNs1950 := by
  intro _ hS n Z
  obtain ⟨a, b, hab⟩ := Z.artin_galois_eq_lem_1140
  refine ⟨3, fun h hh hg => ?_⟩
  have key : ∀ j, ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ,
      MvPolynomial.eval ξ M = MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ^ 2 * mvpolyPolyDef_1404 Z b h j ξ := by
    intro j
    obtain ⟨K, k, hK⟩ := mvpoly_poly_norm_exists_lem_24 hS Z b h hg j
    obtain ⟨K', k', hK'⟩ := mvpoly_poly_norm_exists_lem_26 _ Z.matrix_linear_eq_lem_10600 K k hK
    exact mvpoly_poly_eq_of_diff_norm_lem _
      (mvpoly_poly_diff_eq_lem _ Z.matrix_linear_eq_lem_10600 (diff_prop_of_mvpoly_poly_lem_10 hS Z b h hh j) K k hK) K' k' hK'
  choose M hM using key
  refine ⟨∑ j ∈ Finset.range Z.eqn.natDegree, Polynomial.C (M j) * Polynomial.X ^ j, ?_, ?_⟩
  · have hd := Z.degree_pos
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Z.eqn.natDegree - 1) ?_) (by omega)
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hj; omega)
  · intro p hp
    have := mvpoly_poly_nat_deg_mem_lem Z a b hab h p hp
    simp only [abelianHeightsDef_36, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, hM]
    calc ∑ j ∈ Finset.range Z.eqn.natDegree, MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ 2 * mvpolyPolyDef_1404 Z b h j p.1 * p.2 ^ j
        = MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ 2 *
            ∑ j ∈ Finset.range Z.eqn.natDegree, mvpolyPolyDef_1404 Z b h j p.1 * p.2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [this]; ring

end Arithmetic2.Hyperbolic
