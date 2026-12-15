module
public import Proofs.PolynomialRings.AbelianHeightsMatrix34

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mvpolyPolyDef_362 : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def mvpolyPolyMvpolyDef_232 (a c : ℕ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ :=
  weightedHomogeneousComponent (polynomialRingsDef_1158 g M) a
    (weightedHomogeneousComponent (mvpolyPolyDef_188 g M) c P)

private def mvpolyPolyDef_236 (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :
    MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (mvpolyPolyDef_362 i)

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1224 (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    eval v (mvpolyPolyDef_236 y P) = eval (fun i => y i * v (mvpolyPolyDef_362 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_236]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [mvpolyPolyDef_236] at hp ⊢; exact Or.inl hp

private lemma polynomial_rings_eq_of_matrix_lem_36 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    matrixDef_34 M τ z (v 0) (v 1) = fun i => matrixDef_232 M τ z i * v (mvpolyPolyDef_362 i) := by
  funext i
  cases i <;> simp [matrixDef_34, matrixDef_232, mvpolyPolyDef_362, matrixDef_484, mul_comm]

private lemma polynomial_rings_eq_lem_4988 (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ)
    (n : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M →₀ ℕ) :
    mvpolyPolyDef_236 y (monomial n 1) =
      monomial (n.mapDomain mvpolyPolyDef_362) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [mvpolyPolyDef_236]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [mvpolyPolyDef_236, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma polynomial_rings_eq_lem_5130 (n : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M →₀ ℕ) :
    n.mapDomain mvpolyPolyDef_362 0 = Finsupp.weight (polynomialRingsDef_1158 g M) n ∧
      n.mapDomain mvpolyPolyDef_362 1 = Finsupp.weight (mvpolyPolyDef_188 g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [mvpolyPolyDef_362, polynomialRingsDef_1158, mvpolyPolyDef_188]

private lemma polynomial_rings_eq_lem_6292
    (w : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℕ) (k : ℕ) (n : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_eq_of_mvpoly_poly_lem_102 (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (mvpolyPolyDef_236 y P).coeff m = eval y (mvpolyPolyMvpolyDef_232 (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain mvpolyPolyDef_362 = m ↔
        Finsupp.weight (polynomialRingsDef_1158 g M) n = m 0 ∧
          Finsupp.weight (mvpolyPolyDef_188 g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := polynomial_rings_eq_lem_5130 (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [mvpolyPolyMvpolyDef_232, polynomial_rings_eq_lem_6292]
    conv_lhs => rw [e, map_mul, polynomial_rings_eq_lem_4988, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (mvpolyPolyDef_188 g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), polynomial_rings_eq_lem_6292]
      by_cases h1 : Finsupp.weight (polynomialRingsDef_1158 g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, mvpolyPolyMvpolyDef_232]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_634 (a c : ℕ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) :
    WittSubspaceLawsNs (mvpolyPolyMvpolyDef_232 a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [mvpolyPolyMvpolyDef_232, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_188 (y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ)
    (Q A : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (mvpolyPolyDef_362 i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (mvpolyPolyDef_362 i)) A) (a c : ℕ) :
    eval y (mvpolyPolyMvpolyDef_232 a c Q) * W =
      κ * eval y (mvpolyPolyMvpolyDef_232 (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : monomial e W * mvpolyPolyDef_236 y Q = C κ * mvpolyPolyDef_236 y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v core_arithmetic_eq_lem_15176 => ?_
    have h0 : v 0 ≠ 0 := core_arithmetic_eq_lem_15176 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := core_arithmetic_eq_lem_15176 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_1224, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_eq_of_mvpoly_poly_lem_102] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma polynomial_rings_mem_of_matrix_lem_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    matrixDef_34 M τ z s t ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_504 {d : ℕ} (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, PolynomialRingsNs2284.combinatorics_graph_eq_of_finrank_lem]

private lemma polynomial_rings_exists_of_matrix_lem_4 (hAn : IsAnalyticMatrixEqPred) (h_step_hyp_28710 : IsMatrixExistsPred126)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) {z : Fin g → ℂ} (hz : matrixDef_878 M τ z I ≠ 0) :
    ∃ z₀, matrixDef_878 M τ z₀ I ≠ 0 ∧ matrixDef_362 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => matrixDef_878 M τ w I := by
    unfold matrixDef_878
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun w => matrixDef_362 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have witt_subspace_eq_zero_lem_174 := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨w, hw⟩ := h_step_hyp_28710 g M τ hM hτ (I none)
  exact hw (witt_subspace_eq_zero_lem_174 (Set.mem_univ w))

private lemma mvpoly_poly_eq_of_matrix_lem_28 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (matrixDef_34 M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * matrixDef_668 M τ c)
        (fun c => t * matrixDef_362 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [matrixDef_34, matrixDef_484]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_970 (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixDef_668 M τ c)
          (fun c => (t : ℂ) * matrixDef_362 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixDef_878 M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (polynomialRingsDef_498 M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold polynomialRingsDef_498
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have h_eq_hyp_6194 := mvpoly_poly_eq_of_matrix_lem_28 (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at h_eq_hyp_6194
    rw [h_eq_hyp_6194]
    simpa using key
  · simp

private lemma polynomial_rings_eq_of_matrix_lem_122 (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (hS : ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      matrixDef_34 M τ₁ z₁ s₁ t₁ = matrixDef_34 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDef_878 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDef_878 M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ) (s t : ℂ) :
    polynomialRingsDef_498 M I (matrixDef_34 M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (matrixDef_878 M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p.1 ∧ matrixDef_34 M τ z s t = matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold polynomialRingsDef_498
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem polynomial_rings_eq_lem_6260 : IsPolynomialRingsExistsPred110 := by
  intro h_eq_hyp_2486 h_mem_hyp_4116 h_step_hyp_40530 h_eq_hyp_2758 h_step_hyp_43174 h_eq_hyp_594 h_step_hyp_23672 h_step_hyp_28710 hAn h_step_hyp_106 h_step_hyp_26796 g
  obtain ⟨M₁, hM₁, hF⟩ := h_eq_hyp_2486 g
  obtain ⟨M₂, hM₂, hS⟩ := h_mem_hyp_4116 g
  obtain ⟨M₃, h_eq_hyp_1848, hC⟩ := h_step_hyp_40530 g
  obtain ⟨M₄, h_eq_hyp_1144, hG⟩ := h_eq_hyp_2758 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos h_eq_hyp_1848 h_eq_hyp_1144)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have core_arithmetic_le_lem_3474 : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have combinatorics_graph_eq_lem_3330 : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, h_step_hyp_50614, h_step_hyp_14622⟩ := polynomial_rings_exists_of_matrix_lem_4 hAn h_step_hyp_28710 hM hτ I hz
  obtain ⟨mvpoly_poly_det_exists_lem_2, 𝒢, h, hpres, h_step_hyp_58940, hdisc⟩ := hG M hM core_arithmetic_le_lem_3474 τ z₀ hτ ⟨I none, h_step_hyp_14622⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := h_step_hyp_23672 g M hM
  have h_step_hyp_6460 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M), eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (polynomialRingsDef_498 M I x) = 0 :=
    fun x _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_970 I q hq x
  have h_step_hyp_57512 : {x | x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} ⊆
      IsAbsExistsPred320 g M := fun x hx => h_step_hyp_58940 x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (polynomialRingsDef_498 M I) (IsAbsExistsPred320 g M) := hC M hM d3 I
  obtain ⟨A, B, h_step_hyp_40716, hAB⟩ :=
    h_step_hyp_43174 _ _ h mvpoly_poly_det_exists_lem_2 𝒢 hP hpres _ (polynomialRingsDef_498 M I) h_step_hyp_6460 witt_subspace_prop_of_mvpoly_poly_lem_138 (hwc.mono h_step_hyp_57512)
  obtain ⟨A', k, hA'⟩ :=
    h_eq_hyp_594 _ _ h mvpoly_poly_det_exists_lem_2 𝒢 hP hpres _ (polynomialRingsDef_498 M I) A B h_step_hyp_6460 witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_40716 hAB
  have schemes_curves_eq_lem_3492 : ∀ x ∈ IsAbsExistsPred320 g M,
      eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ k * polynomialRingsDef_498 M I x = eval x A' := by
    intro x hx
    have h_step_hyp_10212 : Continuous fun y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ =>
        eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 :=
      (continuous_eval 𝒢.matrix_linear_eq_lem_10600).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ^ k * polynomialRingsDef_498 M I y -
        eval y A') (IsAbsExistsPred320 g M) :=
      ((h_step_hyp_10212.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have h_abs_ne_zero_hyp_2 : {y | y ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
        eval y B ≠ 0} ⊆ IsAbsExistsPred320 g M := fun y hy => h_step_hyp_57512 ⟨hy.1, hy.2.1⟩
    have polynomial_rings_eq_lem_148 := h_step_hyp_106 _ _ h mvpoly_poly_det_exists_lem_2 𝒢 B hP hpres h_step_hyp_40716 hx.1
    have hmem := ((hFc x hx).mono h_abs_ne_zero_hyp_2).mem_closure_image polynomial_rings_eq_lem_148
    have hsub : (fun y => eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ^ k * polynomialRingsDef_498 M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ := aeval 𝒢.coord 𝒢.matrix_linear_eq_lem_10600 ^ k
    with hQ
  have h_step_hyp_2500 : ∀ x, eval x Q = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ k := fun x => by
    rw [hQ, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_504]
  have coreArithmeticDef_2274 : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z' : Fin g → ℂ,
      matrixDef_362 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => matrixDef_232 M τ' z' i * v (mvpolyPolyDef_362 i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * matrixDef_878 M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => matrixDef_232 M τ' z' i * v (mvpolyPolyDef_362 i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← polynomial_rings_eq_of_matrix_lem_36]
    obtain ⟨T, hT, hχ⟩ := h_step_hyp_26796 g M hM combinatorics_graph_eq_lem_3330 τ' hτ'
    have hxg : matrixDef_34 M τ' z' (v 0) (v 1) ∈ IsAbsExistsPred320 g M := by
      refine ⟨polynomial_rings_mem_of_matrix_lem_4 hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [mvpolyPolyProdDef_52, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [matrixDef_34, matrixDef_484, h0] using hχ c hc
      · simp [matrixDef_34, h1, hθ]
    have he := schemes_curves_eq_lem_3492 _ hxg
    rw [polynomial_rings_eq_of_matrix_lem_122 I (hS M hM d2) hτ'] at he
    rw [h_step_hyp_2500, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have h_ne_zero_hyp_604 : mvpolyPolyDef_236 (matrixDef_232 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1224, map_zero] at this
    simp only [mul_one] at this
    rw [h_step_hyp_2500] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h_ne_zero_hyp_604
  rw [coeff_eq_of_mvpoly_poly_lem_102] at hm
  set a := m 0
  set c := m 1
  have h_tendsto_hyp_68 := polynomial_rings_prop_of_mvpoly_poly_lem_634 (g := g) (M := M) a c Q
  refine ⟨mvpolyPolyMvpolyDef_232 (a + 2) (c + (g + 1)) A',
    mvpolyPolyMvpolyDef_232 a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), polynomial_rings_prop_of_mvpoly_poly_lem_634 _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, h_step_hyp_50614⟩
  · convert (h_tendsto_hyp_68.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [polynomialRingsDef_1158]
  · convert (h_tendsto_hyp_68.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [mvpolyPolyDef_188]
  · intro τ' hτ' z'
    by_cases hθ : matrixDef_362 M τ' z' (I none) = 0
    · simp [matrixDef_232, hθ]
    · have key := polynomial_rings_eq_of_mvpoly_poly_lem_188 (matrixDef_232 M τ' z') Q A' (matrixDef_878 M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (coreArithmeticDef_2274 τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, matrixDef_232, Sum.elim_inl, Sum.elim_inr]
      simp only [matrixDef_232] at key
      linear_combination (matrixDef_668 M τ' b ^ 2 * matrixDef_362 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, matrixDef_232, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ h_step_hyp_14622)

end Arithmetic2.AbelianHeights
