module
public import Proofs.MvPolynomial.MvpolyPolyMatrix35

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private def auxDef_3317 : aux_sym_10374 g M ⊕ aux_sym_10374 g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def complexDef_331 (a c : ℕ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ :=
  weightedHomogeneousComponent (auxDef_12986 g M) a
    (weightedHomogeneousComponent (auxDef_1758 g M) c P)

private def mvpolyAlgHomComplexDef (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :
    MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (auxDef_3317 i)

private lemma eval_eq_of_mvpoly_complex_lem_30 (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    eval v (mvpolyAlgHomComplexDef y P) = eval (fun i => y i * v (auxDef_3317 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyAlgHomComplexDef]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [mvpolyAlgHomComplexDef] at hp ⊢; exact Or.inl hp

private lemma eq_of_matrix_complex_lem_52 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    aux_sym_534 M τ z (v 0) (v 1) = fun i => matrixComplexDef_45 M τ z i * v (auxDef_3317 i) := by
  funext i
  cases i <;> simp [aux_sym_534, matrixComplexDef_45, auxDef_3317, aux_sym_5297, mul_comm]

private lemma eval_of_complex_lem_4 (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ)
    (n : aux_sym_10374 g M ⊕ aux_sym_10374 g M →₀ ℕ) :
    mvpolyAlgHomComplexDef y (monomial n 1) =
      monomial (n.mapDomain auxDef_3317) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [mvpolyAlgHomComplexDef]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [mvpolyAlgHomComplexDef, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma finsupp_eq_lem_114 (n : aux_sym_10374 g M ⊕ aux_sym_10374 g M →₀ ℕ) :
    n.mapDomain auxDef_3317 0 = Finsupp.weight (auxDef_12986 g M) n ∧
      n.mapDomain auxDef_3317 1 = Finsupp.weight (auxDef_1758 g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [auxDef_3317, auxDef_12986, auxDef_1758]

private lemma finsupp_eq_of_complex_lem
    (w : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℕ) (k : ℕ) (n : aux_sym_10374 g M ⊕ aux_sym_10374 g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma coeff_eval_eq_of_mvpoly_lem_4 (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (mvpolyAlgHomComplexDef y P).coeff m = eval y (complexDef_331 (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain auxDef_3317 = m ↔
        Finsupp.weight (auxDef_12986 g M) n = m 0 ∧
          Finsupp.weight (auxDef_1758 g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := finsupp_eq_lem_114 (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [complexDef_331, finsupp_eq_of_complex_lem]
    conv_lhs => rw [e, map_mul, eval_of_complex_lem_4, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (auxDef_1758 g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), finsupp_eq_of_complex_lem]
      by_cases h1 : Finsupp.weight (auxDef_12986 g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, complexDef_331]

private lemma of_mvpoly_complex_lem_55 (a c : ℕ)
    (P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    AuxNs499 (complexDef_331 a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [complexDef_331, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma eval_of_mvpoly_complex_lem_4 (y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ)
    (Q A : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (auxDef_3317 i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (auxDef_3317 i)) A) (a c : ℕ) :
    eval y (complexDef_331 a c Q) * W =
      κ * eval y (complexDef_331 (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have aux_sym_8159 : monomial e W * mvpolyAlgHomComplexDef y Q = C κ * mvpolyAlgHomComplexDef y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v aux_sym_6589 => ?_
    have h0 : v 0 ≠ 0 := aux_sym_6589 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := aux_sym_6589 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, eval_eq_of_mvpoly_complex_lem_30, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) aux_sym_8159
  simp only [coeff_monomial_mul, coeff_C_mul, coeff_eval_eq_of_mvpoly_lem_4] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma complex_mem_of_matrix_lem_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    aux_sym_534 M τ z s t ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma aeval_eval_eq_of_mvpoly_lem_29 {d : ℕ} (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ aux_sym_10374 g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.aux_sym_313 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, AuxNs6719.aux_sym_313]

private lemma ne_zero_of_matrix_complex_lem_7 (hAn : matrixComplexDef_198) (h_step_25364 : matrixComplexDef_109)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ)
    (I : Option (Fin g) → aux_sym_10374 g M) {z : Fin g → ℂ} (hz : matrixDetComplexDef_71 M τ z I ≠ 0) :
    ∃ z₀, matrixDetComplexDef_71 M τ z₀ I ≠ 0 ∧ aux_sym_3667 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => matrixDetComplexDef_71 M τ w I := by
    unfold matrixDetComplexDef_71
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have aux_sym_398 : (fun w => aux_sym_3667 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have aux_sym_6647 := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) aux_sym_398
  obtain ⟨w, hw⟩ := h_step_25364 g M τ hM hτ (I none)
  exact hw (aux_sym_6647 (Set.mem_univ w))

private lemma mvpoly_ring_hom_of_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (aux_sym_534 M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * matrixComplexDef_138 M τ c)
        (fun c => t * aux_sym_3667 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [aux_sym_534, aux_sym_5297]

private lemma mvpoly_poly_eq_zero_of_matrix_lem (I : Option (Fin g) → aux_sym_10374 g M)
    (q : Polynomial (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), AuxNs1421 τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * matrixComplexDef_138 M τ c)
          (fun c => (t : ℂ) * aux_sym_3667 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (matrixDetComplexDef_71 M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (matrixComplexOptionDef_8 M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold matrixComplexOptionDef_8
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have h_step_35653 := mvpoly_ring_hom_of_matrix_lem (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at h_step_35653
    rw [h_step_35653]
    simpa using key
  · simp

private lemma complex_of_matrix_option_lem_2 (I : Option (Fin g) → aux_sym_10374 g M)
    (hS : ∀ (I : Option (Fin g) → aux_sym_10374 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), AuxNs1421 τ₁ → AuxNs1421 τ₂ →
      aux_sym_534 M τ₁ z₁ s₁ t₁ = aux_sym_534 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDetComplexDef_71 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDetComplexDef_71 M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (z : Fin g → ℂ) (s t : ℂ) :
    matrixComplexOptionDef_8 M I (aux_sym_534 M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (matrixDetComplexDef_71 M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      AuxNs1421 p.1 ∧ aux_sym_534 M τ z s t = aux_sym_534 M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold matrixComplexOptionDef_8
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem aux_lem_27999 : auxDef_3410 := by
  intro h_step_14129 h_step_52900 h_step_35790 h_step_15831 h_step_38118 h_step_3639 h_step_20964 h_step_25364 hAn h_step_80 h_step_23692 g
  obtain ⟨M₁, hM₁, hF⟩ := h_step_14129 g
  obtain ⟨M₂, hM₂, hS⟩ := h_step_52900 g
  obtain ⟨M₃, h_step_10582, hC⟩ := h_step_35790 g
  obtain ⟨M₄, h_step_6531, hG⟩ := h_step_15831 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos h_step_10582 h_step_6531)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have aux_sym_5663 : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have aux_sym_6133 : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, h_step_44811, h_step_12884⟩ := ne_zero_of_matrix_complex_lem_7 hAn h_step_25364 hM hτ I hz
  obtain ⟨aux_sym_4684, 𝒢, h, hpres, h_step_52168, hdisc⟩ := hG M hM aux_sym_5663 τ z₀ hτ ⟨I none, h_step_12884⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := h_step_20964 g M hM
  have h_step_5646 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have aux_sym_5102 : ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M), eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (matrixComplexOptionDef_8 M I x) = 0 :=
    fun x _ _ => mvpoly_poly_eq_zero_of_matrix_lem I q hq x
  have h_step_50900 : {x | x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∧ eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0} ⊆
      complexFinsetEvalDef_7 g M := fun x hx => h_step_52168 x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (matrixComplexOptionDef_8 M I) (complexFinsetEvalDef_7 g M) := hC M hM d3 I
  obtain ⟨A, B, h_step_35973, hAB⟩ :=
    h_step_38118 _ _ h aux_sym_4684 𝒢 hP hpres _ (matrixComplexOptionDef_8 M I) h_step_5646 aux_sym_5102 (hwc.mono h_step_50900)
  obtain ⟨A', k, hA'⟩ :=
    h_step_3639 _ _ h aux_sym_4684 𝒢 hP hpres _ (matrixComplexOptionDef_8 M I) A B h_step_5646 aux_sym_5102 h_step_35973 hAB
  have aux_sym_9549 : ∀ x ∈ complexFinsetEvalDef_7 g M,
      eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ^ k * matrixComplexOptionDef_8 M I x = eval x A' := by
    intro x hx
    have h_step_8983 : Continuous fun y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ =>
        eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 :=
      (continuous_eval 𝒢.aux_sym_8326).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ^ k * matrixComplexOptionDef_8 M I y -
        eval y A') (complexFinsetEvalDef_7 g M) :=
      ((h_step_8983.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have h_step_17680 : {y | y ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∧ eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0 ∧
        eval y B ≠ 0} ⊆ complexFinsetEvalDef_7 g M := fun y hy => h_step_50900 ⟨hy.1, hy.2.1⟩
    have aux_sym_446 := h_step_80 _ _ h aux_sym_4684 𝒢 B hP hpres h_step_35973 hx.1
    have hmem := ((hFc x hx).mono h_step_17680).mem_closure_image aux_sym_446
    have hsub : (fun y => eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ^ k * matrixComplexOptionDef_8 M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∧ eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ := aeval 𝒢.coord 𝒢.aux_sym_8326 ^ k
    with hQ
  have h_step_2147 : ∀ x, eval x Q = eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ^ k := fun x => by
    rw [hQ, map_pow, aeval_eval_eq_of_mvpoly_lem_29]
  have aux_sym_8526 : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ' → ∀ z' : Fin g → ℂ,
      aux_sym_3667 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => matrixComplexDef_45 M τ' z' i * v (auxDef_3317 i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * matrixDetComplexDef_71 M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => matrixComplexDef_45 M τ' z' i * v (auxDef_3317 i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← eq_of_matrix_complex_lem_52]
    obtain ⟨T, hT, hχ⟩ := h_step_23692 g M hM aux_sym_6133 τ' hτ'
    have hxg : aux_sym_534 M τ' z' (v 0) (v 1) ∈ complexFinsetEvalDef_7 g M := by
      refine ⟨complex_mem_of_matrix_lem_4 hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [aux_sym_534, aux_sym_5297, h0] using hχ c hc
      · simp [aux_sym_534, h1, hθ]
    have he := aux_sym_9549 _ hxg
    rw [complex_of_matrix_option_lem_2 I (hS M hM d2) hτ'] at he
    rw [h_step_2147, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have h_step_17208 : mvpolyAlgHomComplexDef (matrixComplexDef_45 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [eval_eq_of_mvpoly_complex_lem_30, map_zero] at this
    simp only [mul_one] at this
    rw [h_step_2147] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h_step_17208
  rw [coeff_eval_eq_of_mvpoly_lem_4] at hm
  set a := m 0
  set c := m 1
  have h_step_29025 := of_mvpoly_complex_lem_55 (g := g) (M := M) a c Q
  refine ⟨complexDef_331 (a + 2) (c + (g + 1)) A',
    complexDef_331 a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), of_mvpoly_complex_lem_55 _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, h_step_44811⟩
  · convert (h_step_29025.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [auxDef_12986]
  · convert (h_step_29025.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [auxDef_1758]
  · intro τ' hτ' z'
    by_cases hθ : aux_sym_3667 M τ' z' (I none) = 0
    · simp [matrixComplexDef_45, hθ]
    · have key := eval_of_mvpoly_complex_lem_4 (matrixComplexDef_45 M τ' z') Q A' (matrixDetComplexDef_71 M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (aux_sym_8526 τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, matrixComplexDef_45, Sum.elim_inl, Sum.elim_inr]
      simp only [matrixComplexDef_45] at key
      linear_combination (matrixComplexDef_138 M τ' b ^ 2 * aux_sym_3667 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, matrixComplexDef_45, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ h_step_12884)

end aux_sym_5167.aux_sym_6953
