import Proofs.CoreArithmetic.CoreArithmeticNs2522PolynomialRingsNe

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem card_eq_lem_178 (g M : ℕ) : Fintype.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_ne_zero_lem_24 (g : ℕ) : Fintype.card (MatrixLinearNs1568 (Fin g) 2) = 4 ^ g := by
  rw [card_eq_lem_178, pow_mul]; norm_num

theorem matrix_linear_eq_lem_5776 (hM : M ≠ 0) (hN : N ∣ M) (b : MatrixLinearNs1568 (Fin g) N) : CoreArithmeticNs22 M (IsConvexMeasureExistsPred2 b) 0 := by
  simpa using (core_arithmetic_iff_lem_706 0 b).polynomial_rings_eq_lem_88 hM hN

theorem matrix_linear_eq_lem_9274 {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : MatrixLinearNs1568 (Fin g) M, ρ (IsConvexMeasureExistsPred2 b) = ρ' (IsConvexMeasureExistsPred2 b))
    (h' : ∀ b : MatrixLinearNs1568 (Fin g) N, ρ (a + IsConvexMeasureExistsPred2 b) = ρ' (a + IsConvexMeasureExistsPred2 b)) : mvpolyPolyAbsDef N M a χ ρ = mvpolyPolyAbsDef N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [mvpolyPolyAbsDef, h, h']

theorem CombinatoricsGraphNs704.CoreArithmeticNs3616.matrix_linear_ne_zero_lem_232 (hP : IsMatrixEqPred60) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h_step_hyp_31450 : MatrixLinearNs1282 Ω') (h : γ.CoreArithmeticNs3616 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ mvpolyPolyAbsDef N M a χ (mvpoly_poly_ideal_eq_zero_lem_10 Ω) = c • mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : mvpoly_poly_ideal_eq_zero_lem_10 Ω a none = c * γ.absProdMatrixDef Ω' a none := by
    rw [(hP g Ω h_step_hyp_61992 a).1, hT, CombinatoricsGraphNs704.absProdMatrixDef, (hP g Ω' h_step_hyp_31450 _).1, mul_assoc]
  refine ⟨c ^ coreArithmeticDef_1726 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [mvpolyPolyAbsDef, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [mvpolyPolyAbsDef, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_ne_zero_lem_24, coreArithmeticDef_1726, coreArithmeticDef_640]
    ring
  · have h₁ : (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω' (a + IsConvexMeasureExistsPred2 (I i)) j).det =
        (∏ i, ex (sym (IsConvexMeasureExistsPred2 (I i)) a)) * ((∏ i, γ.phase (a + IsConvexMeasureExistsPred2 (I i))) *
          detMatrixDef Ω' fun i => γ.map (a + IsConvexMeasureExistsPred2 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_prod_eq_of_matrix_lem_10]
      simp only [CombinatoricsGraphNs704.absProdMatrixDef, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + IsConvexMeasureExistsPred2 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [mvpolyPolyAbsDef, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_prod_eq_of_matrix_lem_10 Ω (fun i => ex (sym (IsConvexMeasureExistsPred2 (I i)) a)) fun i => a + IsConvexMeasureExistsPred2 (I i), h₀, coreArithmeticDef_1726, coreArithmeticDef_640]
    simp only [mul_pow, h₂]
    ring

theorem CombinatoricsGraphNs704.matrix_linear_exists_lem_158 (hP : IsMatrixEqPred60) (γ : CombinatoricsGraphNs704 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : CoreArithmeticNs22 M a 0) :
    ∃ (b : MatrixLinearNs1568 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, MatrixLinearNs1282 Ω → ∀ j, γ.absProdMatrixDef Ω a j = η * mvpoly_poly_ideal_eq_zero_lem_10 Ω (IsConvexMeasureExistsPred2 b) j := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 ha
  obtain ⟨b, hb⟩ := (((γ.prop_fld_1958 _ _ _).2 ha).trans (γ.map_zero.polynomial_rings_eq_lem_88 hM h₂.two_dvd)).convex_measure_eq_zero_lem_962 hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.norm_eq_lem_52 hP
  refine ⟨b, γ.phase (core_arithmetic_eq_lem_118 M l) * η, ?_, fun Ω h_step_hyp_61992 j => by rw [CombinatoricsGraphNs704.absProdMatrixDef, h Ω h_step_hyp_61992, mul_assoc]⟩
  rw [mul_pow, γ.combinatorics_graph_eq_lem_258 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (matrix_linear_eq_lem_5776 hM dvd_rfl b), one_pow]

theorem GaloisFinrankStruct (hP : IsMatrixEqPred60) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : CoreArithmeticNs22 M a 0)
    (χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → CombinatoricsGraphNs704 (Fin g)),
      Fintype.card S ≤ coreArithmeticDef_998 g M ∧ (∀ s, (δ s).CoreArithmeticNs44) ∧ ∀ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 → ∃ s, ∀ Ω, MatrixLinearNs1282 Ω →
        mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) = mvpolyPolyAbsDef N M a χ ((δ s).absProdMatrixDef Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : MatrixLinearNs1568 (Fin g) M ⊕ MatrixLinearNs1568 (Fin g) N → V (Fin g) := Sum.elim IsConvexMeasureExistsPred2 fun b => a + IsConvexMeasureExistsPred2 b
  have hp : ∀ x, CoreArithmeticNs22 M (p x) 0 := by
    rintro (b | b)
    · exact matrix_linear_eq_lem_5776 hM dvd_rfl b
    · exact ((core_arithmetic_iff_lem_706 a b).polynomial_rings_eq_lem_88 hM hN).trans ha
  let h_step_hyp_41178 (γ : CombinatoricsGraphNs704 (Fin g)) (κ : MatrixLinearNs1568 (Fin g) M ⊕ MatrixLinearNs1568 (Fin g) N → MatrixLinearNs1568 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, MatrixLinearNs1282 Ω → ∀ j, γ.absProdMatrixDef Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * mvpoly_poly_ideal_eq_zero_lem_10 Ω (IsConvexMeasureExistsPred2 (κ x).1) j
  have hc (γ : CombinatoricsGraphNs704 (Fin g)) : ∃ κ, h_step_hyp_41178 γ κ := by
    choose b η hη h using fun x => γ.matrix_linear_exists_lem_158 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_step_hyp_61992 j => by rw [h x Ω h_step_hyp_61992, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ h_step_hyp_41178 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_eq_lem_178, card_eq_lem_178, Fintype.card_fin, coreArithmeticDef_998]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ h_step_hyp_41178 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (x) : γ.absProdMatrixDef Ω (p x) = he.choose.absProdMatrixDef Ω (p x) :=
      funext fun j => (hκ x Ω h_step_hyp_61992 j).trans (he.choose_spec.2 x Ω h_step_hyp_61992 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_step_hyp_61992 => matrix_linear_eq_lem_9274 (fun b => key Ω h_step_hyp_61992 (.inl b)) fun b => key Ω h_step_hyp_61992 (.inr b)⟩

theorem norm_le_lem_976 (hB : IsMatrixNormNeZeroPred) (hM : M ≠ 0) (hR : R ≠ 0) (h : MatrixLinearNs242 (1 / R) Ω) :
    ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)‖ ≤ coreArithmeticDef_1096 g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_hyp_21066
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have artin_galois_le_lem_3434 (a j) : ‖γ.absProdMatrixDef Ω a j‖ ≤ B := by
    rw [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, γ.matrix_norm_ne_zero_lem, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have val_fld_5832 : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have h_le_hyp_9770 : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ val_fld_5832 (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have core_arithmetic_eq_lem_15176 : (coreArithmeticDef_1096 g M R : ℝ) = T ^ coreArithmeticDef_1726 g := by
    rw [coreArithmeticDef_1096, hT, h_step_hyp_21066]
    push_cast
    rfl
  rw [core_arithmetic_eq_lem_15176]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [mvpolyPolyAbsDef, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770) _
  · have hp : ‖∏ c, γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_ne_zero_lem_24, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770
    rw [mvpolyPolyAbsDef, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * coreArithmeticDef_640 g + 1) := by
          gcongr
          exact (artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770
      _ = _ := by rw [coreArithmeticDef_1726, coreArithmeticDef_640]; ring
  · have hd : ‖(of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω (a + IsConvexMeasureExistsPred2 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω (a + IsConvexMeasureExistsPred2 (I i)) j) fun i j => by
          change ‖ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω (a + IsConvexMeasureExistsPred2 (I i)) j‖ ≤ B
          rw [norm_mul, norm_exists_lem_202, one_mul]
          exact artin_galois_le_lem_3434 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_le_hyp_9770
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω (a + IsConvexMeasureExistsPred2 (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [mvpolyPolyAbsDef, norm_mul, norm_pow]
    calc _ ≤ T ^ coreArithmeticDef_640 g * T := by
          gcongr
          exact (artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770
      _ ≤ _ := by
          rw [← pow_succ, coreArithmeticDef_1726]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (coreArithmeticDef_640 g)])

theorem CombinatoricsGraphNs850.norm_le_lem_642 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_step_hyp_61992 : Ω ∈ F) (γ : CombinatoricsGraphNs704 (Fin g)) : ∃ b : MatrixLinearNs1568 (Fin g) M, 1 / 2 ≤ ‖γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_step_hyp_61992
  obtain ⟨b, hb⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ (matrix_linear_eq_lem_5776 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.norm_eq_lem_52 hP
  refine ⟨b, ?_⟩
  rwa [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, γ.matrix_norm_ne_zero_lem, one_mul, hj Ω (h.absDef_314 Ω h_step_hyp_61992), norm_mul, hη, one_mul,
    (hP g Ω (h.absDef_314 Ω h_step_hyp_61992) _).1]

theorem CombinatoricsGraphNs850.norm_le_lem_630 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (h_step_hyp_61992 : Ω ∈ F) : 1 ≤ 2 ^ coreArithmeticDef_1726 g * ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)‖ := by
  obtain ⟨b, hb⟩ := h.norm_le_lem_642 hP hM h₂ hN h_step_hyp_61992 γ
  have h₁ := norm_le_pi_norm (mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)) (.inl b)
  rw [mvpolyPolyAbsDef, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ coreArithmeticDef_1726 g * (1 / 2) ^ coreArithmeticDef_1726 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end CoreArithmeticNs2522
