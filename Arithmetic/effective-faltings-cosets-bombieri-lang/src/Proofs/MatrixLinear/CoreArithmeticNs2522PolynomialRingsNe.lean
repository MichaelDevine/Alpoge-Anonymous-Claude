import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix230Part2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : MatrixStruct42 (Fin g)}
  {χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem polynomial_rings_ne_zero_lem_240 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_eq_lem_118 n (l + l') = core_arithmetic_eq_lem_118 n l + core_arithmetic_eq_lem_118 n l' := by
  rw [core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]

private theorem core_arithmetic_exists_lem_812 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_eq_lem_118 n (-l) = -core_arithmetic_eq_lem_118 n l := by
  ext <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170]

private theorem matrix_linear_exists_lem_924 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : CoreArithmeticStruct10 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = coreArithmeticDef_2590 b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_252 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) N) = 0 by
      ext <;> simp [coreArithmeticDef_2590], zero_add]⟩

theorem CoreArithmeticNs22.symm (h : CoreArithmeticNs22 N a a') : CoreArithmeticNs22 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [core_arithmetic_exists_lem_812, ← hl, neg_sub]⟩

theorem CoreArithmeticNs22.polynomial_rings_eq_lem_88 (hM : M ≠ 0) (hN : N ∣ M) (h : CoreArithmeticNs22 N a a') : CoreArithmeticNs22 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem matrix_linear_prop_lem_1862 (a : MatrixStruct42 (Fin g)) (b : CoreArithmeticStruct10 (Fin g) N) :
    CoreArithmeticNs22 N (a + matrixDef_680 b) a := by
  exact ⟨coreArithmeticDef_2590 b, by
    rw [add_sub_cancel_left, core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_118]⟩

theorem core_arithmetic_iff_lem_168 : CoreArithmeticNs22 N a 0 ↔ ∃ l, a = core_arithmetic_eq_lem_118 N l := by
  simp only [CoreArithmeticNs22, sub_zero]

theorem CoreArithmeticNs22.matrix_linear_prop_lem_128 (hN : N ≠ 0) (h : CoreArithmeticNs22 N a' a) :
    ∃ b : CoreArithmeticStruct10 (Fin g) N, CoreArithmeticNs22 1 a' (a + matrixDef_680 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := matrix_linear_exists_lem_924 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298,
    core_arithmetic_eq_zero_lem_986, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem CombinatoricsGraphNs704.matrix_linear_prop_lem_128 (γ : CombinatoricsGraphNs704 (Fin g)) (a : MatrixStruct42 (Fin g)) (hN : N ≠ 0)
    (b : CoreArithmeticStruct10 (Fin g) N) :
    ∃ b' : CoreArithmeticStruct10 (Fin g) N, CoreArithmeticNs22 1 (γ.map (a + matrixDef_680 b'))
      (γ.map a + matrixDef_680 b) := by
  have h : CoreArithmeticNs22 N (γ.map (γ.map.symm (γ.map a + matrixDef_680 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact matrix_linear_prop_lem_1862 _ _
  obtain ⟨b', hb⟩ := ((γ.prop_fld_1958 _ _ _).1 h).matrix_linear_prop_lem_128 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.prop_fld_1958 _ _ _).2 hb.symm⟩

theorem CombinatoricsGraphNs704.matrix_linear_prop_lem_1948 (γ : CombinatoricsGraphNs704 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : CoreArithmeticNs22 M a 0) :
    ∃ b : CoreArithmeticStruct10 (Fin g) M, CoreArithmeticNs22 1 (γ.map (matrixDef_680 b)) a := by
  have h' : CoreArithmeticNs22 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.polynomial_rings_eq_lem_88 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.prop_fld_1958 _ _ _).1 h').matrix_linear_prop_lem_128 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.prop_fld_1958 _ _ _).2 hb.symm⟩

theorem CoreArithmeticNs22.norm_eq_lem_370 (hP : IsMatrixEqPred60) (h : CoreArithmeticNs22 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, CoreArithmeticNs22 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, ComplexAnalyticNs12 Ω → ∀ j,
      matrixSumMatrixDef_26 Ω a' j = η * matrixSumMatrixDef_26 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [core_arithmetic_eq_lem_118, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_step_hyp_61992 j => hm ▸ (hP g Ω h_step_hyp_61992 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, wittSubspaceDef_304, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_deriv_hyp_28 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [wittSubspaceDef_304, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_12668,
        core_arithmetic_eq_lem_18276]
    congr 1
    push_cast
    field_simp

theorem norm_eq_lem_152 (hP : IsMatrixEqPred60) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) {A A' : Option (Fin g) →
    MatrixStruct42 (Fin g)}
    (h : ∀ i, CoreArithmeticNs22 1 (A i) (A' i)) : ‖detMatrixDef Ω A‖ = ‖detMatrixDef Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).norm_eq_lem_370 hP
  have h3 : detMatrixDef Ω A = (∏ i, η i) * detMatrixDef Ω A' := by
    simp only [detMatrixDef, h2 _ Ω h_step_hyp_61992]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_prod_eq_of_matrix_lem_8 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → MatrixStruct42 (Fin g)) :
    (of fun i j => η i * matrixSumMatrixDef_26 Ω (A i) j).det = (∏ i, η i) * detMatrixDef Ω A := by
  exact det_mul_column η _

theorem norm_exists_lem_168 (t : ℝ) : ‖wittSubspaceDef_304 t‖ = 1 := by
  rw [wittSubspaceDef_304, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem CombinatoricsGraphNs850.core_arithmetic_ne_zero_lem_638 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (h : CombinatoricsGraphNs850 N R F)
    (hN : N ≠ 0)
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 (Fin g)) :
      ∃ I : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N, (detMatrixDef Ω fun i =>
      a + matrixDef_680 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_step_hyp_61992
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_step_hyp_61992 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.matrix_linear_prop_lem_128 a hN (I i)
  rw [← norm_eq_lem_152 hP (h.absDef_314 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + matrixDef_680 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.matrix_norm_ne_zero_lem _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem CombinatoricsGraphNs850.core_arithmetic_prop_lem_2978 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (h : CombinatoricsGraphNs850 N R F)
    (hN : N ≠ 0) :
    IsMatrixNeZeroPred2 g N := by
  intro Ω h_step_hyp_61992 a h0
  obtain ⟨I, hI⟩ := h.core_arithmetic_ne_zero_lem_638 hP hA hN h_step_hyp_61992 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => matrix_linear_ne_zero_lem_250 _) hI
    ((det_prod_eq_of_matrix_lem_8 Ω (fun i => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a)) fun i =>
      a + matrixDef_680 (I i)).symm.trans (congrFun h0 I))

theorem core_arithmetic_ne_zero_lem_420 (hP : IsMatrixEqPred60) (hC : IsMatrixExistsPred220) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) :
    ∃ χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M, PolynomialRingsNs452 χ ∧ ∀ c,
      matrixDef_518 Ω (matrixDef_680 (χ c)) ≠ 0 := by
  have key (c : CoreArithmeticStruct10 (Fin g) 2) :
    ∃ b : CoreArithmeticStruct10 (Fin g) M, CoreArithmeticNs22 2 (matrixDef_680 b) (core_arithmetic_eq_lem_118 4 (coreArithmeticDef_2590 c)) ∧
    matrixDef_518 Ω (matrixDef_680 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_step_hyp_61992 (core_arithmetic_eq_lem_118 4 (coreArithmeticDef_2590 c))
    obtain ⟨b, hb⟩ := ((ha.polynomial_rings_eq_lem_88 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((core_arithmetic_iff_lem_168.2 ⟨_, rfl⟩).polynomial_rings_eq_lem_88 hM h₄)).matrix_linear_prop_lem_128 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.norm_eq_lem_370 hP
    refine ⟨b, (hb.symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_step_hyp_61992 a).1, hη Ω h_step_hyp_61992, (hP g Ω h_step_hyp_61992 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 hq
  obtain ⟨c, l', rfl⟩ := matrix_linear_exists_lem_924 two_ne_zero l
  refine ⟨c, (h1 c).trans (CoreArithmeticNs22.symm ⟨l', ?_⟩)⟩
  rw [polynomial_rings_ne_zero_lem_240, add_sub_cancel_left, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, smul_smul]
  norm_num

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : MatrixStruct42 (Fin g)}
  {χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem card_eq_lem_178 (g M : ℕ) : Fintype.card (CoreArithmeticStruct10 (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem card_ne_zero_lem_24 (g : ℕ) : Fintype.card (CoreArithmeticStruct10 (Fin g) 2) = 4 ^ g := by
  rw [card_eq_lem_178, pow_mul]; norm_num

theorem matrix_linear_prop_lem_126 (hM : M ≠ 0) (hN : N ∣ M) (b : CoreArithmeticStruct10 (Fin g) N) :
    CoreArithmeticNs22 M (matrixDef_680 b) 0 := by
  simpa using (matrix_linear_prop_lem_1862 0 b).polynomial_rings_eq_lem_88 hM hN

theorem matrix_linear_eq_lem_9274 {ρ ρ' : MatrixStruct42 (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : CoreArithmeticStruct10 (Fin g) M, ρ (matrixDef_680 b) = ρ' (matrixDef_680 b))
    (h' : ∀ b : CoreArithmeticStruct10 (Fin g) N,
      ρ (a + matrixDef_680 b) = ρ' (a + matrixDef_680 b)) :
      mvpolyPolyAbsDef N M a χ ρ = mvpolyPolyAbsDef N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [mvpolyPolyAbsDef, h, h']

theorem CombinatoricsGraphNs704.CoreArithmeticNs3616.matrix_linear_ne_zero_lem_232 (hP : IsMatrixEqPred60) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h_step_hyp_31450 : ComplexAnalyticNs12 Ω')
    (h : γ.CoreArithmeticNs3616 Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ mvpolyPolyAbsDef N M a χ (matrixSumMatrixDef_26 Ω) = c • mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : MatrixStruct42 (Fin g)) : matrixSumMatrixDef_26 Ω a none = c * γ.absProdMatrixDef Ω' a none := by
    rw [(hP g Ω h_step_hyp_61992 a).1, hT, CombinatoricsGraphNs704.absProdMatrixDef, (hP g Ω' h_step_hyp_31450 _).1, mul_assoc]
  refine ⟨c ^ coreArithmeticDef_1726 g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [mvpolyPolyAbsDef, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [mvpolyPolyAbsDef, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, card_ne_zero_lem_24, coreArithmeticDef_1726, coreArithmeticDef_640]
    ring
  · have h₁ : (of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω'
      (a + matrixDef_680 (I i)) j).det =
        (∏ i, wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a)) * ((∏ i,
          γ.phase (a + matrixDef_680 (I i))) *
          detMatrixDef Ω' fun i => γ.map (a + matrixDef_680 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_prod_eq_of_matrix_lem_8]
      simp only [CombinatoricsGraphNs704.absProdMatrixDef, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + matrixDef_680 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [mvpolyPolyAbsDef, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_prod_eq_of_matrix_lem_8 Ω (fun i =>
      wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a)) fun i => a + matrixDef_680 (I i),
        h₀, coreArithmeticDef_1726, coreArithmeticDef_640]
    simp only [mul_pow, h₂]
    ring

theorem CombinatoricsGraphNs704.matrix_linear_exists_lem_158 (hP : IsMatrixEqPred60) (γ : CombinatoricsGraphNs704 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : CoreArithmeticNs22 M a 0) :
    ∃ (b : CoreArithmeticStruct10 (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, ComplexAnalyticNs12 Ω → ∀ j,
      γ.absProdMatrixDef Ω a j = η * matrixSumMatrixDef_26 Ω (matrixDef_680 b) j := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.prop_fld_1958 _ _ _).2 ha).trans (γ.map_zero.polynomial_rings_eq_lem_88 hM h₂.two_dvd)).matrix_linear_prop_lem_128
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.norm_eq_lem_370 hP
  refine ⟨b, γ.phase (core_arithmetic_eq_lem_118 M l) * η, ?_, fun Ω h_step_hyp_61992 j => by rw [CombinatoricsGraphNs704.absProdMatrixDef, h Ω h_step_hyp_61992, mul_assoc]⟩
  rw [mul_pow, γ.combinatorics_graph_eq_lem_258 M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (matrix_linear_prop_lem_126 hM dvd_rfl b), one_pow]

theorem GaloisFinrankStruct (hP : IsMatrixEqPred60) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : CoreArithmeticNs22 M a 0)
    (χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → CombinatoricsGraphNs704 (Fin g)),
      Fintype.card S ≤ coreArithmeticDef_998 g M ∧ (∀ s, (δ s).CoreArithmeticNs44) ∧ ∀ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 →
        ∃ s, ∀ Ω, ComplexAnalyticNs12 Ω →
        mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) = mvpolyPolyAbsDef N M a χ ((δ s).absProdMatrixDef Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : CoreArithmeticStruct10 (Fin g) M ⊕ CoreArithmeticStruct10 (Fin g) N → MatrixStruct42 (Fin g) :=
    Sum.elim matrixDef_680 fun b => a + matrixDef_680 b
  have hp : ∀ x, CoreArithmeticNs22 M (p x) 0 := by
    rintro (b | b)
    · exact matrix_linear_prop_lem_126 hM dvd_rfl b
    · exact ((matrix_linear_prop_lem_1862 a b).polynomial_rings_eq_lem_88 hM hN).trans ha
  let h_step_hyp_41178 (γ : CombinatoricsGraphNs704 (Fin g)) (κ : CoreArithmeticStruct10 (Fin g) M ⊕ CoreArithmeticStruct10 (Fin g) N →
    CoreArithmeticStruct10 (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, ComplexAnalyticNs12 Ω → ∀ j, γ.absProdMatrixDef Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * matrixSumMatrixDef_26 Ω
      (matrixDef_680 (κ x).1) j
  have hc (γ : CombinatoricsGraphNs704 (Fin g)) : ∃ κ, h_step_hyp_41178 γ κ := by
    choose b η hη h using fun x => γ.matrix_linear_exists_lem_158 hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω h_step_hyp_61992 j => by rw [h x Ω h_step_hyp_61992, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ h_step_hyp_41178 γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_eq_lem_178, card_eq_lem_178,
      Fintype.card_fin, coreArithmeticDef_998]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 ∧ h_step_hyp_41178 γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (x) : γ.absProdMatrixDef Ω (p x) = he.choose.absProdMatrixDef Ω (p x) :=
      funext fun j => (hκ x Ω h_step_hyp_61992 j).trans (he.choose_spec.2 x Ω h_step_hyp_61992 j).symm
    exact ⟨⟨κ, he⟩, fun Ω h_step_hyp_61992 => matrix_linear_eq_lem_9274 (fun b => key Ω h_step_hyp_61992 (.inl b)) fun b =>
      key Ω h_step_hyp_61992 (.inr b)⟩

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
  · have hp : ‖∏ c, γ.absProdMatrixDef Ω (matrixDef_680 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_ne_zero_lem_24, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770
    rw [mvpolyPolyAbsDef, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * coreArithmeticDef_640 g + 1) := by
          gcongr
          exact (artin_galois_le_lem_3434 _ _).trans h_le_hyp_9770
      _ = _ := by rw [coreArithmeticDef_1726, coreArithmeticDef_640]; ring
  · have hd : ‖(of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω
      (a + matrixDef_680 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω
          (a + matrixDef_680 (I i)) j) fun i j => by
          change ‖wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω
            (a + matrixDef_680 (I i)) j‖ ≤ B
          rw [norm_mul, norm_exists_lem_168, one_mul]
          exact artin_galois_le_lem_3434 _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans h_le_hyp_9770
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω (a + matrixDef_680
        (I i)) j).det‖ ≤ T := by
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

theorem CombinatoricsGraphNs850.norm_le_lem_642 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_step_hyp_61992 : Ω ∈ F) (γ : CombinatoricsGraphNs704 (Fin g)) :
      ∃ b : CoreArithmeticStruct10 (Fin g) M, 1 / 2 ≤ ‖γ.absProdMatrixDef Ω (matrixDef_680 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω h_step_hyp_61992
  obtain ⟨b, hb⟩ :=
    γ.matrix_linear_prop_lem_1948 hM h₂ (matrix_linear_prop_lem_126 hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.norm_eq_lem_370 hP
  refine ⟨b, ?_⟩
  rwa [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, γ.matrix_norm_ne_zero_lem, one_mul, hj Ω (h.absDef_314 Ω h_step_hyp_61992), norm_mul, hη, one_mul,
    (hP g Ω (h.absDef_314 Ω h_step_hyp_61992) _).1]

theorem CombinatoricsGraphNs850.norm_le_lem_630 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (h_step_hyp_61992 : Ω ∈ F) : 1 ≤ 2 ^ coreArithmeticDef_1726 g * ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)‖ := by
  obtain ⟨b, hb⟩ := h.norm_le_lem_642 hP hM h₂ hN h_step_hyp_61992 γ
  have h₁ := norm_le_pi_norm (mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)) (.inl b)
  rw [mvpolyPolyAbsDef, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ coreArithmeticDef_1726 g * (1 / 2) ^ coreArithmeticDef_1726 g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end CoreArithmeticNs2522

end
