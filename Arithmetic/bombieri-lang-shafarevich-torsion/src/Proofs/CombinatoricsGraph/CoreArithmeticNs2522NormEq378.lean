import Proofs.MatrixLinear.CoreArithmeticNs2522CardEq178

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

theorem norm_eq_lem_378 (b : MatrixLinearNs1568 (Fin g) N) : CoreArithmeticNs22 N (IsConvexMeasureExistsPred2 b) (0 : V (Fin g)) := by
  simpa using core_arithmetic_iff_lem_706 (0 : V (Fin g)) b

theorem CombinatoricsGraphNs704.norm_eq_lem_10 (γ : CombinatoricsGraphNs704 (Fin g)) (a : V (Fin g)) (j : Option (Fin g)) :
    ‖γ.absProdMatrixDef Ω a j‖ = ‖mvpoly_poly_ideal_eq_zero_lem_10 Ω (γ.map a) j‖ := by
  rw [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, γ.matrix_norm_ne_zero_lem, one_mul]

theorem norm_eq_lem_356 (I : Option (Fin g) → MatrixLinearNs1568 (Fin g) N) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖detMatrixDef Ω fun i => γ.map (a + IsConvexMeasureExistsPred2 (I i))‖) ^ coreArithmeticDef_640 g * ‖γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 b) none‖ := by
  have e : (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef Ω (a + IsConvexMeasureExistsPred2 (I i)) j) =
      of fun i j => (ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.phase (a + IsConvexMeasureExistsPred2 (I i))) * mvpoly_poly_ideal_eq_zero_lem_10 Ω (γ.map (a + IsConvexMeasureExistsPred2 (I i))) j := by
    ext i j
    simp only [of_apply, CombinatoricsGraphNs704.absProdMatrixDef, mul_assoc]
  have p : ‖∏ i, ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.phase (a + IsConvexMeasureExistsPred2 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_exists_lem_202, γ.matrix_norm_ne_zero_lem, one_mul]
  simp only [mvpolyPolyAbsDef]
  rw [e, det_prod_eq_of_matrix_lem_10, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow, Complex.norm_natCast]

theorem CombinatoricsGraphNs704.norm_eq_lem_210 (hP : IsMatrixEqPred60) (γ : CombinatoricsGraphNs704 (Fin g)) (hN : N ≠ 0) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (a : V (Fin g))
    (I : Option (Fin g) → MatrixLinearNs1568 (Fin g) N) : ∃ J : Option (Fin g) → MatrixLinearNs1568 (Fin g) N,
      ‖detMatrixDef Ω fun i => γ.map (a + IsConvexMeasureExistsPred2 (J i))‖ = ‖detMatrixDef Ω fun i => γ.map a + IsConvexMeasureExistsPred2 (I i)‖ := by
  choose J matrix_eq_zero_lem_168 using fun i => γ.convex_measure_eq_zero_lem_962 a hN (I i)
  exact ⟨J, norm_eq_lem_152 hP h_step_hyp_61992 matrix_eq_zero_lem_168⟩

theorem has_deriv_exists_of_diff_lem {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem CombinatoricsGraphNs850.combinatorics_graph_ne_zero_lem_512 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (hC : IsMatrixExistsPred220) (h : CombinatoricsGraphNs850 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) : mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.core_arithmetic_ne_zero_lem_638 hP hA hN₀ h_step_hyp_61992 (γ.map a)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := γ.norm_eq_lem_210 hP hN₀ h_step_hyp_61992 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_step_hyp_61992 0
  obtain ⟨b, hb⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ (hq.polynomial_rings_eq_lem_88 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.norm_eq_lem_52 hP
  intro e
  have e' : ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr (J, b)))‖ = 0 := norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_eq_lem_356, matrix_eq_zero_lem_168, γ.norm_eq_lem_10, hj Ω h_step_hyp_61992, norm_mul, hη, one_mul, (hP g Ω h_step_hyp_61992 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM)) (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem CombinatoricsGraphNs850.norm_le_lem_644 (hP : IsMatrixEqPred60) (hB : IsMatrixNormNeZeroPred) (h : CombinatoricsGraphNs850 N R F) (hR : R ≠ 0) (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : PolynomialRingsNs452 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr‖ ≤ ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_hyp_21066
  set A : ℝ := δ * ((M ^ g * c) ^ coreArithmeticDef_640 g * (1 / 2)) with h_step_hyp_60346
  set K : ℝ := (C * B ^ (Fintype.card (MatrixLinearNs1568 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * coreArithmeticDef_640 g + 1) with h_step_hyp_26958
  have h_lt_hyp_2154 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_ne_zero_hyp_1938 : 0 < A := by positivity
  have hu : 0 < 4 * t - coreArithmeticDef_640 g * s := by
    simp only [coreArithmeticDef_640, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - coreArithmeticDef_640 g * s), fun Ω h_step_hyp_61992 b hb => ?_⟩
  have hS := h.absDef_314 Ω h_step_hyp_61992
  obtain ⟨hW, q, hq, hT⟩ := hd Ω h_step_hyp_61992
  set T := Ω.trace.im
  have core_arithmetic_eq_of_has_deriv_lem : MatrixLinearNs242 (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.val_fld_1818 Ω h_step_hyp_61992 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have artin_galois_le_lem_3434 : ∀ x, ‖γ.absProdMatrixDef Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_eq_lem_10]
    exact hB g R Ω hR core_arithmetic_eq_of_has_deriv_lem _ _
  have low : A * Real.exp (-(coreArithmeticDef_640 g * s) * T) ≤ δ * ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := γ.norm_eq_lem_210 hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.norm_le_lem_642 hP hM h₂ hN h_step_hyp_61992 γ
    have e : A * Real.exp (-(coreArithmeticDef_640 g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ coreArithmeticDef_640 g * (1 / 2)) := by
      rw [show -(coreArithmeticDef_640 g * s) * T = coreArithmeticDef_640 g * (-s * T) by ring, Real.exp_nat_mul, h_step_hyp_60346]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_eq_lem_356, matrix_eq_zero_lem_168]
    gcongr
  have up : ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : CoreArithmeticNs22 4 (γ.map.symm q) 0 := by
      rw [← γ.prop_fld_1958, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.polynomial_rings_eq_lem_88 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.prop_fld_1958, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_eq_lem_10, (hP g Ω hS _).1]
      exact hT _ hc₀
    have IsCombinatoricsGraphLtPred14 : ∏ c ∈ Finset.univ.erase c₀, ‖γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 (χ c)) none‖ ≤ B ^ (Fintype.card (MatrixLinearNs1568 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => artin_galois_le_lem_3434 _
    have all : ‖∏ c, γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 (χ c)) none‖ ≤ C * Real.exp (-t * T) * B ^ (Fintype.card (MatrixLinearNs1568 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small IsCombinatoricsGraphLtPred14 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card (MatrixLinearNs1568 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * coreArithmeticDef_640 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_step_hyp_26958]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [mvpolyPolyAbsDef]
    rw [norm_mul, norm_pow, norm_pow]
    have := artin_galois_le_lem_3434 (IsConvexMeasureExistsPred2 b)
    gcongr
  have key : A * Real.exp ((4 * t - coreArithmeticDef_640 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add, show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - coreArithmeticDef_640 g * s) * T = -(coreArithmeticDef_640 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_ne_zero_hyp_1938]
  have := Real.add_one_le_exp ((4 * t - coreArithmeticDef_640 g * s) * T)
  nlinarith

theorem CombinatoricsGraphNs850.combinatorics_graph_eq_zero_of_has_deriv_lem_2 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M) (h_step_hyp_61992 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (IsConvexMeasureExistsPred82 : Z.IsSymm)
    (sum_ne_zero_of_abs_lem : ∀ᶠ t : ℂ in nhds 0, MatrixLinearNs1282 (Ω + t • Z))
    (diff : ∀ b : MatrixLinearNs1568 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ => CoreArithmeticNs1748 (Ω + t • Z) (IsConvexMeasureExistsPred2 b)) 0)
    (ne : mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef (Ω + t • Z)) (.inr (.inr l)))
      (c * mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, coeff_ne_zero_of_val_lem⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ => γ.absProdMatrixDef (Ω + t • Z) (IsConvexMeasureExistsPred2 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.matrix_linear_exists_lem_158 hP hM h₂ (norm_eq_lem_378 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [sum_ne_zero_of_abs_lem] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := has_deriv_exists_of_diff_lem (c := c) (b₀ := b₀)
    (f := fun (b : MatrixLinearNs1568 (Fin g) M) (t : ℂ) => γ.absProdMatrixDef (Ω + t • Z) (IsConvexMeasureExistsPred2 b) none)
    (w := fun t : ℂ => (M ^ g * (of fun i j => ex (sym (IsConvexMeasureExistsPred2 (I i)) a) * γ.absProdMatrixDef (Ω + t • Z) (a + IsConvexMeasureExistsPred2 (I i)) j).det) ^
      coreArithmeticDef_640 g)
    (fun b => by simpa only [mvpolyPolyAbsDef, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [mvpolyPolyAbsDef, zero_smul, add_zero, Function.comp, Pi.zero_apply] using coeff_ne_zero_of_val_lem)
  refine h.deriv_eq_zero_fld Ω h_step_hyp_61992 c' Z IsConvexMeasureExistsPred82 fun b => ?_
  obtain ⟨b', hb'⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ ((norm_eq_lem_378 b).polynomial_rings_eq_lem_88 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.norm_eq_lem_52 hP
  have hu : γ.phase (IsConvexMeasureExistsPred2 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.matrix_norm_ne_zero_lem, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', MatrixLinearNs1282 Ω' → CoreArithmeticNs1748 Ω' (IsConvexMeasureExistsPred2 b) = (γ.phase (IsConvexMeasureExistsPred2 b') * η)⁻¹ * γ.absProdMatrixDef Ω' (IsConvexMeasureExistsPred2 b') none := fun Ω' h' => by
    rw [CombinatoricsGraphNs704.absProdMatrixDef, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (IsConvexMeasureExistsPred2 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => CoreArithmeticNs1748 (Ω + t • Z) (IsConvexMeasureExistsPred2 b)) (by
      filter_upwards [sum_ne_zero_of_abs_lem] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.absDef_314 Ω h_step_hyp_61992), zero_smul, add_zero]
  ring

end CoreArithmeticNs2522
