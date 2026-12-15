import Proofs.ComplexAnalytic.CombinatoricsGraphNs334AnalyticCoeffSumPart2
import Proofs.ConvexMeasure.CoreArithmeticNs2522CoreArithmeticLe

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open NumberField Height Module CombinatoricsGraphNs334

variable {g N M : ℕ}

theorem abelian_heights_prop_of_log_height_finrank_lem_2 (hP : IsMatrixEqPred60) (hC : IsMatrixExistsPred220) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      ComplexAnalyticNs12 Ω → PolynomialRingsNs452 χ → α ≠ 0 →
        mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (matrixSumMatrixDef_26 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (matrixSumMatrixDef_26 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    LogHeightFinrankStruct6 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_ne_zero_hyp_520, hy⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  obtain ⟨χ, m, n⟩ := core_arithmetic_ne_zero_lem_420 hP hC hM h₄ z.absDef_314
  have mvpolyPolyDef_720 (b) : matrixDef_518 z.Ω (matrixDef_680 b) = κ * z.i (z.y b) := congrFun hy b
  have idealSubmoduleDef (b) : matrixSumMatrixDef_26 z.Ω (matrixDef_680 b) none = κ * z.i (z.y b) :=
    (hP g _ z.absDef_314 _).1.trans (mvpolyPolyDef_720 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [mvpolyPolyDef_720, o, map_zero, mul_zero])
  have CoreArithmeticNs646 : coreArithmeticDef_640 g ≠ 0 := by
    unfold coreArithmeticDef_640
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * coreArithmeticDef_640 g + 1)) (fun x =>
    (w ^ coreArithmeticDef_640 g) x.1 * z.y x.2)
    ((∏ c, matrixDef_518 z.Ω (matrixDef_680 (χ c))) ^ 4 * κ ^ ((g + 2) * coreArithmeticDef_640 g + 1))
      ((M ^ g * μ) ^ coreArithmeticDef_640 g * κ) z.absDef_314 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_ne_zero_hyp_520))
    (funext fun b => by simp [mvpolyPolyAbsDef, idealSubmoduleDef, mvpolyPolyDef_720, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * tangent_2 N z.Ω (core_arithmetic_eq_lem_118 M l) I) ^ coreArithmeticDef_640 g * matrixSumMatrixDef_26 z.Ω
        (matrixDef_680 b) none = _
      simp only [hw, idealSubmoduleDef, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have sumDef_200 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ coreArithmeticDef_640 g) x.1 * z.y x.2) ≤ coreArithmeticDef_640 g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ coreArithmeticDef_640 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using sumDef_200
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ coreArithmeticDef_640 g := Nat.one_le_cast.2 CoreArithmeticNs646.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_eq_lem_744 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => coreArithmeticDef_714 (g x) (M x) (R x) := by
  unfold coreArithmeticDef_714 coreArithmeticDef_998 coreArithmeticDef_2902 coreArithmeticDef_1096 coreArithmeticDef_1726 coreArithmeticDef_640
  fun_prop

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open CombinatoricsGraphNs334

variable {g N M : ℕ} {a : MatrixStruct42 (Fin g)} {χ : CoreArithmeticStruct10 (Fin g) 2 →
    CoreArithmeticStruct10 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem abs_eq_lem_360 (hP : IsMatrixEqPred60) (hE : IsAbsEqPred42) (hM : M ≠ 0) (h₂ : Even M)
    (ha : CoreArithmeticNs22 M a 0) (j : Option (Fin g)) :
      CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.absProdMatrixDef (matrixSumDef M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.matrix_linear_exists_lem_158 hP hM h₂ ha
  refine ((hE g M b j).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem combinatorics_graph_prop_lem_372 (hM : M ≠ 0) {a' : MatrixStruct42 (Fin g)} (ha : CoreArithmeticNs22 M a 0)
    (ha' : CoreArithmeticNs22 M a' 0) :
    IsOfFinOrder (wittSubspaceDef_304 (wittSubspaceDef_82 a' a)) := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 ha
  obtain ⟨l', rfl⟩ := core_arithmetic_iff_lem_168.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [wittSubspaceDef_304, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [wittSubspaceDef_82, core_arithmetic_eq_lem_118, wittSubspaceDef_170, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem abs_eq_lem_1094 (hP : IsMatrixEqPred60) (hE : IsAbsEqPred42) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : CoreArithmeticNs22 M a 0) (i : MatrixStruct38 g N M) :
      CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} (coreArithmeticDef_2902 g)
      fun ξ => mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef (matrixSumDef M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : CoreArithmeticStruct10 (Fin g) n), n ∣ M → CoreArithmeticNs22 M (matrixDef_680 b) 0 :=
    fun b hn => by
    simpa using (matrix_linear_prop_lem_1862 0 b).polynomial_rings_eq_lem_88 hM hn
  have h₀ : ∀ b : CoreArithmeticStruct10 (Fin g) M,
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} (2 * g + 2) fun ξ =>
    γ.absProdMatrixDef (matrixSumDef M ξ) (matrixDef_680 b) none :=
    fun b => by simpa using abs_eq_lem_360 hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      coreArithmeticDef_2902, coreArithmeticDef_1726, coreArithmeticDef_640, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j =>
      wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.absProdMatrixDef (matrixSumDef M ξ) (a + matrixDef_680 (I i)) j)) fun i
        j =>
        (abs_eq_lem_360 hP hE hM h₂ (((matrix_linear_prop_lem_1862 a (I i)).polynomial_rings_eq_lem_88 hM hN).trans
          ha) j).combinatorics_graph_eq_lem_8
          (combinatorics_graph_prop_lem_372 hM ha (hp _ hN))
    refine (((hd.pow (coreArithmeticDef_640 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [mvpolyPolyAbsDef, mul_left_comm (wittSubspaceDef_304 _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef (matrixSumDef M ξ)
          (a + matrixDef_680 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', coreArithmeticDef_2902, coreArithmeticDef_1726, ← he]
      generalize coreArithmeticDef_640 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : MatrixStruct42 (Fin g)}
  {χ : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

theorem combinatorics_graph_prop_lem_224 (b : CoreArithmeticStruct10 (Fin g) N) :
    CoreArithmeticNs22 N (matrixDef_680 b) (0 : MatrixStruct42 (Fin g)) := by
  simpa using matrix_linear_prop_lem_1862 (0 : MatrixStruct42 (Fin g)) b

theorem CombinatoricsGraphNs704.norm_eq_lem_148 (γ : CombinatoricsGraphNs704 (Fin g)) (a : MatrixStruct42 (Fin g))
    (j : Option (Fin g)) :
    ‖γ.absProdMatrixDef Ω a j‖ = ‖matrixSumMatrixDef_26 Ω (γ.map a) j‖ := by
  rw [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, γ.matrix_norm_ne_zero_lem, one_mul]

theorem norm_eq_lem_356 (I : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) (b : CoreArithmeticStruct10 (Fin g) M) :
    ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖detMatrixDef Ω fun i => γ.map (a + matrixDef_680 (I i))‖) ^ coreArithmeticDef_640 g * ‖γ.absProdMatrixDef
        Ω (matrixDef_680 b) none‖ := by
  have e : (of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef Ω
    (a + matrixDef_680 (I i)) j) =
      of fun i j =>
        (wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.phase (a + matrixDef_680
          (I i))) * matrixSumMatrixDef_26 Ω (γ.map (a + matrixDef_680 (I i))) j := by
    ext i j
    simp only [of_apply, CombinatoricsGraphNs704.absProdMatrixDef, mul_assoc]
  have p : ‖∏ i, wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.phase
    (a + matrixDef_680 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_exists_lem_168, γ.matrix_norm_ne_zero_lem, one_mul]
  simp only [mvpolyPolyAbsDef]
  rw [e, det_prod_eq_of_matrix_lem_8, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem CombinatoricsGraphNs704.norm_eq_lem_210 (hP : IsMatrixEqPred60) (γ : CombinatoricsGraphNs704 (Fin g)) (hN : N ≠ 0)
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 (Fin g))
    (I : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N) : ∃ J : Option (Fin g) → CoreArithmeticStruct10 (Fin g) N,
      ‖detMatrixDef Ω fun i => γ.map (a + matrixDef_680 (J i))‖ = ‖detMatrixDef Ω fun i =>
        γ.map a + matrixDef_680 (I i)‖ := by
  choose J matrix_eq_zero_lem_168 using fun i => γ.matrix_linear_prop_lem_128 a hN (I i)
  exact ⟨J, norm_eq_lem_152 hP h_step_hyp_61992 matrix_eq_zero_lem_168⟩

theorem has_deriv_exists_of_diff_lem {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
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

theorem CombinatoricsGraphNs850.combinatorics_graph_ne_zero_lem_512 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (hC : IsMatrixExistsPred220)
    (h : CombinatoricsGraphNs850 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) :
      mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.core_arithmetic_ne_zero_lem_638 hP hA hN₀ h_step_hyp_61992 (γ.map a)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := γ.norm_eq_lem_210 hP hN₀ h_step_hyp_61992 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_step_hyp_61992 0
  obtain ⟨b, hb⟩ := γ.matrix_linear_prop_lem_1948 hM h₂ (hq.polynomial_rings_eq_lem_88 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.norm_eq_lem_370 hP
  intro e
  have e' : ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_eq_lem_356, matrix_eq_zero_lem_168, γ.norm_eq_lem_148, hj Ω h_step_hyp_61992, norm_mul, hη, one_mul,
    (hP g Ω h_step_hyp_61992 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem CombinatoricsGraphNs850.norm_le_lem_644 (hP : IsMatrixEqPred60) (hB : IsMatrixNormNeZeroPred) (h : CombinatoricsGraphNs850 N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : PolynomialRingsNs452 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr‖ ≤ ‖mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_hyp_21066
  set A : ℝ := δ * ((M ^ g * c) ^ coreArithmeticDef_640 g * (1 / 2)) with h_step_hyp_60346
  set K : ℝ := (C * B ^ (Fintype.card (CoreArithmeticStruct10 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * coreArithmeticDef_640 g +
    1) with h_step_hyp_26958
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
    rw [γ.norm_eq_lem_148]
    exact hB g R Ω hR core_arithmetic_eq_of_has_deriv_lem _ _
  have low : A * Real.exp (-(coreArithmeticDef_640 g * s) * T) ≤ δ * ‖mvpolyPolyAbsDef N M a χ
    (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr‖ := by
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
    have small : ‖γ.absProdMatrixDef Ω (matrixDef_680 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_eq_lem_148, (hP g Ω hS _).1]
      exact hT _ hc₀
    have IsCombinatoricsGraphLtPred14 : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.absProdMatrixDef Ω (matrixDef_680 (χ c)) none‖ ≤ B ^ (Fintype.card
      (CoreArithmeticStruct10 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => artin_galois_le_lem_3434 _
    have all : ‖∏ c, γ.absProdMatrixDef Ω (matrixDef_680 (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (CoreArithmeticStruct10 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small IsCombinatoricsGraphLtPred14 (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (CoreArithmeticStruct10 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * coreArithmeticDef_640 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_step_hyp_26958]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [mvpolyPolyAbsDef]
    rw [norm_mul, norm_pow, norm_pow]
    have := artin_galois_le_lem_3434 (matrixDef_680 b)
    gcongr
  have key : A * Real.exp ((4 * t - coreArithmeticDef_640 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - coreArithmeticDef_640 g * s) * T = -(coreArithmeticDef_640 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_ne_zero_hyp_1938]
  have := Real.add_one_le_exp ((4 * t - coreArithmeticDef_640 g * s) * T)
  nlinarith

theorem CombinatoricsGraphNs850.combinatorics_graph_eq_zero_of_has_deriv_lem_2 (hP : IsMatrixEqPred60) (h : CombinatoricsGraphNs850 N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (h_step_hyp_61992 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (IsConvexMeasureExistsPred82 : Z.IsSymm)
    (sum_ne_zero_of_abs_lem : ∀ᶠ t : ℂ in nhds 0, ComplexAnalyticNs12 (Ω + t • Z))
    (diff : ∀ b : CoreArithmeticStruct10 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      matrixDef_518 (Ω + t • Z) (matrixDef_680 b)) 0)
    (ne : mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef (Ω + t • Z)) (.inr (.inr l)))
      (c * mvpolyPolyAbsDef N M a χ (γ.absProdMatrixDef Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, coeff_ne_zero_of_val_lem⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.absProdMatrixDef (Ω + t • Z) (matrixDef_680 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.matrix_linear_exists_lem_158 hP hM h₂ (combinatorics_graph_prop_lem_224 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [sum_ne_zero_of_abs_lem] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := has_deriv_exists_of_diff_lem (c := c) (b₀ := b₀)
    (f := fun (b : CoreArithmeticStruct10 (Fin g) M) (t : ℂ) =>
      γ.absProdMatrixDef (Ω + t • Z) (matrixDef_680 b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 (I i)) a) * γ.absProdMatrixDef
        (Ω + t • Z) (a + matrixDef_680 (I i)) j).det) ^
      coreArithmeticDef_640 g)
    (fun b => by simpa only [mvpolyPolyAbsDef, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [mvpolyPolyAbsDef, zero_smul, add_zero, Function.comp, Pi.zero_apply] using coeff_ne_zero_of_val_lem)
  refine h.deriv_eq_zero_fld Ω h_step_hyp_61992 c' Z IsConvexMeasureExistsPred82 fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.matrix_linear_prop_lem_1948 hM h₂ ((combinatorics_graph_prop_lem_224 b).polynomial_rings_eq_lem_88 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.norm_eq_lem_370 hP
  have hu : γ.phase (matrixDef_680 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.matrix_norm_ne_zero_lem, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', ComplexAnalyticNs12 Ω' →
    matrixDef_518 Ω' (matrixDef_680 b) = (γ.phase (matrixDef_680 b') * η)⁻¹ * γ.absProdMatrixDef Ω'
    (matrixDef_680 b') none := fun Ω' h' => by
    rw [CombinatoricsGraphNs704.absProdMatrixDef, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (matrixDef_680 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => matrixDef_518 (Ω + t • Z) (matrixDef_680 b)) (by
      filter_upwards [sum_ne_zero_of_abs_lem] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.absDef_314 Ω h_step_hyp_61992), zero_smul, add_zero]
  ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open CombinatoricsGraphNs334 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem CombinatoricsGraphNs850.combinatorics_graph_prop_lem_1610 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (hC : IsMatrixExistsPred220)
    (hB : IsMatrixNormNeZeroPred)
    (hE : IsAbsEqPred42) (h : CombinatoricsGraphNs850 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    LogHeightFinrankStruct6 g N M (abelianHeightsDef_44 (coreArithmeticDef_714 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine abelian_heights_prop_of_log_height_finrank_lem_2 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_step_hyp_61992 hχ hα hu hw =>
    ?_
  have ha : CoreArithmeticNs22 M (core_arithmetic_eq_lem_118 M l) 0 := core_arithmetic_iff_lem_168.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := GaloisFinrankStruct hP hM h₂ hN ha χ
  have red : ∀ Ω, ComplexAnalyticNs12 Ω → ∃ s ξ, matrixSumDef M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (matrixSumMatrixDef_26 Ω) = c • mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ
        ((δ s).absProdMatrixDef (matrixSumDef M ξ)) := fun Ω h_step_hyp_61992 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_step_hyp_61992
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_step_hyp_61992 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM (h.absDef_314 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.absDef_314 _ hF) ▸ h₃.matrix_linear_ne_zero_lem_232 hP h_step_hyp_61992 (h.absDef_314 _ hF)⟩
  have back : ∀ s Ω', ComplexAnalyticNs12 Ω' → ∃ Ω, ComplexAnalyticNs12 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ ((δ s).absProdMatrixDef Ω') = c • mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (matrixSumMatrixDef_26 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.matrix_linear_ne_zero_lem_232 (N := N) (a := core_arithmetic_eq_lem_118 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (MatrixStruct38 g N M) S (coreArithmeticDef_714 g M R) :=
    { domain := {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)}
      reduced := {ξ | matrixSumDef M ξ ∈ F}
      value := fun s ξ => mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ ((δ s).absProdMatrixDef (matrixSumDef M ξ))
      pos := by unfold coreArithmeticDef_714; positivity
      card_abs_ne_zero_lem_2 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      card_le_lem_416 := card.trans (by unfold coreArithmeticDef_714; omega)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => h.absDef_314 _ hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      combinatorics_graph_exists_lem_66 := fun s i => (abs_eq_lem_1094 hP hE hM h₂ hN ha i).mono (by
        unfold coreArithmeticDef_714; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.matrix_linear_ne_zero_lem_232 (N := N) (a := core_arithmetic_eq_lem_118 M l) (χ := χ) hP h₁ h₃
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h₃.1
        exact ⟨val_fld_48, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', val_fld_48, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', val_fld_48, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.val_fld_1818 _ hξ).shift hR (B := coreArithmeticDef_714 g M R) (by
          unfold coreArithmeticDef_714; omega) ht
        refine ⟨k.sumDef_8 (by positivity), fun s => (norm_le_lem_976 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.norm_le_lem_630 (a := core_arithmetic_eq_lem_118 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (coreArithmeticDef_1096 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ coreArithmeticDef_1726 g * coreArithmeticDef_1096 g M R ≤ coreArithmeticDef_714 g M R by
          unfold coreArithmeticDef_714; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ coreArithmeticDef_714 g M R := by unfold coreArithmeticDef_714; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_step_hyp_61992
  refine complex_analytic_eq_lem_84 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.absDef_314 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have sum_ne_zero_of_abs_lem : ∀ᶠ t : ℂ in 𝓝 0, ComplexAnalyticNs12 (matrixSumDef M (ξ + t • v)) :=
      line.continuousAt.eventually (cont_abs_eq_lem_4.mem_nhds (by simpa using h.absDef_314 _ hξ))
    refine matrix_linear_ne_zero_lem_468 hM (h.combinatorics_graph_eq_zero_of_has_deriv_lem_2 (a := core_arithmetic_eq_lem_118 M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (matrix_linear_eq_lem_8514 v)
      (by simpa only [matrix_lt_lem_158] using sum_ne_zero_of_abs_lem) (fun b => ?_)
      (h.combinatorics_graph_ne_zero_lem_512 hP hA hC hM h₂ hN (h.absDef_314 _ hξ)) fun j => by
        simp only [← matrix_lt_lem_158]; exact hd j)
    have matrix_linear_eq_lem_6810 := (hE g M b none).choose_spec.1.analytic_coeff_sum_eq_lem cont_abs_eq_lem_4 _ sum_ne_zero_of_abs_lem.self_of_nhds
    refine (matrix_linear_eq_lem_6810.differentiableAt.comp 0 line).congr_of_eventuallyEq (sum_ne_zero_of_abs_lem.mono fun t ht => ?_)
    simp only [← matrix_lt_lem_158, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.norm_le_lem_644 (a := core_arithmetic_eq_lem_118 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, compact_abs_mem_of_matrix_lem hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.combinatorics_graph_ne_zero_lem_512 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem combinatorics_graph_eq_lem_2060 : IsComputableExistsPred72 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := core_arithmetic_le_lem_82
  refine ⟨N, fun g M => abelianHeightsDef_44 (coreArithmeticDef_714 g M (R g)), h₁, computable_eq_lem_1332.comp
    (computable_eq_lem_744 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.core_arithmetic_prop_lem_2978 core_arithmetic_eq_lem_21238 abs_eq_lem_796 h₃, fun M hM hN =>
    hF.combinatorics_graph_prop_lem_1610 core_arithmetic_eq_lem_21238 abs_eq_lem_796 core_arithmetic_eq_lem_9618 core_arithmetic_le_lem_2936 combinatorics_graph_eq_lem_328 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end CoreArithmeticNs2522

end
