import Proofs.MatrixLinear.CombinatoricsGraphNs948MvpolyPoly1138
import Proofs.MatrixLinear.AMatrixLinearEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial Classical
open W (deriv_eq_zero_lem)
open PolynomialRingsNs606 (IsLinearRecurrenceMemPred2 ConvexMeasureCellNs8 CoreArithmeticNs2236)

theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hp hq
    refine ⟨a + b + 1, fun X h => ?_⟩
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_right a b)
    have := pow_le_pow_right₀ (one_le_two.trans h) (Nat.le_add_left b a)
    rw [map_add, pow_succ]
    nlinarith [ha X h, hb X h, pow_nonneg (zero_le_two.trans h) (a + b)]
  | monomial n a =>
    refine ⟨a + n, fun X h => ?_⟩
    rw [Polynomial.aeval_monomial, pow_add]
    exact mul_le_mul_of_nonneg_right ((show (a : ℝ) ≤ 2 ^ a by exact_mod_cast a.lt_two_pow_self.le).trans
      (pow_le_pow_left₀ zero_le_two h a)) (pow_nonneg (zero_le_two.trans h) n)
variable {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {M w k : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {f g h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ}
  {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {x : mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w} {δ : mvpolyPolyDef_1138 D → Derivation ℂ (PolynomialRingsNs1660 D M w) (PolynomialRingsNs1660 D M w)}
theorem finrank_submodule_le_lem_8 (D : PolynomialRingsNs280) : deriv_eq_zero_lem D ≤ D.n := (Nat.div_le_self _ _).trans (Matrix.rank_le_width _)
theorem abs_le_of_sum_lem {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (u : arithmeticAction γ y ∈ D.X) : y ∈ D.X := by
  have mul : ∀ (a b : matrixLinearDef_768 D.n) y, arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := fun a b y => by
    rw [arithmeticAction, arithmeticAction, arithmeticAction, Matrix.mulVec_mulVec]; exact congrArg (Matrix.mulVec · y) (Matrix.map_mul (f := Int.castRingHom ℝ))
  have one : ∀ y : IsPolynomialRingsEqPred490 D.n ℝ, arithmeticAction 1 y = y := fun y => by simp [arithmeticAction]
  have k : ∀ y, arithmeticAction γ y ∈ D.X ↔ y ∈ D.X := by
    clear u
    induction g using Subgroup.closure_induction with
    | mem γ a => exact fun y => ⟨fun u => (a.1.2.ge u).elim fun z e => by
        rw [← one y, ← inv_mul_cancel γ, mul, ← e.2, ← mul, inv_mul_cancel, one]; exact e.1, fun u => a.1.2.le ⟨y, u, rfl⟩⟩
    | one => exact fun y => by rw [one]
    | mul a b _ _ p q => exact fun y => by rw [mul, p, q]
    | inv a _ p => exact fun y => by rw [← p, ← mul, mul_inv_cancel, one]
  exact (k y).1 u
theorem matrix_linear_eq_lem_10554 (m : y ∈ D.X) (r : PolynomialRingsNs1660 D M w) : polynomial_rings_eq_lem_74 r y = matrixLinearDef_252 ⟨y, m⟩ 1 r := dif_pos m
theorem artin_galois_le_lem_1072 (d : abelianHeightsDef_396 s β h x δ) (y : D.X) : matrixLinearDef_252 y 1 ∘ x = s y := funext fun i => (congrFun (d i).1 _).trans (by simp [hat])
theorem witt_subspace_eq_lem_148 (d : abelianHeightsDef_396 s β h x δ) (y : D.X) (P : MvPolynomial (mvpolyPolyDef_1138 D) ℂ) : matrixLinearDef_252 y 1 (aeval x P) = eval (s y) P :=
  (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (artin_galois_le_lem_1072 d y))
theorem artin_galois_eq_lem_10138 (e : Set.EqOn f g D.X) (o : PolynomialRingsNs1684.CoreArithmeticNs28 D f y k) : PolynomialRingsNs1684.CoreArithmeticNs28 D g y k :=
  o.congr' (eventually_mem_nhdsWithin.mono e) Filter.EventuallyEq.rfl
theorem mk (l : ConvexMeasureCellNs8 D Γ M) (m : IsLinearRecurrenceMemPred2 D Γ (w * k) f) : ∃ r ∈ complexAnalyticDef_90 M w Γ k, ∀ y : D.X, matrixLinearDef_252 y 1 r = f y :=
  ⟨⟨_, Algebra.subset_adjoin ⟨k, f, ⟨m.1, fun γ a => m.2 γ (l.2.2.1 a)⟩, rfl⟩⟩, Submodule.subset_span ⟨f, m, rfl⟩,
    fun y => (congrArg (· * f y) (one_pow k)).trans (one_mul _)⟩
theorem matrix_linear_le_lem_4 {Ξ Y 𝔇} (c : CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h) : 0 < w ∧ w ≤ Y ∧ ((𝔇.totalDegree - 1 : ℕ) : ℝ) ≤ Y ∧
    (∀ μ, W.CombinatoricsGraphNs186 Y (𝔇.coeff μ)) ∧ ∀ b ∈ Ξ, eval (s b) 𝔇 ≠ 0 := by
  obtain ⟨r, Δ, z, a, e, -, c⟩ := c.emb
  exact ⟨e.pos.2.2.2.1, (Nat.cast_le.2 ((Nat.le_add_right _ _).trans e.pos.2.2.2.2)).trans a,
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans c.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1⟩

theorem exp_abs_eq_lem (abs_sum_le_of_matrix_det_lem : IsFinrankNcardAbsLePred) (h_step_hyp_16790 : IsSumIffPred12) (matrix_linear_exists_lem_284 : IsCardEqPred4 S) (h_step_hyp_57446 : IsMatrixLinearIffPred16) (h_eq_hyp_2820 : IsMatrixLinearIffPred144 S) (tan : IsHasDerivEventuallyPred4 S) : IsPolynomialRingsEqPred76 S := fun n => by
  obtain ⟨⟨_, h_eq_hyp_2820⟩, _, tan⟩ := And.intro (h_eq_hyp_2820 n) (tan n)
  refine ⟨2 * n, fun D Γ M w Ξ Y s 𝔇 β h deriv_norm_integral_le_lem_2 c h_step_hyp_61210 sub d ⟨m, U, x₀, d', sd, mvpoly_poly_le_of_submodule_lem, polynomial_rings_iff_lem_290⟩ k j => ?_⟩
  obtain ⟨x, δ, dl, combinatoricsGraphDef_88⟩ := matrix_linear_exists_lem_284 D Γ M w Ξ Y s 𝔇 β h c
  obtain ⟨idealSubmoduleDef, IsPolynomialRingsIffPred48⟩ := h_eq_hyp_2820 D Γ M w Ξ Y s 𝔇 β h x δ deriv_norm_integral_le_lem_2 c dl combinatoricsGraphDef_88
  obtain ⟨_, abs_sum_le_of_matrix_det_lem⟩ := abs_sum_le_of_matrix_det_lem (deriv_eq_zero_lem D)
  obtain ⟨-, abelianHeightsDef_260, d1, -, nz⟩ := matrix_linear_le_lem_4 c
  obtain ⟨lv, -, y2, matrixLinearDef_1608, -⟩ := c.core_arithmetic_eq_of_matrix_lem_476
  have polynomial_rings_iff_lem_218 := fun k r => ((h_step_hyp_16790 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have t1 : (1 : ℝ) ≤ k + j + 1 := le_add_of_nonneg_left (by positivity)
  have core_arithmetic_le_lem_1694 : 1 ≤ Y ^ 2 := by nlinarith
  have one : ∀ i, ∃ (ρ : ℕ) (Λ : PolynomialRingsNs1660 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d' i * ((k + j + 1) * Y ^ 2) ^ deriv_eq_zero_lem D ∧ ∀ r ∈ complexAnalyticDef_90 M w Γ k,
      Λ r = 0 → ∀ y ∈ D.submoduleAbsDef (U i) (x₀ i), polynomial_rings_eq_lem_74 (aeval x 𝔇) y ≠ 0 → PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) y j := fun i => by
    by_cases e : ∃ y ∈ D.submoduleAbsDef (U i) (x₀ i), polynomial_rings_eq_lem_74 (aeval x 𝔇) y ≠ 0
    swap
    · exact ⟨0, 0, by rw [Nat.cast_zero]; positivity, fun _ _ _ y a b => absurd ⟨y, a, b⟩ e⟩
    obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := tan D Γ M w Ξ Y s 𝔇 β h x δ deriv_norm_integral_le_lem_2 c dl combinatoricsGraphDef_88 _ _ (mvpoly_poly_le_of_submodule_lem i).1 e
    obtain ⟨𝔭, hp⟩ : ∃ 𝔭 : Ideal (PolynomialRingsNs1660 D M w), ∀ r, r ∈ 𝔭 ↔ ∀ y ∈ D.submoduleAbsDef (U i) (x₀ i), polynomial_rings_eq_lem_74 r y = 0 :=
      ⟨⨅ y : D.submoduleAbsDef (U i) (x₀ i), RingHom.ker (matrixLinearDef_252 ⟨y.1, y.2.1⟩ 1), fun r => Ideal.mem_iInf.trans
        ⟨fun a y b => (matrix_linear_eq_lem_10554 b.1 r).trans (a ⟨y, b⟩), fun a y => (matrix_linear_eq_lem_10554 y.2.1 r).symm.trans (a y y.2)⟩⟩
    obtain ⟨Λ, hΛ⟩ := abs_sum_le_of_matrix_det_lem _ _ x δ 𝔇 _ combinatoricsGraphDef_88 𝔭 J (fun k => d' i * (w * k + 1) ^ D.finrankDef_12 (U i) (x₀ i)) (fun a b l => by dsimp only; gcongr)
      (fun k g a b c l => (hp _).2 (core_arithmetic_eq_lem_9840 k g a (fun y u => ⟨(hp _).1 b y u, fun l v => (hp _).1 (c l v) y u⟩) l))
      (fun k f a => ((mvpoly_poly_le_of_submodule_lem i).2.2 (w * k) (fun l => polynomial_rings_eq_lem_74 (f l)) fun l => (polynomial_rings_iff_lem_218 _ _ (a l)).1).imp fun a b => ⟨b.1, (hp _).2 fun y u => by
        simpa only [matrix_linear_eq_lem_10554 u.1, map_sum, map_smul, smul_eq_mul] using b.2 y u⟩) k j
    refine ⟨_, Λ, ?_, fun r a b y u v => (IsPolynomialRingsIffPred48 r ⟨y, u.1⟩ j).1 ((((matrix_linear_eq_lem_7804 _).choose_spec _ _ x δ 𝔇 _ combinatoricsGraphDef_88).2.2.2 _ _ _ idealSubmoduleDef _ k j r a).2
      (matrix_linear_eq_lem_10554 u.1 _ ▸ v) fun l e => (matrix_linear_eq_lem_10554 u.1 _).symm.trans ((hp _).1 (hΛ r a b l e) y u))⟩
    generalize 𝔇.totalDegree - 1 = e at d1
    have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := k.cast_nonneg
    have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
    have a1 : (j : ℝ) ≤ (k + j + 1) * Y ^ 2 := by nlinarith
    have a2 : (w : ℝ) * (k + j * e) + 1 ≤ (k + j + 1) * Y ^ 2 := by
      nlinarith [mul_le_mul abelianHeightsDef_260 (show (k : ℝ) + j * e ≤ (k + j) * Y by nlinarith) (by positivity) (by linarith)]
    push_cast
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le t1 core_arithmetic_le_lem_1694) mvpolyPolyDef_950)) (by positivity)
    rw [pow_add]; gcongr
  choose ρ Λ l1 sqrtNormIntegralDef using one
  refine ⟨∑ i, ρ i, .pi fun t => .proj (finSigmaFinEquiv.symm t).2 ∘ₗ Λ (finSigmaFinEquiv.symm t).1, ?_, fun r a z b hb => ?_⟩
  · rw [Nat.cast_sum]
    refine (Finset.sum_le_sum fun i _ => l1 i).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, mul_pow, ← mul_assoc, pow_mul]
    have := (finrank_submodule_le_lem_8 D).trans deriv_norm_integral_le_lem_2
    gcongr
  obtain ⟨i, γ, g, y, u, rfl⟩ := polynomial_rings_iff_lem_290 b hb
  refine ((h_step_hyp_57446 D).2.2 Γ lv.2.2.2 _ _ (polynomial_rings_iff_lem_218 _ _ a).1 γ g y u.1 j).2 (sqrtNormIntegralDef i r a (funext fun t => ?_) y u fun e => nz _ (sub hb) ?_)
  · exact (finSigmaFinEquiv.symm.surjective.forall (p := fun u => Λ u.1 r u.2 = 0)).2 (congrFun z) ⟨i, t⟩
  · rw [← witt_subspace_eq_lem_148 dl ⟨_, matrixLinearDef_1608 (sub hb)⟩, ← matrix_linear_eq_lem_10554, (polynomial_rings_iff_lem_218 _ _ (matrix_linear_mem_lem_1930 combinatoricsGraphDef_88 combinatoricsGraphDef_88.mvpoly_poly_det_exists_lem_2.1)).1.2 γ g y u.1, e, mul_zero]

set_option maxHeartbeats 1000000 in
theorem convex_measure_eq_lem_30 : IsMatrixLinearEqPred1244 S := fun _ bij_eq_lem_46 core_arithmetic_eq_lem_12410 sum_prod_eq_lem_184 matrix_linear_mem_lem_244 h_step_hyp_45028 h_step_hyp_16790 matrix_linear_exists_lem_284 h_step_hyp_57446 h_eq_hyp_2820 tac_step_34 span abs core_arithmetic_eq_lem_18432 n => by
  choose c₂ core_arithmetic_eq_lem_12410 using core_arithmetic_eq_lem_12410
  obtain ⟨C₂, hC⟩ := ((Set.finite_le_nat n).image c₂).bddAbove
  obtain ⟨⟨_, h_eq_hyp_2820⟩, ⟨c₁, tac_step_34⟩, ⟨_, span⟩, ⟨c₃, abs⟩, c₄, core_arithmetic_eq_lem_18432⟩ := And.intro (h_eq_hyp_2820 n) (And.intro (tac_step_34 n) (And.intro (span n)
    (And.intro (abs n) (core_arithmetic_eq_lem_18432 n))))
  obtain ⟨c, hc⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 ((2 * (2 * .X + 2 * .X ^ c₁ + n ^ 2 * .X) ^ C₂ + 2 + (.X + 1) * .X) + .X * (.X * (2 * .X ^ c₄)) ^ n * .X ^ c₃ +
    .X * ((n + 1) * (.X ^ c₁ * .X ^ n ^ 2)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  refine ⟨c, fun D Γ M w Ξ Y s 𝔇 β h deriv_norm_integral_le_lem_2 ch h_step_hyp_61210 sub h_step_hyp_51016 d Z R m k₀ hp matrixLinearDef_184 lt => ?_⟩
  obtain ⟨x, δ, dl, combinatoricsGraphDef_88⟩ := matrix_linear_exists_lem_284 D Γ M w Ξ Y s 𝔇 β h ch
  obtain ⟨idealSubmoduleDef, IsPolynomialRingsIffPred48⟩ := h_eq_hyp_2820 D Γ M w Ξ Y s 𝔇 β h x δ deriv_norm_integral_le_lem_2 ch dl combinatoricsGraphDef_88
  obtain ⟨Δ, h_step_hyp_33834, cl⟩ := tac_step_34 D Γ M w Ξ Y s 𝔇 β h x δ deriv_norm_integral_le_lem_2 ch dl combinatoricsGraphDef_88
  obtain ⟨q, q0, span⟩ := span D Γ M w Ξ Y s 𝔇 β h x δ deriv_norm_integral_le_lem_2 ch dl combinatoricsGraphDef_88
  replace abs := abs D Γ M w Ξ Y s 𝔇 β h deriv_norm_integral_le_lem_2 ch h_step_hyp_61210 sub d matrixLinearDef_184
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260, d1, hz, nz⟩ := matrix_linear_le_lem_4 ch
  obtain ⟨lv, MvpolyPolyCardStruct14, y2, matrixLinearDef_1608, al⟩ := ch.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨x', δ', h_step_hyp_33640, h_step_hyp_22916⟩ := matrix_linear_exists_lem_284 D _ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.polynomial_rings_eq_lem_2490, ⟨lv.1, lv.2.1, lv.2.2.1.trans lv.2.2.2, le_rfl⟩, MvpolyPolyCardStruct14, y2, matrixLinearDef_1608, al⟩
  obtain rfl : x = x' := funext fun i => Subtype.ext ((dl i).1.trans (h_step_hyp_33640 i).1.symm)
  generalize 𝔇.totalDegree - 1 = e at d1 combinatoricsGraphDef_88
  have polynomial_rings_iff_lem_218 := fun k r => ((h_step_hyp_16790 D M w).2.2.2.2 Γ lv.2.2.2 k r).1
  have en := (finrank_submodule_le_lem_8 D).trans deriv_norm_integral_le_lem_2
  have sumDef_200 : 0 ≤ Y := by linarith
  have core_arithmetic_le_lem_1694 : 1 ≤ Y := by linarith
  have MatrixLinearNs328 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 lv.1
  have h_exists_hyp_376 : ∀ b : D.X, b.1 ∈ Ξ → matrixLinearDef_252 b 1 (aeval x 𝔇) ≠ 0 := fun b a => witt_subspace_eq_lem_148 dl b 𝔇 ▸ nz _ a
  obtain ⟨Y₁, hY⟩ : ∃ Y₁, Y₁ = 2 * Y + 2 * Y ^ c₁ + n ^ 2 * Y := ⟨_, rfl⟩
  have MatrixLinearNs1718 : Y ≤ Y₁ := by rw [hY, two_mul, add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨m', φ, κ, N, C, K, op⟩ := core_arithmetic_eq_lem_12410 (deriv_eq_zero_lem D) _ _ x δ 𝔇 e combinatoricsGraphDef_88 Δ _ Y₁ cl (fun μ => ⟨(hz μ).1, fun τ => ((hz μ).2 τ).trans
    (Real.exp_le_exp.2 MatrixLinearNs1718)⟩) (by
      have : Real.log (Δ * M ^ D.n ^ 2 : ℕ) ≤ Δ + n ^ 2 * Y := by
        obtain rfl | z := eq_or_ne Δ 0
        · simp; positivity
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (Nat.cast_ne_zero.2 z) (by positivity), Real.log_pow, Nat.cast_pow]
        exact add_le_add (Real.log_le_self Δ.cast_nonneg) (mul_le_mul (by gcongr) MvpolyPolyCardStruct14 (Real.log_nonneg MatrixLinearNs328) (by positivity))
      linarith)
  have PolynomialRingsNs244 : Y₁ ^ c₂ (deriv_eq_zero_lem D) ≤ Y₁ ^ C₂ := pow_le_pow_right₀ (core_arithmetic_le_lem_1694.trans MatrixLinearNs1718) (hC ⟨_, en, rfl⟩)
  have P0 : 0 ≤ Y₁ ^ c₂ (deriv_eq_zero_lem D) := pow_nonneg (sumDef_200.trans MatrixLinearNs1718) _
  generalize Y₁ ^ c₂ (deriv_eq_zero_lem D) = P at op P0 PolynomialRingsNs244
  have mvpoly_poly_eq_lem_1986 : 2 * P + 2 + (Y + 1) * Y ≤ Y ^ c := by
    refine le_trans ?_ (hc Y y2)
    rw [← hY, add_assoc (_ + _ + _)]
    exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  obtain ⟨𝒯, h_step_hyp_14498⟩ : ∃ 𝒯 : Finset (Finset (IsPolynomialRingsEqPred490 D.n ℝ)), ∀ T, T ∈ 𝒯 ↔ T ⊆ h_step_hyp_51016 ∧ ∃ h_step_hyp_16826 : Finset _, R ≤ h_step_hyp_16826.card ∧ CoreArithmeticNs2236 D Γ Z h_step_hyp_16826 ∧
      ∀ b ∈ h_step_hyp_16826, ∃ γ ∈ Γ, ∃ a ∈ T, a ∈ D.X ∧ b = arithmeticAction γ a :=
    ⟨h_step_hyp_51016.powerset.filter _, fun T => Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)⟩
  obtain ⟨C', sum_prod_eq_lem_184⟩ := (sum_prod_eq_lem_184 (deriv_eq_zero_lem D)).choose_spec _ _ x δ 𝔇 e combinatoricsGraphDef_88 m' φ κ N P C K _ _ _ (h_step_hyp_61210.subtype (· ∈ D.X)) Y 𝒯.card op idealSubmoduleDef P0 sumDef_200
    fun b a => ⟨h_exists_hyp_376 b (sub (Finset.mem_subtype.1 a)), artin_galois_le_lem_1072 dl b ▸ hp _ (Finset.mem_subtype.1 a)⟩
  obtain ⟨C'', matrix_linear_mem_lem_244⟩ := (matrix_linear_mem_lem_244 (deriv_eq_zero_lem D)).choose_spec _ _ x δ 𝔇 e combinatoricsGraphDef_88 Ξ.card
  obtain ⟨t, ht⟩ := exists_nat_ge (C'' + C')
  obtain ⟨j₀, hj⟩ : ∃ j₀, j₀ = q * (t + k₀ + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (Z + 2) ^ c₄ * j₀ := ⟨_, rfl⟩
  have mvpolyPolyDef_950 : t + k₀ + 1 ≤ j₀ := hj ▸ Nat.le_mul_of_pos_left _ q0
  have core_arithmetic_eq_lem_9840 : j₀ ≤ k := hk ▸ Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨ρ, Λ, h_step_hyp_18308, hΛ⟩ := abs k (m * k)
  have card_le_of_mvpoly_poly_lem_20 : (m + 1 + 1) * ρ < R * j₀ ^ deriv_eq_zero_lem D := by
    have core_arithmetic_eq_lem_20322 : 2 ≤ Y + Z + m := by linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have wittMvpolyPolyDef_84 : Y ≤ Y + Z + m ∧ (m + 1 + 1 : ℝ) ≤ Y + Z + m ∧ (Z + 2 : ℝ) ≤ Y + Z + m := by
      refine ⟨?_, ?_, ?_⟩ <;> linarith [(Z.cast_nonneg : (0 : ℝ) ≤ Z), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have u4 := hc _ core_arithmetic_eq_lem_20322
    generalize Y + Z + m = U at core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 lt
    have u0 : 0 < U := by linarith
    have linear_recurrence_eq_lem_486 : (k + (m * k : ℕ) + 1 : ℝ) ≤ U * (2 * U ^ c₄) * j₀ :=
      calc _ ≤ (m + 1 + 1) * (k : ℝ) := by push_cast; linarith [(Nat.one_le_cast.2 (by omega) : (1 : ℝ) ≤ k)]
        _ = (m + 1 + 1) * (2 * (Z + 2) ^ c₄) * (j₀ : ℝ) := by rw [hk]; push_cast; ring
        _ ≤ _ := by gcongr; exacts [wittMvpolyPolyDef_84.2.1, wittMvpolyPolyDef_84.2.2]
    have linear_recurrence_eq_lem_500 : (U * (2 * U ^ c₄)) ^ deriv_eq_zero_lem D ≤ (U * (2 * U ^ c₄)) ^ n := pow_le_pow_right₀ (by
      nlinarith [one_le_pow₀ (show 1 ≤ U by linarith) (n := c₄)]) en
    have ideal_zmod_eventually_lem : (0 : ℝ) < j₀ := Nat.cast_pos.2 (by omega)
    refine Nat.cast_lt (α := ℝ).1 ?_
    push_cast
    calc _ ≤ U * (d * (U * (2 * U ^ c₄) * j₀) ^ deriv_eq_zero_lem D * U ^ c₃) := mul_le_mul wittMvpolyPolyDef_84.2.1 (h_step_hyp_18308.trans (by gcongr; exact wittMvpolyPolyDef_84.1))
          ρ.cast_nonneg u0.le
      _ = d * (U * (U * (2 * U ^ c₄)) ^ deriv_eq_zero_lem D * U ^ c₃) * j₀ ^ deriv_eq_zero_lem D := by ring
      _ ≤ d * U ^ c * j₀ ^ deriv_eq_zero_lem D := by
        gcongr
        exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (by gcongr)) (by positivity)) u4
      _ < _ := by gcongr
  obtain ⟨E, hE⟩ : ∃ E : Finset (IsPolynomialRingsEqPred490 D.n ℝ) → Submodule ℂ (PolynomialRingsNs1660 D M w), ∀ T r, r ∈ E T ↔ ∀ b : D.X, b.1 ∈ T → r ∈ CoreArithmeticNs1678 b (w * k) :=
    ⟨fun T => ⨅ (b : D.X) (_ : b.1 ∈ T), (CoreArithmeticNs1678 b (w * k)).restrictScalars ℂ, fun T r => by simp [Submodule.mem_iInf]⟩
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := sum_prod_eq_lem_184 k (m * k) (m + 1) ρ Λ (fun i => E (𝒯.equivFin.symm i)) m.succ_pos
    (span k (hk ▸ (hj ▸ dvd_mul_right q _).mul_left _)) (fun r a z b u => (IsPolynomialRingsIffPred48 r b _).2 (hΛ r a z _ (Finset.mem_subtype.1 u))) fun i => by
      obtain ⟨-, h_step_hyp_16826, a1, a2, a3⟩ := (h_step_hyp_14498 _).1 (𝒯.equivFin.symm i).2
      obtain ⟨f, p1, p2⟩ := core_arithmetic_eq_lem_18432 D Γ M Z h_step_hyp_16826 deriv_norm_integral_le_lem_2 lv a2 j₀ (w * k) (le_trans (by
        rw [hk, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_left k polynomial_rings_lt_lem_158))
      choose r r1 r2 using fun i => mk lv (p1 i)
      have li : LinearIndependent ℂ ((E (𝒯.equivFin.symm i)).mkQ ∘ r) := Fintype.linearIndependent_iff.2 fun a z =>
        congrFun (p2 a fun b hb => by
          obtain ⟨γ, g, b, u, v, rfl⟩ := a3 b hb
          have m := sum_mem fun i (_ : i ∈ Finset.univ) => (complexAnalyticDef_90 M w Γ k).smul_mem (a i) (r1 i)
          refine artin_galois_eq_lem_10138 (fun y u => ?_) (((h_step_hyp_57446 D).2.2 Γ lv.2.2.2 _ _ (polynomial_rings_iff_lem_218 _ _ m).1 γ g b v _).2 ((IsPolynomialRingsIffPred48 _ ⟨b, v⟩ _).1
            ((hE _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (.trans ?_ z)) _ u)))
          · simp only [matrix_linear_eq_lem_10554 u, map_sum, map_smul, smul_eq_mul, r2]
          · exact (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _))
      have le := Nat.succ_le_of_lt (card_le_of_mvpoly_poly_lem_20.trans_le (Nat.mul_le_mul_right _ a1))
      refine ⟨r ∘ Fin.castLE le, fun i => r1 _, fun a z => funext (Fintype.linearIndependent_iff.1
        (li.comp _ (Fin.castLE_injective le)) a (.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 z)))⟩
      exact ((map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)).symm
  refine ⟨k, by omega, polynomial_rings_eq_lem_74 F, (polynomial_rings_iff_lem_218 _ _ f1.1).1, fun b a => (IsPolynomialRingsIffPred48 F ⟨b, matrixLinearDef_1608 (sub a)⟩ _).1 (f2 _ (Finset.mem_subtype.2 a)),
    fun h_step_hyp_16826 a1 a2 a3 => ?_, fun j T a1 a2 => ?_, fun ⟨y, u, v⟩ => ?_⟩
  · by_contra! o
    have matrixLinearDef_962 : ∀ γ ∈ Γ, ∀ a, arithmeticAction γ a ∈ D.X → a ∈ D.X := fun γ g a u => abs_le_of_sum_lem (lv.2.2.2 g) u
    refine (𝒯.equivFin.symm.surjective.forall (p := fun T => F ∉ E T)).2 linear_recurrence_eq_lem_228 ⟨h_step_hyp_51016.filter fun a => ∃ γ ∈ Γ, arithmeticAction γ a ∈ h_step_hyp_16826, (h_step_hyp_14498 _).2 ⟨Finset.filter_subset _ _,
      h_step_hyp_16826, a2, a3, fun b hb => ?_⟩⟩ ((hE _ _).2 fun b hb => ?_)
    · obtain ⟨γ, g, a, u, rfl⟩ := a1 hb
      exact ⟨γ, g, a, Finset.mem_filter.2 ⟨u, γ, g, hb⟩, matrixLinearDef_962 γ g a (a3 _ hb).1, rfl⟩
    · obtain ⟨γ, g, u⟩ := (Finset.mem_filter.1 hb).2
      exact (IsPolynomialRingsIffPred48 F b _).2 (((h_step_hyp_57446 D).2.2 Γ lv.2.2.2 _ _ (polynomial_rings_iff_lem_218 _ _ f1.1).1 γ g b b.2 _).1 (o _ u))
  · obtain ⟨G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := matrix_linear_mem_lem_244 _ _ _ (T.subtype (· ∈ D.X)) N P _ k F j idealSubmoduleDef ((Finset.card_subtype _ _).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card a1))) op.pos.1 P0 f1 fun b a =>
        ⟨h_exists_hyp_376 b (a1 (Finset.mem_subtype.1 a)), mt (IsPolynomialRingsIffPred48 F b j).1 (a2 _ (Finset.mem_subtype.1 a))⟩
    have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := k.cast_nonneg
    have ideal_zmod_eventually_lem : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ⟨_, polynomial_rings_eq_lem_74 G, by push_cast; nlinarith, (polynomial_rings_iff_lem_218 _ _ g1).1, ((bij_eq_lem_46 (deriv_eq_zero_lem D)).choose_spec _ _ x δ 𝔇 e combinatoricsGraphDef_88).1 _ _ G g2 (fun τ χ a =>
      (coreArithmeticDef_2204 τ χ a).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))) _ _ _ _ fun y u =>
      ⟨matrixLinearDef_252 ⟨y, u⟩ 1, (matrix_linear_eq_lem_10554 u G).symm, artin_galois_le_lem_1072 dl _⟩, fun b a => matrix_linear_eq_lem_10554 (matrixLinearDef_1608 (a1 a)) G ▸ artin_galois_eq_lem_10278 _ (Finset.mem_subtype.2 a),
      fun y u i o => (IsPolynomialRingsIffPred48 G ⟨y, u⟩ i).1 (artin_galois_eq_lem_1364 _ i ((IsPolynomialRingsIffPred48 F ⟨y, u⟩ _).2 o))⟩
    rw [show ((k : ℝ) + (m * k : ℕ)) * (P + (e + 1) * Y) / (m + 1 : ℕ) = k * (P + (e + 1) * Y) by push_cast; field_simp; ring]
    have idealDef_134 : (t : ℝ) ≤ k := Nat.cast_le.2 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (add_nonneg linear_recurrence_eq_lem_476 ideal_zmod_eventually_lem), mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d1 sumDef_200) linear_recurrence_eq_lem_476,
      mul_nonneg ideal_zmod_eventually_lem P0, mul_nonneg ideal_zmod_eventually_lem (mul_nonneg sumDef_200 sumDef_200), mul_nonneg ideal_zmod_eventually_lem sumDef_200]
  obtain ⟨j, a1, Ψ, a2, a3, polynomial_rings_le_lem_1128⟩ := (h_step_hyp_45028 (deriv_eq_zero_lem D)).choose_spec _ _ x δ 𝔇 e combinatoricsGraphDef_88 _ _ _
    ((Ξ.filter (PolynomialRingsNs1684.CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 F) · k)).subtype (· ∈ D.X)) _ k F f1.1 idealSubmoduleDef cl.1 (by omega) (fun z => v (by rw [matrix_linear_eq_lem_10554 u, z, map_zero]))
    fun b a => (Finset.mem_filter.1 (Finset.mem_subtype.1 a)).imp (h_exists_hyp_376 b) (IsPolynomialRingsIffPred48 F b k).2
  obtain ⟨g1, g2⟩ := ((h_step_hyp_16790 D M w).2.2.2.2 _ le_rfl j _).1 (matrix_linear_mem_lem_1930 h_step_hyp_22916 a3)
  refine ⟨w * j, _, ?_, g1, by_contra fun z => a2 (mvpoly_poly_val_le_lem combinatoricsGraphDef_88 (Subtype.ext (g2.trans (funext fun p => ?_)) |>.trans (map_zero _).symm)),
    fun b a o => (matrix_linear_eq_lem_10554 (matrixLinearDef_1608 a) _).trans (polynomial_rings_le_lem_1128 _ (Finset.mem_subtype.2 (Finset.mem_filter.2 ⟨a, o⟩)))⟩
  · have v1 : Y ≤ Y * M := le_mul_of_one_le_right sumDef_200 MatrixLinearNs328
    have v2 : M ≤ Y * M := le_mul_of_one_le_left (by linarith) core_arithmetic_le_lem_1694
    refine le_trans (le_add_of_nonneg_of_le (by positivity) ?_) (hc _ (y2.trans v1))
    push_cast
    refine mul_le_mul (abelianHeightsDef_260.trans v1) ((Nat.cast_le.2 a1).trans ?_) j.cast_nonneg (by positivity)
    push_cast
    exact mul_le_mul (by gcongr) (mul_le_mul (h_step_hyp_33834.trans (by gcongr)) ((pow_le_pow_left₀ (by positivity) v2 _).trans
      (pow_le_pow_right₀ (core_arithmetic_le_lem_1694.trans v1) (by gcongr))) (by positivity) (by positivity)) (by positivity) (by positivity)
  · exact mul_eq_zero_of_right _ (not_not.1 fun a => z ⟨_, p.1.2, a⟩)

end PureShimura.CombinatoricsGraphNs948.A
