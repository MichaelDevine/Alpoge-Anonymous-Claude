import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1810Part2
import Proofs.MatrixLinear.CoreArithmeticNs2522CoreArithmeticFinite

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} {T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42
    (Fin g)} {Λ : AddSubgroup (MatrixStruct42 (Fin g))}

private theorem diff_prop_lem_12 (h : ComplexAnalyticNs12 Ω) (N : ℕ) :
    Differentiable ℂ (matrixDef_642 N Ω) :=
  differentiableOn_univ.1 (analytic_eq_of_diff_on_diff_lem_4 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem matrix_linear_eq_lem_13410 (t x y : ℂ) (m : ℕ) :
    wittSubspaceDef_304 t * x * (wittSubspaceDef_304 t * y) ^ m = wittSubspaceDef_304 ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, matrix_linear_eq_lem_13108, one_mul, wittSubspaceDef_304, wittSubspaceDef_304, ← Complex.exp_nat_mul,
    mul_left_comm (m : ℂ)]
  ring

private theorem sum_eq_lem_124 (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ∃ m : ℕ, ∀ b b', ∃ u : CoreArithmeticStruct10 (Fin g) N → ℂ,
    ∀ z, matrixDef_642 2 Ω z b * matrixDef_642 2 Ω z b' ^ m = ∑ i,
      u i * matrixDef_642 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : combinatoricsGraphDef_348 2 Ω a b * combinatoricsGraphDef_348 2 Ω a b' ^ m =
      wittSubspaceDef_304 (N ^ 2 * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) * (matrixDef_642 2 Ω
        (matrixDef_640 Ω a) b * matrixDef_642 2 Ω (matrixDef_640 Ω a) b' ^ m) := by
    simp only [h.complex_analytic_eq_lem_366, Pi.smul_apply, smul_eq_mul,
      matrix_linear_eq_lem_13410]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => matrixDef_642 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((diff_prop_lem_12 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ :=
    h.sum_eq_lem_942 (F := fun x =>
    combinatoricsGraphDef_348 2 Ω ((N : ℝ)⁻¹ • x) b * combinatoricsGraphDef_348 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, matrix_linear_eq_lem_10492, Prod.smul_fst, matrix_linear_eq_lem_13950, smul_dotProduct,
        dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [complex_analytic_prop_lem_48, smul_add, inv_smul_smul₀ N₁,
        h.complex_analytic_eq_lem_894 even_two, Pi.smul_apply, smul_eq_mul, matrix_linear_eq_lem_13410]
      rw [← mul_assoc, ← matrix_linear_eq_lem_13108, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm,
        core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_12668,
        core_arithmetic_eq_zero_lem_1002]
      convert one_mul _
      convert matrix_linear_ne_zero_lem_794
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg _ (congrFun (h.complex_analytic_eq_lem_366 N a) i)).trans
      (mul_left_comm _ _ _)

theorem matrix_linear_prop_lem_956 (h : ComplexAnalyticNs12 Ω) (hN : Even N) (N₀ : N ≠ 0) :
    ComplexAnalyticNs28 (matrixDef_642 N Ω) (matrixMatrixDef_12 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have e : ∀ a,
    matrixDef_642 N Ω (P a) = wittSubspaceDef_304
    (-((N : ℂ) ^ 2 * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a))) • combinatoricsGraphDef_348 N Ω a := fun a => by
    rw [h.complex_analytic_eq_lem_366, smul_smul, ← matrix_linear_eq_lem_13108, neg_add_cancel,
      matrix_linear_ne_zero_lem_794, one_smul, hP]
  have ne : ∀ z, matrixDef_642 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (matrix_linear_ne_zero_lem_250 _) (h.complex_analytic_ne_zero_lem_2 hN N₀ a)
  obtain ⟨m, hm⟩ := sum_eq_lem_124 h hN N₀
  refine ⟨diff_prop_lem_12 h N, ne, fun z t κ k => ?_, fun z w =>
    ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (combinatorics_graph_prop_lem_1326 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((combinatorics_graph_prop_lem_1326 h).ne_zero z)
    have b₁ : matrixDef_642 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.complex_analytic_eq_zero_of_deriv_lem_2 (z := z)
      (c := κ - m * matrixDef_642 2 Ω z b' ^ (m - 1) * fderiv ℂ
      (matrixDef_642 2 Ω) z t b' / matrixDef_642 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem (diff_prop_lem_12 h 2) z 0
      t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem (diff_prop_lem_12 h N) z 0 t)
        i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ,
      ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((combinatorics_graph_prop_lem_1326 h).ne_zero w)
    have key (b) :
      matrixDef_642 2 Ω z b * matrixDef_642 2 Ω z b' ^ m = κ *
      (matrixDef_642 2 Ω w b * matrixDef_642 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : matrixDef_642 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((combinatorics_graph_prop_lem_1326 h).fibre z w).1
      ⟨κ * matrixDef_642 2 Ω w b' ^ m / matrixDef_642 2 Ω z b' ^ m, funext fun b =>
      ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := abelian_heights_iff_of_matrix_lem.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.complex_analytic_eq_lem_894 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (matrix_linear_ne_zero_lem_250 _)]⟩

theorem MatrixLinearNs2426.matrix_linear_ne_zero_lem_524 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N)
    (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • wittSubspaceDef_170 l) = wittSubspaceDef_170 l') : ∃ f L, ComplexAnalyticNs28 f L ∧
      (∀ a, matrixDef_640 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • wittSubspaceDef_170 l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧
        f (matrixDef_640 Ω' a) = κ • core_arithmetic_nonempty_lem N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  obtain ⟨Q, hQ⟩ := h.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨A, hA⟩ := h.linear
  have E := matrix_linear_prop_lem_956 h_step_hyp_61992 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (matrixDef_640 Ω' a) = matrixDef_640 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [matrix_linear_eq_lem_10492, hA]
    simp [B]
  have mem (a) : B (matrixDef_640 Ω' a) ∈ matrixMatrixDef_12 Ω ↔ ∃ l, T a = (N : ℝ) • wittSubspaceDef_170 l := by
    rw [hB, abelian_heights_iff_of_matrix_lem, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨matrixDef_642 N Ω ∘ B, (matrixMatrixDef_12 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩,
        mem,
    fun a => ⟨(wittSubspaceDef_304 ((N : ℂ) ^ 2 * (matrixDef_856 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ matrixDef_640 Ω
      ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (matrix_linear_ne_zero_lem_250 _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.deriv_eq_zero_fld _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [wittSubspaceDef_82, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))),
      ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [wittSubspaceDef_170]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _),
      ← h_step_hyp_61992.complex_analytic_eq_lem_366]
    funext b
    rw [witt_subspace_eq_lem_3402 h_step_hyp_61992, combinatoricsGraphDef_348, smul_inv_smul₀ N₁]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)} {T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42
    (Fin g)}

noncomputable def IsMatrixLinearIffPred32 (T : MatrixStruct42 (Fin c) →ₗ[ℝ] MatrixStruct42 (Fin g)) :
    AddSubgroup (MatrixStruct42 (Fin c)) :=
  (coreArithmeticDef_724 g).comap T.toAddMonoidHom

theorem matrix_linear_iff_lem_1070 {a : MatrixStruct42 (Fin c)} :
    a ∈ IsMatrixLinearIffPred32 T ↔ ∃ l, T a = wittSubspaceDef_170 l :=
  exists_congr fun _ => eq_comm

namespace MatrixLinearNs2426

theorem matrix_linear_exists_lem_830 (h : MatrixLinearNs2426 Ω Ω' T) : IsMatrixLinearIffPred32 T ≤ coreArithmeticDef_724 c :=
  fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem matrix_linear_exists_lem_628 (h : MatrixLinearNs2426 Ω Ω' T) (he : ComplexAnalyticNs156 Ω e) (δ₀ : δ ≠ 0)
    (nat_deg_ne_zero_of_coeff_lem : ∀ l, ∃ l', δ • e (wittSubspaceDef_170 l) = wittSubspaceDef_170 l')
      (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • wittSubspaceDef_170 l ∈ IsMatrixLinearIffPred32 T) ∧ ∀ b ∈ coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T), ∃ l,
      T b = e (wittSubspaceDef_170 l) := by
  let D := ((coreArithmeticDef_724 g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = wittSubspaceDef_170 l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (nat_deg_ne_zero_of_coeff_lem l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : TorusFourierNs6 D x) : δ • x ∈ IsMatrixLinearIffPred32 T := by
    refine matrix_linear_iff_lem_1070.2 (torus_fourier_exists_lem fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • wittSubspaceDef_170 l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ,
      core_arithmetic_eq_lem_21946] at hn
    rw [core_arithmetic_eq_zero_lem_1002, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_12668,
      hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k =>
    ⟨_, k ▸ core_arithmetic_eq_lem_18276 l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ :=
    torus_fourier_mem_lem le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, core_arithmetic_eq_lem_21946] at hn ⊢
    rw [core_arithmetic_eq_zero_lem_1002, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem sum_exists_lem_64 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • wittSubspaceDef_170 l ∈ IsMatrixLinearIffPred32 T) (L : (CoreArithmeticStruct10 (Fin g) N →
      ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (wittSubspaceDef_174 c N * (coreArithmeticDef_724 c).relIndex
        (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T))) ∧
      ∀ a, eval (L (core_arithmetic_nonempty_lem N Ω (T a))) Q = 0 := by
  have J₀ := (matrix_linear_ne_zero_lem_354 δ₀ h.matrix_linear_exists_lem_830 exponent).1
  obtain ⟨R, hR, hi⟩ := MatrixLinearNs122.mvpoly_poly_lin_indep_prop_lem (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (coreArithmeticDef_724 c).relIndex (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [wittSubspaceDef_174, mul_assoc]
  refine MatrixLinearNs122.mvpoly_poly_ne_zero_lem_94 (fun a => L (core_arithmetic_nonempty_lem N Ω (T a))) hR hi fun hi => ?_
  have form (u) :=
    AbelianHeightsNs520.eval (N := N) (Ω := Ω) (x := fun a => L (core_arithmetic_nonempty_lem N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (core_arithmetic_nonempty_lem N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => core_arithmetic_nonempty_lem N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => AbelianHeightsNs520.add) AbelianHeightsNs520.mvpoly_poly_eq_lem_20 fun b _ =>
      (AbelianHeightsNs520.const _).mul (witt_subspace_eq_lem_2652 h_step_hyp_61992 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_lin_indep_lem h.absDef_314 hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.matrix_linear_exists_lem_830 exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem h.absDef_314 (α := Unit)
        (fun _ => h_step_hyp_61992) (fun _ => (form u).artin_galois_prop_lem_1672)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := matrix_linear_iff_lem_1070.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [complex_analytic_prop_lem_48, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
    mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem matrix_linear_le_lem_2296 (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0)
    (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • wittSubspaceDef_170 l ∈ IsMatrixLinearIffPred32 T) {S : Set (MatrixStruct42 (Fin g) →
      ℂ)} (hS : ∀ F ∈ S, AbelianHeightsNs520 N Ω 1 F)
    {H : AddSubgroup (MatrixStruct42 (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S,
      F (T ((N : ℝ) • a)) = 0) (le : IsMatrixLinearIffPred32 T ≤ H)
    (finite : (IsMatrixLinearIffPred32 T).relIndex H ≠ 0) : (IsMatrixLinearIffPred32 T).relIndex H ≤
      wittSubspaceDef_174 c N * (coreArithmeticDef_724 c).relIndex (coreArithmeticDef_1518 (IsMatrixLinearIffPred32 T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ :=
    h.matrix_linear_ne_zero_lem_524 h_step_hyp_61992 hN N₀ δ₀ fun l => matrix_linear_iff_lem_1070.1 (exponent l)
  obtain ⟨P, hP⟩ := h.absDef_314.complex_analytic_eq_lem_676
  let φ : MatrixStruct42 (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (matrixDef_640 Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = IsMatrixLinearIffPred32 T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul,
      matrix_linear_iff_lem_1070,
      smul_right_inj N₁]
  have combinatorics_graph_eq_lem_462 (z) : ∃ a, z = matrixDef_640 Ω' ((N : ℝ) • a) :=
    ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (IsMatrixLinearIffPred32 T).relIndex H = Nat.card (H.map φ) :=
    ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.card_le_of_matrix_lem_2 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ core_arithmetic_nonempty_lem N Ω a) ∈ S}) fun z => ?_)
  · refine (h.sum_exists_lem_64 h_step_hyp_61992 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, mvpoly_poly_eq_lem_864 hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap,
      AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right inf_place_fld_8]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := h_step_hyp_61992.sum_eq_lem_942 hN N₀ (F := F) (by
      simpa using (hS F hF).artin_galois_prop_lem_1672) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ core_arithmetic_nonempty_lem N Ω a :=
      hs.trans (funext fun a => by simp [dotProduct, witt_subspace_eq_lem_3402 h_step_hyp_61992])
    exact k s hF

end MatrixLinearNs2426

theorem matrix_linear_ne_zero_lem_124 : IsMatrixIffPred18 := by
  intro g N Ω H S h_step_hyp_61992 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (MatrixStruct42 (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).artin_galois_prop_lem_1672.cont_eq_lem_16 continuous_const
  have period (l) : (N : ℝ) • wittSubspaceDef_170 l ∈ H := (hH _).2 fun F hF => by
    simpa [complex_analytic_prop_lem_48, matrix_linear_ne_zero_lem_250, (hH _).1 H.zero_mem F hF] using congrFun
      ((hS F hF).period l) 0
  let W : Submodule ℝ (MatrixStruct42 (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v core_arithmetic_eq_lem_15176 t => (smul_smul t s v).symm ▸ core_arithmetic_eq_lem_15176 _ }
  obtain ⟨e, he, hW⟩ := complex_analytic_iff_of_submodule_lem h_step_hyp_61992 W fun v core_arithmetic_eq_lem_15176 w hw t => (hH _).2 fun F hF =>
    ComplexAnalyticNs154.complex_analytic_eq_zero_lem_4 (hS F hF).artin_galois_prop_lem_1672 hw (fun s => (hH _).1 (core_arithmetic_eq_lem_15176 s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (wittSubspaceDef_170 l - e (wittSubspaceDef_170 l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.mvpoly_poly_ne_zero_lem_194 fun K hK => by
    refine ((core_arithmetic_finite_of_compact_closed_lem (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v core_arithmetic_eq_lem_15176 =>
        ((hW v).2 fun t => (core_arithmetic_eq_lem_15176 t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset
        ?_
    · simpa using (core_arithmetic_eq_lem_15176 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have nat_deg_ne_zero_of_coeff_lem (l) :
    ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (wittSubspaceDef_170 l) = wittSubspaceDef_170 l' :=
    (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, core_arithmetic_eq_zero_lem_986, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.complex_analytic_eq_lem_8.matrix_exists_lem_4 h_step_hyp_61992 δ₀ nat_deg_ne_zero_of_coeff_lem
  obtain ⟨exponent, dual⟩ := hT.matrix_linear_exists_lem_628 he.complex_analytic_eq_lem_8 δ₀ nat_deg_ne_zero_of_coeff_lem range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : IsMatrixLinearIffPred32 T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := core_arithmetic_ne_zero_of_closed_lem δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 :=
        ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using core_arithmetic_eq_lem_15176 (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : wittSubspaceDef_82 v b = 0 := by
        rw [← hT.form, zero, core_arithmetic_eq_zero_lem_1002, complex_analytic_eq_zero_lem_40, neg_zero]
      ext i
      · simpa [wittSubspaceDef_82] using form (0, Pi.single i 1)
      · simpa [wittSubspaceDef_82] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.matrix_linear_le_lem_2296 h_step_hyp_61992 hN N₀ δ₀ exponent hS (H := H') (fun a => by
    rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := matrix_linear_ne_zero_lem_354 δ₀ hT.matrix_linear_exists_lem_830 exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (IsMatrixLinearIffPred32 T).relIndex H' ≤ wittSubspaceDef_174 g N ^ 2 := by
    refine upper.trans
      ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold wittSubspaceDef_174
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ :=
    matrix_linear_iff_lem_1070.1 (nsmul_mem ((IsMatrixLinearIffPred32 T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ),
    smul_comm (N : ℝ)]⟩

end CoreArithmeticNs2522

end
