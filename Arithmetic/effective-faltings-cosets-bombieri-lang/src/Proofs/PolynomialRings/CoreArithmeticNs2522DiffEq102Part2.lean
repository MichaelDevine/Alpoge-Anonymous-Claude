import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceNs712Part2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphIff

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : PolynomialRingsNs1366 g k ⊤} {ψ : ι → MatrixStruct42 (Fin g) →
    ℂ} {E : MatrixStruct42 (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem diff_eq_lem_102 {t : ℝ} (h : ComplexAnalyticNs112 Ω t E)
    (a v : MatrixStruct42 (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      wittSubspaceDef_304 (t * ((matrixDef_856 a.1 + s • matrixDef_856 v.1) ⬝ᵥ
        (matrixDef_640 Ω a + s • matrixDef_640 Ω v))) * f (matrixDef_640 Ω a + s • matrixDef_640 Ω v) :=
    (diff_eq_lem_22.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, matrix_linear_eq_lem_7166, matrix_linear_eq_lem_10492, Prod.fst_add, Prod.smul_fst, matrix_linear_eq_lem_12696,
    matrix_linear_eq_lem_13950] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem polynomial_rings_eq_of_matrix_lem_90 {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    IsSubmoduleMatrixDetExistsPred2 T' = (α * β ^ g) • IsSubmoduleMatrixDetExistsPred2 T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [IsSubmoduleMatrixDetExistsPred2, e₁, det_mul_row, e₂, det_mul_row]
  simp [IsSubmoduleMatrixDetExistsPred2, mul_assoc]

theorem deriv_sum_eq_zero_of_mvpoly_poly_lem_22 [Fintype ι] (h : ∀ l, ComplexAnalyticNs112 Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * matrixDerivDef_6 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [matrixDerivDef_6, zero, mul_comm] using e
  · have e := has_deriv_eq_of_mvpoly_poly_lem_6 (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (diff_eq_lem_102 (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem sum_eq_lem_766 {α : Type} [Fintype α] {φ : α → ι → MatrixStruct42 (Fin g) → ℂ} (h : ∀ u l,
    ComplexAnalyticNs112 Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : matrixDerivDef_6 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * matrixDerivDef_6 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (diff_eq_lem_102 (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem polynomial_rings_eq_lem_1698 (h : ∀ l, ComplexAnalyticNs112 Ω q (ψ l))
    (hE : ComplexAnalyticNs112 Ω q' E) (a) :
    IsSubmoduleMatrixDetExistsPred2 (matrixDerivDef_6 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • IsSubmoduleMatrixDetExistsPred2 (matrixDerivDef_6 ψ a) := by
  rw [pow_succ']
  refine polynomial_rings_eq_of_matrix_lem_90 (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((diff_eq_lem_102 (h l) a _).hasDerivAt.fun_mul
    (diff_eq_lem_102 hE a _).hasDerivAt).deriv.trans ?_
  simp only [matrixDerivDef_6, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem has_deriv_eq_lem_56 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 (Fin g)) (i : Fin g)
    (b : CoreArithmeticStruct10 (Fin g) N) :
    HasDerivAt (fun s : ℝ => core_arithmetic_nonempty_lem N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * matrixDef_10 N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * matrixDef_10 N Ω a b none) 0 := by
  have d := (has_deriv_eq_lem_74 (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (wittSubspaceDef_82 (matrixDef_680 b) a : ℂ))).fun_mul
    (has_deriv_sum_eq_lem_4 h (a + matrixDef_680 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : matrixDef_856 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [matrixDef_856, Pi.single_apply]
      split_ifs <;> simp
    simp only [core_arithmetic_nonempty_lem, matrixDef_10, of_apply, matrixSumMatrixDef_26, Option.elim, one_mul, ← tsum_mul_left,
      ← matrix_linear_eq_lem_13108]
    refine tsum_congr fun l => congrArg wittSubspaceDef_304 ?_
    simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, add_zero, matrix_linear_eq_lem_12696, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [matrixDef_10, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [matrixSumMatrixDef_26, matrixSumMatrixDef_26]
    simp only [Option.elim, one_mul]
    ring

theorem polynomial_rings_ne_zero_lem_388 (h : ComplexAnalyticNs12 Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    IsSubmoduleMatrixDetExistsPred2 (matrixDerivDef_6 (fun b x => core_arithmetic_nonempty_lem N Ω ((N : ℝ) • x) b) a) = c • tangent_2 N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    polynomial_rings_eq_of_matrix_lem_90 (T := matrixDef_10 N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using has_deriv_eq_lem_56 h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [matrixDerivDef_6, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem polynomial_rings_eq_lem_2608 (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : CoreArithmeticStruct10 (Fin g) 2 → CoreArithmeticStruct10 (Fin g) N, ∀ b,
    matrixDef_680 (e b) = matrixDef_680 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [matrixDef_680, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem polynomial_rings_eq_lem_924 (N₀ : N ≠ 0) (hN : Even N) : IsMatrixNeZeroPred2 g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := polynomial_rings_eq_lem_2608 (g := g) N₀ hN
  refine polynomial_rings_eq_lem_1196 g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [matrixDef_10, submatrix_apply, of_apply, Function.comp_apply, he]

theorem polynomial_rings_exists_lem_286 (h : ComplexAnalyticNs12 Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : MatrixStruct42 (Fin g)} {c : ℂ}
    (e : core_arithmetic_nonempty_lem N Ω a = c • core_arithmetic_nonempty_lem N Ω a') : ∃ l, a = a' + wittSubspaceDef_170 l := by
  obtain ⟨f, hf⟩ := polynomial_rings_eq_lem_2608 (g := g) N₀ hN
  have key (x : MatrixStruct42 (Fin g)) (b) :
    combinatoricsGraphDef_348 2 Ω ((2 : ℝ)⁻¹ • x) b = core_arithmetic_nonempty_lem N Ω x (f b) := by
    rw [witt_subspace_eq_lem_3402 h, hf, combinatoricsGraphDef_348, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.complex_analytic_exists_lem_4 (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [core_arithmetic_eq_zero_lem_986, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end CoreArithmeticNs2522
