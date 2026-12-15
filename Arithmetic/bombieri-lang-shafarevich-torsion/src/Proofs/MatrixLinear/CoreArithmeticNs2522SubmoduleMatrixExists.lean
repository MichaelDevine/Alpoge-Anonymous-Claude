import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs2230

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ τ : Γ} {a a' t t' : PolynomialRingsStruct384 (Fin g)}

def IsSubmoduleMatrixExistsPred2 (L : AddSubgroup (PolynomialRingsStruct384 (Fin g))) (q : ℕ) (t : PolynomialRingsStruct384 (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * IsMatrixSumEqPred2 t l = z

def submoduleMatrixDef_4 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (PolynomialRingsStruct384 (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | MatrixLinearNs1424 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem MatrixLinearNs1424.mul (h : MatrixLinearNs1424 Ω L q F) (h' : MatrixLinearNs1424 Ω L q' G) : MatrixLinearNs1424 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, PolynomialRingsNs1402.artin_galois_eq_lem_10166]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [mvpoly_poly_eq_lem_4, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, PolynomialRingsNs1402.artin_galois_eq_lem_10166]
    ring

theorem MatrixLinearNs1424.matrix_linear_prop_lem_16 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : MatrixLinearNs1424 Ω L q F) (ht : IsSubmoduleMatrixExistsPred2 L q t) :
    MatrixLinearNs1424 Ω L q (mvpoly_poly_eq_lem_4 q (linear_recurrence_eq_of_computable_lem t) F) := by
  refine ⟨h.1.mvpoly_poly_eq_lem_4 h_step_hyp_61992 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, add_comm, core_arithmetic_eq_lem_15624, core_arithmetic_eq_lem_15624, core_arithmetic_ne_zero_lem_744 l]
  refine congrArg (· • _) (PolynomialRingsNs1402.complex_analytic_exists_lem_2 z ?_)
  have : (q : ℂ) * (IsMatrixSumEqPred2 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem matrix_linear_ne_zero_lem_384 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) {c : ℝ} (h : ComplexAnalyticNs154 Ω c F) (z : ∀ a, F (linear_recurrence_eq_of_computable_lem a) = 0) : F = 0 := by
  exact h.cont_eq_lem_16.ext_on abs_eq_lem_938 continuous_zero fun x hx => (matrix_linear_exists_lem_1302 hx).elim fun a e => e ▸ z a

theorem matrix_linear_ne_zero_lem_496 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (r₀ : r ≠ 0) (t : PolynomialRingsStruct384 (Fin g)) : wittSubspaceDef_16 Ω r t ≠ 0 := by
  refine fun e => h_step_hyp_61992.complex_analytic_ne_zero_lem_26 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - linear_recurrence_eq_of_computable_lem t))
  rw [wittSubspaceDef_16, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), mvpoly_poly_eq_lem_4, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (matrix_linear_ne_zero_lem_362 _)

theorem matrix_linear_eq_lem_756 {c : ℝ} (h : ComplexAnalyticNs154 Ω c F) (s : ℝ) : ComplexAnalyticNs154 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : artinGaloisDef_132 (s • v) = (s : ℂ) • artinGaloisDef_132 v := funext fun i => by simp [artinGaloisDef_132]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : convex_measure_exists_lem_240 Ω (s • x) = (s : ℂ) • convex_measure_exists_lem_240 Ω x := by simp only [convex_measure_exists_lem_240, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem matrix_linear_eq_lem_10302 (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (mvpoly_poly_eq_lem_4 (s ^ 2 * c) b fun x => F (s • x)) = fun x => mvpoly_poly_eq_lem_4 c (s • b) F (s • x) := by
  funext x
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, smul_add, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888]
  congr 2
  push_cast
  ring

theorem matrix_linear_eq_lem_12562 (a : PolynomialRingsStruct384 (Fin g)) (G : V (Fin g) → ℂ) :
    (mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem a) fun x => G ((r : ℝ) • x)) = fun x => mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (r • a)) G ((r : ℝ) • x) := by
  rw [core_arithmetic_lt_lem_812, ← matrix_linear_eq_lem_10302, mul_one, Nat.cast_pow]

theorem matrix_linear_exists_lem_332 (r₀ : r ≠ 0) (h : ComplexAnalyticNs154 Ω (r ^ 2 : ℕ) F) : ∃ G, ComplexAnalyticNs154 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using matrix_linear_eq_lem_756 h (r : ℝ)⁻¹

theorem matrix_linear_ne_zero_lem_342 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem matrix_linear_eq_lem_3456 (a t : PolynomialRingsStruct384 (Fin g)) : mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem a) (wittSubspaceDef_16 Ω r t) =
    ex (IsMatrixSumEqPred2 t (r • a) : ℚ) • wittSubspaceDef_16 Ω r (r • a + t) := by
  refine (matrix_linear_eq_lem_12562 a _).trans (funext fun x => ?_)
  simp [core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_lem_15624, wittSubspaceDef_16, matrix_linear_eq_zero_lem_906]

theorem matrix_linear_eq_lem_1140 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (r₀ : r ≠ 0) (h : ComplexAnalyticNs154 Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ MatrixLinearNs2444 _ →
    mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • wittSubspaceDef_16 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h
  refine (h_step_hyp_61992.convex_measure_mem_lem_14 hG fun l => matrix_linear_ne_zero_lem_342 r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, wittSubspaceDef_16, mvpoly_poly_eq_lem_4, matrix_linear_eq_zero_lem_852, sym, ex]
  have := e ((r : ℚ)⁻¹ • coreArithmeticDef_1954 l) ((core_arithmetic_eq_lem_6752 r₀ _).symm ▸ inj_mem_lem_12 l)
  rw [matrix_linear_eq_lem_12562, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_iff_lem_200] at this
  rw [this, ← PolynomialRingsNs1402.artin_galois_ne_zero_lem_124]
  exact congrArg (ex · • _) (by simp [coreArithmeticDef_1954, dotProduct])

theorem matrix_linear_eq_lem_1022 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (ha : r • a ∈ MatrixLinearNs2444 _) (t : PolynomialRingsStruct384 (Fin g)) : mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem a) (wittSubspaceDef_16 Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * IsMatrixSumEqPred2 t (r • a) : ℚ) • wittSubspaceDef_16 Ω r t := by
  obtain ⟨l, hl⟩ := core_arithmetic_iff_lem_522.1 ha
  have := core_arithmetic_eq_of_matrix_lem_796 1 (linear_recurrence_eq_of_computable_lem t) (linear_recurrence_eq_of_computable_lem (coreArithmeticDef_1954 l)) (CoreArithmeticNs1748 Ω)
  rw [core_arithmetic_iff_lem_200, h_step_hyp_61992.complex_analytic_eq_lem_544, ← core_arithmetic_iff_lem_200, PolynomialRingsNs1402.sum_mem_lem_46, ← PolynomialRingsNs1402.artin_galois_ne_zero_lem_124, add_comm, ← matrix_linear_eq_zero_lem_906, core_arithmetic_eq_lem_15624, core_arithmetic_ne_zero_lem_744] at this
  rw [matrix_linear_eq_lem_3456, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, wittSubspaceDef_16] at e ⊢
  rw [Rat.cast_add, PolynomialRingsNs1402.artin_galois_eq_lem_10166, show (((coreArithmeticDef_1954 l).1 ⬝ᵥ (coreArithmeticDef_1954 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [coreArithmeticDef_1954, dotProduct], mul_right_comm, e, mul_right_comm, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  congr 2
  push_cast
  ring

theorem matrix_linear_eq_lem_7550 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hr : Even r) (ha : a ∈ MatrixLinearNs2444 _) (t : PolynomialRingsStruct384 (Fin g)) :
    mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem a) (wittSubspaceDef_16 Ω r t) = ex ((2 * (r * IsMatrixSumEqPred2 t a : ℚ) : ℝ) : ℂ) • wittSubspaceDef_16 Ω r t := by
  rw [matrix_linear_eq_lem_1022 h_step_hyp_61992 (nsmul_mem ha r), core_arithmetic_eq_lem_11608]
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_522.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (PolynomialRingsNs1402.complex_analytic_exists_lem_2 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((coreArithmeticDef_1954 l).1 ⬝ᵥ (coreArithmeticDef_1954 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [coreArithmeticDef_1954, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace PolynomialRingsNs1366

theorem matrix_linear_prop_lem_704 (hr : Even r) (ht : IsSubmoduleMatrixExistsPred2 X.lattice r t) :
    MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) (wittSubspaceDef_16 X.Ω r t) := by
  have := matrix_linear_eq_lem_756 (X.absDef_314.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 X.absDef_314 (linear_recurrence_eq_of_computable_lem t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [matrix_linear_eq_lem_7550 X.absDef_314 hr (X.le hl), hz, PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) z (by simp)]
  simp [ex]

theorem matrix_linear_eq_lem_12776 (r₀ : r ≠ 0) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    mvpoly_poly_eq_lem_4 1 (((r * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) G = G := matrix_linear_ne_zero_lem_342 r₀ (by
  rw [← h.2 _ (X.exponent _ (inj_mem_lem_12 l)), matrix_linear_eq_lem_12562, smul_smul, core_arithmetic_lt_lem_812, core_arithmetic_iff_lem_200])

theorem sum_eq_lem_1220 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : MatrixLinearNs1568 (Fin g) (r * k) → ℂ, (∀ b, ¬ IsSubmoduleMatrixExistsPred2 X.lattice r (polynomialRingsDef_1072 b) → c b = 0) ∧
      F = ∑ b, c b • wittSubspaceDef_16 X.Ω r (polynomialRingsDef_1072 b) ∧ ∀ b, ∃ u : MatrixLinearNs1568 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        wittSubspaceDef_16 X.Ω r (polynomialRingsDef_1072 b) = ∑ l, ex (u l) • mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem (k • polynomialRingsDef_1072 l)) F := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using PolynomialRingsNs1402.matrix_linear_eq_lem_6592 X.absDef_314 (hr.mul_right k) hG (matrix_linear_eq_lem_12776 r₀ h)
  have card : Fintype.card (MatrixLinearNs1568 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : MatrixLinearNs1568 (Fin g) (r * k)) : r • k • polynomialRingsDef_1072 l = coreArithmeticDef_1954 (PolynomialRingsNs1402.up l) := inj_eq_lem_148 (by
    rw [smul_smul, core_arithmetic_lt_lem_812, core_arithmetic_lt_lem_436, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, smul_inv_smul₀ (NeZero.ne _), core_arithmetic_iff_lem_200])
  have part (b) : ∃ u : MatrixLinearNs1568 (Fin g) (r * k) → ℚ, c b • wittSubspaceDef_16 X.Ω r (polynomialRingsDef_1072 b) =
      ∑ l, ex (u l) • mvpoly_poly_eq_lem_4 (r ^ 2 : ℕ) (linear_recurrence_eq_of_computable_lem (k • polynomialRingsDef_1072 l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (coreArithmeticDef_1954 (PolynomialRingsNs1402.up l)) + ((PolynomialRingsNs1402.up l).1 ⬝ᵥ (PolynomialRingsNs1402.up l).2 : ℤ), funext fun x =>
      (core_arithmetic_lt_lem_436 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [PolynomialRingsNs1402.P, PolynomialRingsNs1402.S, matrix_linear_eq_lem_12562, vector, ← core_arithmetic_iff_lem_200, ← core_arithmetic_lt_lem_436, core_arithmetic_eq_lem_15624, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, PolynomialRingsNs1402.artin_galois_eq_lem_10166, Rat.cast_intCast, PolynomialRingsNs1402.artin_galois_ne_zero_lem_124, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : wittSubspaceDef_16 X.Ω r (polynomialRingsDef_1072 b) ∈ submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.matrix_linear_prop_lem_16 X.absDef_314 fun y hy => by
        obtain ⟨z, hz⟩ := CoreArithmeticNs2522.core_arithmetic_eq_lem_9014 (inj_mem_lem_12 (PolynomialRingsNs1402.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, core_arithmetic_eq_lem_14402 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := complex_analytic_eq_lem_458 (smul_left_injective ℂ (matrix_linear_ne_zero_lem_496 X.absDef_314 r₀ (polynomialRingsDef_1072 b))
      (((matrix_linear_eq_lem_7550 X.absDef_314 hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (PolynomialRingsNs1402.card_eq_zero_of_sum_lem (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wittSubspaceDef_16, core_arithmetic_lt_lem_436, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem matrix_linear_eq_zero_lem_1394 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (linear_recurrence_eq_of_computable_lem a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := matrix_linear_exists_lem_332 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := AbelianHeightsNs520.polynomial_rings_exists_of_mvpoly_poly_lem_20 (k := 1) ⟨by simpa using hG, by simpa using matrix_linear_eq_lem_12776 r₀ h⟩
      X.absDef_314 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • coreArithmeticDef_1954 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_eq_lem_6752 m₀]
      exact X.exponent _ (inj_mem_lem_12 l))
    beta_reduce at this
    rw [← core_arithmetic_lt_lem_812, core_arithmetic_eq_lem_6752 r₀, core_arithmetic_lt_lem_550, core_arithmetic_iff_lem_200, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end PolynomialRingsNs1366

end CoreArithmeticNs2522
