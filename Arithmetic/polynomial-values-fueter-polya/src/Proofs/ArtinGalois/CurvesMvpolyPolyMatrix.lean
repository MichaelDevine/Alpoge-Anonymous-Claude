module
public import Proofs.CoreArithmetic.CurvesSumStruct122

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module Polynomial IntermediateField
open scoped Matrix

section h_step_hyp_40390
variable {F : Type} [Field F] {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F)

private def mvpolyPolyMatrixDef_140 (l : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun a b => c l b a

private def IsSubmoduleMatrixEqPred2 : Submodule F (Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  Submodule.span F (Set.range (mvpolyPolyMatrixDef_140 c))

variable {c}

private theorem artin_galois_eq_lem_9784 (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0) :
    mvpolyPolyMatrixDef_140 c 0 = 1 := by
  ext a b
  simp [mvpolyPolyMatrixDef_140, hunit, Matrix.one_apply, eq_comm]

private theorem sum_eq_lem_578
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l l' : Fin (m + 1)) : mvpolyPolyMatrixDef_140 c l * mvpolyPolyMatrixDef_140 c l' = ∑ d, c l l' d • mvpolyPolyMatrixDef_140 c d := by
  ext a b
  simp only [Matrix.mul_apply, mvpolyPolyMatrixDef_140, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← h_eq_hyp_7968 l l' b a]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

private theorem artin_galois_prop_of_sum_lem_48
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l l' : Fin (m + 1)) : Commute (mvpolyPolyMatrixDef_140 c l) (mvpolyPolyMatrixDef_140 c l') := by
  unfold Commute SemiconjBy
  rw [sum_eq_lem_578 h_eq_hyp_7968, sum_eq_lem_578 h_eq_hyp_7968]
  exact Finset.sum_congr rfl fun d _ => by rw [hcomm]

private theorem artin_galois_eq_of_sum_lem_18
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (l l' : Fin (m + 1)) :
    (mvpolyPolyMatrixDef_140 c l * mvpolyPolyMatrixDef_140 c l').trace = ((m + 1 : ℕ) : F) * c l l' 0 := by
  rw [sum_eq_lem_578 h_eq_hyp_7968, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul]
  have ht : ∀ d, (mvpolyPolyMatrixDef_140 c d).trace = if d = 0 then ((m + 1 : ℕ) : F) else 0 := fun d => by
    rw [← htrace d]; rfl
  simp only [ht, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem artin_galois_mem_of_matrix_sum_lem
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    {N : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hN : N ∈ IsSubmoduleMatrixEqPred2 c) (l : Fin (m + 1)) :
    N * mvpolyPolyMatrixDef_140 c l ∈ IsSubmoduleMatrixEqPred2 c ∧ Commute N (mvpolyPolyMatrixDef_140 c l) := by
  induction hN using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    refine ⟨?_, artin_galois_prop_of_sum_lem_48 hcomm h_eq_hyp_7968 d l⟩
    rw [sum_eq_lem_578 h_eq_hyp_7968]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨by rw [add_mul]; exact Submodule.add_mem _ hx.1 hy.1, hx.2.add_left hy.2⟩
  | smul a x _ hx =>
    exact ⟨by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx.1, hx.2.smul_left a⟩

private theorem artin_galois_mem_of_sum_lem_4
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (l : Fin (m + 1)) (p : F[X]) : aeval (mvpolyPolyMatrixDef_140 c l) p ∈ IsSubmoduleMatrixEqPred2 c := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, ← artin_galois_eq_lem_9784 hunit]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact (artin_galois_mem_of_matrix_sum_lem hcomm h_eq_hyp_7968 h l).1

private theorem artin_galois_eq_zero_of_matrix_det_lem [CharZero F]
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun l l' => c l l' 0).det ≠ 0)
    {N : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hN : N ∈ IsSubmoduleMatrixEqPred2 c) (hnil : IsNilpotent N) :
    N = 0 := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hN
  have hu : u ᵥ* Matrix.of (fun l l' => c l l' 0) = 0 := by
    funext b
    have matrix_linear_mem_lem_1702 : ((∑ a, u a • mvpolyPolyMatrixDef_140 c a) * mvpolyPolyMatrixDef_140 c b).trace = 0 := by
      have hcb := (artin_galois_mem_of_matrix_sum_lem hcomm h_eq_hyp_7968 hN b).2
      exact (Matrix.isNilpotent_trace_of_isNilpotent
        (hcb.isNilpotent_mul_right hnil)).eq_zero
    rw [Finset.sum_mul, Matrix.trace_sum] at matrix_linear_mem_lem_1702
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      artin_galois_eq_of_sum_lem_18 h_eq_hyp_7968 htrace] at matrix_linear_mem_lem_1702
    have hm : ((m + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have : ((m + 1 : ℕ) : F) * ∑ a, u a * c a b 0 = 0 := by
      rw [Finset.mul_sum, ← matrix_linear_mem_lem_1702]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact (mul_eq_zero.1 this).resolve_left hm
  rw [Matrix.eq_zero_of_vecMul_eq_zero diff_det_eq_of_matrix_lem_6 hu]
  simp

private theorem artin_galois_prop_of_matrix_det_lem_16 [CharZero F]
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun l l' => c l l' 0).det ≠ 0) (l : Fin (m + 1)) :
    Squarefree (minpoly F (mvpolyPolyMatrixDef_140 c l)) := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hint : IsIntegral F (mvpolyPolyMatrixDef_140 c l) := IsIntegral.of_finite F _
  have hN : aeval (mvpolyPolyMatrixDef_140 c l) (r * q) = 0 := by
    refine artin_galois_eq_zero_of_matrix_det_lem hcomm h_eq_hyp_7968 htrace diff_det_eq_of_matrix_lem_6
      (artin_galois_mem_of_sum_lem_4 hunit hcomm h_eq_hyp_7968 l _) ⟨2, ?_⟩
    have : (r * q) ^ 2 = minpoly F (mvpolyPolyMatrixDef_140 c l) * q := by rw [hq]; ring
    rw [← map_pow, this, map_mul, minpoly.aeval, zero_mul]
  have hdvd := minpoly.dvd F _ hN
  have coeff_ne_zero_of_val_lem : r * q ≠ 0 := by
    intro h
    apply minpoly.ne_zero hint
    rw [hq, mul_assoc, h, mul_zero]
  rw [hq] at hdvd
  have : (r * q) * r ∣ (r * q) * 1 := by
    rw [mul_one]; convert hdvd using 1; ring
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left coeff_ne_zero_of_val_lem).1 this)

private theorem deriv_eq_of_matrix_lem {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (x v : Fin n → F) (lam μ : F)
    (hx : x ᵥ* A = lam • x) (core_arithmetic_eq_lem_15176 : v ᵥ* A = lam • v + μ • x) (p : F[X]) :
    x ᵥ* aeval A p = p.eval lam • x ∧
      v ᵥ* aeval A p = p.eval lam • v + (μ * p.derivative.eval lam) • x := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_smul,
      Matrix.vecMul_one, Matrix.vecMul_one, eval_C, derivative_C, eval_zero, mul_zero, zero_smul,
      add_zero]
    exact ⟨rfl, rfl⟩
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [map_add, Matrix.vecMul_add, hp.1, hq.1, eval_add, add_smul]
    · rw [map_add, Matrix.vecMul_add, hp.2, hq.2, eval_add, derivative_add, eval_add]
      module
  | monomial n a h =>
    have e : C a * X ^ (n + 1) = C a * X ^ n * X := by ring
    rw [e]
    generalize C a * X ^ n = q at h ⊢
    rw [map_mul, aeval_X, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, h.1, h.2]
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_vecMul, hx, smul_smul]
      simp only [eval_mul, eval_X]
    · rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, hx, core_arithmetic_eq_lem_15176, derivative_mul,
        derivative_X]
      simp only [eval_mul, eval_add, eval_X, eval_one]
      module

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 [CharZero F]
    (hunit : ∀ b a, c 0 b a = if b = a then 1 else 0)
    (hcomm : ∀ l l' a, c l l' a = c l' l a)
    (h_eq_hyp_7968 : ∀ l l' b a, ∑ e, c l' b e * c l e a = ∑ d, c l l' d * c d b a)
    (htrace : ∀ l, ∑ b, c l b b = if l = 0 then ((m + 1 : ℕ) : F) else 0)
    (diff_det_eq_of_matrix_lem_6 : (Matrix.of fun l l' => c l l' 0).det ≠ 0)
    (x v : Fin (m + 1) → F) (hx0 : x 0 = 1)
    (hx : ∀ l b, x l * x b = ∑ a, c l b a * x a)
    (core_arithmetic_eq_lem_15176 : ∀ l b, v l * x b + x l * v b = ∑ a, c l b a * v a) : v = 0 := by
  funext l
  have h_step_hyp_48178 : x ᵥ* mvpolyPolyMatrixDef_140 c l = x l • x := by
    funext b
    simp only [Matrix.vecMul, dotProduct, mvpolyPolyMatrixDef_140, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      hx l b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h_eq_hyp_2232 : v ᵥ* mvpolyPolyMatrixDef_140 c l = x l • v + v l • x := by
    funext b
    simp only [Matrix.vecMul, dotProduct, mvpolyPolyMatrixDef_140, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [add_comm (x l * v b), core_arithmetic_eq_lem_15176 l b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  set μ := minpoly F (mvpolyPolyMatrixDef_140 c l)
  have hsep : μ.Separable :=
    PerfectField.separable_iff_squarefree.2 (artin_galois_prop_of_matrix_det_lem_16 hunit hcomm h_eq_hyp_7968 htrace diff_det_eq_of_matrix_lem_6 l)
  obtain ⟨h1, h2⟩ := deriv_eq_of_matrix_lem _ x v (x l) (v l) h_step_hyp_48178 h_eq_hyp_2232 μ
  rw [minpoly.aeval, Matrix.vecMul_zero] at h1 h2
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : μ.eval (x l) = 0 := by
    simpa [hx0] using (congrFun h1 0).symm
  have diff_deriv_eq_lem_12 : μ.derivative.eval (x l) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (x := x l) (by rwa [coe_aeval_eq_eval])
    rwa [coe_aeval_eq_eval] at this
  have h0 := congrFun h2 0
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, witt_subspace_prop_of_mvpoly_poly_lem_138, hx0, zero_mul,
    zero_add, mul_one] at h0
  simpa [diff_deriv_eq_lem_12] using h0.symm

end h_step_hyp_40390

section CoreArithmeticNs1128
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem artin_galois_eq_lem_2492 (𝓑 : CombinatoricsGraphNs10 F K) (r : F[X]) :
    algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) r) = aeval 𝓑.t r := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private theorem inj_prop_lem_130 (𝓑 : CombinatoricsGraphNs10 F K) :
    Function.Injective (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯) := by
  refine transcendental_iff_injective.1 ?_
  rw [← transcendental_algebraMap_iff (algebraMap F⟮𝓑.t⟯ K).injective,
    AdjoinSimple.algebraMap_gen]
  exact 𝓑.transcendental

private theorem artin_galois_eq_of_finrank_sum_lem_2 (𝓑 : CombinatoricsGraphNs10 F K) {p q : Fin (𝓑.m + 1) → F[X]}
    (h : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = ∑ a, aeval 𝓑.t (q a) * 𝓑.ω a) : p = q := by
  have hsum : ∑ a, aeval (AdjoinSimple.gen F 𝓑.t) (p a - q a) • 𝓑.ω a = 0 := by
    simp only [Algebra.smul_def, artin_galois_eq_lem_2492, map_sub, sub_mul, Finset.sum_sub_distrib,
      h, sub_self]
  funext a
  have h0 := Fintype.linearIndependent_iff.1 𝓑.ω.linearIndependent _ hsum a
  exact sub_eq_zero.1 (inj_prop_lem_130 𝓑 (h0.trans (map_zero _).symm))

private theorem artin_galois_eq_lem_954 (𝓑 : CombinatoricsGraphNs10 F K) (b a : Fin (𝓑.m + 1)) :
    𝓑.table 0 b a = if b = a then 1 else 0 := by
  refine congrFun (artin_galois_eq_of_finrank_sum_lem_2 𝓑 (q := fun a => if b = a then 1 else 0) ?_) a
  rw [← 𝓑.mul_eq, 𝓑.prop_fld_1652, one_mul]
  simp [apply_ite, ite_mul]

private theorem artin_galois_eq_lem_7710 (𝓑 : CombinatoricsGraphNs10 F K) (l l' a : Fin (𝓑.m + 1)) :
    𝓑.table l l' a = 𝓑.table l' l a :=
  congrFun (artin_galois_eq_of_finrank_sum_lem_2 𝓑 (by rw [← 𝓑.mul_eq, ← 𝓑.mul_eq, mul_comm])) a

private theorem sum_eq_lem_2540 (𝓑 : CombinatoricsGraphNs10 F K) (l l' b a : Fin (𝓑.m + 1)) :
    ∑ e, 𝓑.table l' b e * 𝓑.table l e a = ∑ d, 𝓑.table l l' d * 𝓑.table d b a := by
  have hL : 𝓑.ω l * (𝓑.ω l' * 𝓑.ω b) =
      ∑ a, aeval 𝓑.t (∑ e, 𝓑.table l' b e * 𝓑.table l e a) * 𝓑.ω a := by
    rw [𝓑.mul_eq l' b, Finset.mul_sum]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_left_comm, 𝓑.mul_eq l e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hR : 𝓑.ω l * 𝓑.ω l' * 𝓑.ω b =
      ∑ a, aeval 𝓑.t (∑ d, 𝓑.table l l' d * 𝓑.table d b a) * 𝓑.ω a := by
    rw [𝓑.mul_eq l l', Finset.sum_mul]
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_assoc, 𝓑.mul_eq d b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  exact congrFun (artin_galois_eq_of_finrank_sum_lem_2 𝓑 (hL.symm.trans ((mul_assoc _ _ _).symm.trans hR))) a

private theorem sum_eq_zero_lem_112 (𝓑 : CombinatoricsGraphNs10 F K) {l : Fin (𝓑.m + 1)} (hl : l ≠ 0) :
    ∑ b, 𝓑.table l b b = 0 := by
  have h := 𝓑.prod_mem_lem_156 l hl
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace] at h
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul] at h
  have h_step_hyp_27416 : ∀ b, 𝓑.ω.repr (𝓑.ω l * 𝓑.ω b) b =
      aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l b b) := by
    intro b
    have e : 𝓑.ω l * 𝓑.ω b =
        ∑ a, aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l b a) • 𝓑.ω a := by
      simp only [Algebra.smul_def, artin_galois_eq_lem_2492, 𝓑.mul_eq]
    rw [e, Basis.repr_sum_self]
  simp only [h_step_hyp_27416, ← map_sum] at h
  exact inj_prop_lem_130 𝓑 (h.trans (map_zero _).symm)

end CoreArithmeticNs1128

theorem artin_galois_eq_lem_2484 : IsCoreArithmeticEqPred1568 := by
  intro hV F K _ _ _ _ 𝓑 P₀ y g H O _ hO v core_arithmetic_eq_lem_15176
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have zmodDef_48 : ∀ f (h : f ∈ O.1), value_2 O f = φ ⟨f, h⟩ := fun f h => (hφ ⟨f, h⟩).symm
  have hconst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have ht : 𝓑.t ∈ O.1 := (hO.2.2 𝓑.t (Or.inl rfl)).1
  have hω : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (hO.2.2 _ (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))).1
  have hmul : ∀ f f', f ∈ O.1 → f' ∈ O.1 → value_2 O (f * f') = value_2 O f * value_2 O f' := by
    intro f f' hf hf'
    rw [zmodDef_48 _ (mul_mem hf hf'), zmodDef_48 _ hf, zmodDef_48 _ hf', ← map_mul]
    rfl
  have matrix_linear_le_lem_250 : ∀ f f', f ∈ O.1 → f' ∈ O.1 → value_2 O (f + f') = value_2 O f + value_2 O f' := by
    intro f f' hf hf'
    rw [zmodDef_48 _ (add_mem hf hf'), zmodDef_48 _ hf, zmodDef_48 _ hf', ← map_add]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : F[X], aeval 𝓑.t p ∈ O.1 ∧ value_2 O (aeval 𝓑.t p) = p.eval (value_2 O 𝓑.t) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, eval_add, matrix_linear_le_lem_250 _ _ hp.1 hq.1, hp.2, hq.2]
      exact ⟨add_mem hp.1 hq.1, rfl⟩
    | monomial n a =>
      have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, 𝓑.t ^ k ∈ O.1 ∧ value_2 O (𝓑.t ^ k) = value_2 O 𝓑.t ^ k := by
        intro k
        induction k with
        | zero =>
          refine ⟨by rw [pow_zero]; exact one_mem _, ?_⟩
          rw [pow_zero, pow_zero, ← map_one (algebraMap F K), hc]
        | succ k hk =>
          rw [pow_succ, pow_succ, hmul _ _ hk.1 ht, hk.2]
          exact ⟨mul_mem hk.1 ht, rfl⟩
      rw [aeval_monomial, eval_monomial, hmul _ _ (hconst a) (deriv_coeff_nat_deg_le_lem_6 n).1, hc, (deriv_coeff_nat_deg_le_lem_6 n).2]
      exact ⟨mul_mem (hconst a) (deriv_coeff_nat_deg_le_lem_6 n).1, rfl⟩
  have hsum : ∀ f : Fin (𝓑.m + 1) → K, (∀ a, f a ∈ O.1) →
      value_2 O (∑ a, f a) = ∑ a, value_2 O (f a) := by
    intro f hf
    rw [zmodDef_48 _ (sum_mem fun a _ => hf a)]
    have e : (⟨∑ a, f a, sum_mem fun a _ => hf a⟩ : O.1) = ∑ a, ⟨f a, hf a⟩ :=
      Subtype.ext (by simp)
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun a _ => (zmodDef_48 _ (hf a)).symm
  have hx : ∀ l b, value_2 O (𝓑.ω l) * value_2 O (𝓑.ω b) =
      ∑ a, (𝓑.table l b a).eval (value_2 O 𝓑.t) * value_2 O (𝓑.ω a) := by
    intro l b
    rw [← hmul _ _ (hω l) (hω b), 𝓑.mul_eq, hsum _ fun a => mul_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 _).1 (hω a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmul _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 _).1 (hω a), (matrix_linear_eq_of_mvpoly_poly_lem_444 _).2]
  have hx0 : value_2 O (𝓑.ω 0) = 1 := by
    rw [𝓑.prop_fld_1652, ← map_one (algebraMap F K), hc]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun l l' => (𝓑.table l l' 0).eval (value_2 O 𝓑.t)).det ≠ 0 := by
    convert hO.2.1 using 1
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
  refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (c := fun l l' a => (𝓑.table l l' a).eval (value_2 O 𝓑.t))
    (fun b a => ?_) (fun l l' a => ?_) (fun l l' b a => ?_) (fun l => ?_) diff_det_eq_of_matrix_lem_6
    (fun l => value_2 O (𝓑.ω l)) v hx0 hx core_arithmetic_eq_lem_15176
  · rw [artin_galois_eq_lem_954]
    split_ifs <;> simp
  · simp only [artin_galois_eq_lem_7710 𝓑 l l' a]
  · simp only [← eval_mul, ← eval_finsetSum, sum_eq_lem_2540]
  · by_cases hl : l = 0
    · subst hl
      simp [artin_galois_eq_lem_954]
    · simp only [← eval_finsetSum, sum_eq_zero_lem_112 𝓑 hl, eval_zero, hl, ite_false]

end Corollaries.Curves
