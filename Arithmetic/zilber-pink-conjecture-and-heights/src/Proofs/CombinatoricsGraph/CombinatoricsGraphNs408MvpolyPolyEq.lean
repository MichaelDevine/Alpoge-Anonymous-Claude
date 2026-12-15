import Proofs.SchemesCurves.CoreArithmeticNs1734CoprimeEq
import Proofs.MatrixLinear.MatrixLinearNs1444Rep

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CombinatoricsGraphNs408
open Matrix Polynomial PureShimura.L PureShimura.MatrixLinearNs1452.MatrixLinearNs1444
open IsNilpotent (exp)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A X Y : CoreArithmeticNs1920 n K} {x e h t : IsPolynomialRingsEqPred490 n K} {a : K}

theorem mvpoly_poly_eq_lem_416 (h : A * X = Y * A) (x : IsNilpotent X) (y : IsNilpotent Y) : A * exp X = exp Y * A := by
  obtain ⟨k, hk⟩ := x
  obtain ⟨l, hl⟩ := y
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left k l) hk),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right k l) hl), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
theorem matrix_eq_lem_780 (h : IsNilpotent (ad L K x)) : MatrixLinearNs2814 L (exp (ad L K x)) := fun y => by
  have c1 : Commute (matrixLinearDef_444 (ad L K x)) (submodule_iff_lem_122 (ad L K x)) := matrix_linear_eq_lem_4300 fun _ _ => (mul_assoc _ _ _).symm
  have c2 : Commute (matrixLinearDef_444 (ad L K x)) (matrix_linear_mem_lem_2048 (ad L K x)) := matrix_linear_eq_lem_4300 fun _ _ => rfl
  have matrix_linear_eq_lem_12938 : Commute (submodule_iff_lem_122 (ad L K x)) (matrix_linear_mem_lem_2048 (ad L K x)) := matrix_linear_eq_lem_4300 fun _ _ => rfl
  have n1 := matrix_linear_eq_lem_12938.isNilpotent_add (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 h) (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 h)
  have polynomial_rings_not_lem_24 := (c1.add_right c2).isNilpotent_sub (combinatoricsGraphDef_230.witt_subspace_exists_lem_2 h) n1
  have z : exp (matrixLinearDef_444 (ad L K x) - (submodule_iff_lem_122 (ad L K x) + matrix_linear_mem_lem_2048 (ad L K x))) (matrixDef_478 L K) = matrixDef_478 L K :=
    (IsNilpotent.exp_smul_eq_sum (k := 1) (m := matrixDef_478 L K) (by
      rw [pow_one]
      exact LinearMap.ext fun y => sub_eq_zero.2 (eq_add_of_sub_eq' ((matrix_linear_eq_lem_4996 x y).symm.trans (matrix_linear_eq_lem_1124 _ (matrixDef_478 L K) y).symm))) polynomial_rings_not_lem_24).trans
      (by simp)
  have := IsNilpotent.exp_add_of_commute (((c1.add_right c2).symm).sub_right (.refl _)) n1 polynomial_rings_not_lem_24
  rw [add_sub_cancel, IsNilpotent.exp_add_of_commute matrix_linear_eq_lem_12938 (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 h) (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 h), ← combinatoricsGraphDef_230.exp h, ← matrix_linear_eq_lem_12936.exp h, ← matrix_linear_eq_lem_5414.exp h] at this
  have := LinearMap.congr_fun (LinearMap.congr_fun this (matrixDef_478 L K)) y
  rwa [Module.End.mul_apply, z, Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124] at this
theorem combinatorics_graph_eq_lem_6236 (h : IsNilpotent A) (z : A *ᵥ A *ᵥ A *ᵥ x = 0) : exp A *ᵥ x = x + A *ᵥ x + (2 : K)⁻¹ • A *ᵥ A *ᵥ x := by
  have := IsNilpotent.exp_smul_eq_sum (a := toLin' A) (k := 3) (m := x) (by simpa [pow_succ] using z) (h.map toLinAlgEquiv')
  rw [← toLin'_apply, show toLin' (exp A) = exp (toLin' A) from IsNilpotent.map_exp h toLinAlgEquiv']
  refine this.trans ?_
  simp [Finset.sum_range_succ, pow_succ, ← Rat.cast_smul_eq_qsmul K]
omit [CharZero K] in
theorem ev (h : A *ᵥ x = a • x) (P : K[X]) : aeval A P *ᵥ x = P.eval a • x := by
  have : ∀ k, A ^ k *ᵥ x = a ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  rw [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
omit [CharZero K] in
theorem polynomialRingsDef_692 (h : A * X = Y * A) (P : K[X]) : A * aeval X P = aeval Y P * A := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]

variable (L K) in
def U : Submonoid (CoreArithmeticNs1920 n K) := .closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = exp (ad L K x)}
theorem abs_exists_lem_162 (h : A ∈ U L K) : MatrixLinearNs2814 L A ∧ (∃ B ∈ U L K, A * B = 1) ∧ ∀ g g', MatrixLinearNs2814 L g → g * g' = 1 → g * A * g' ∈ U L K := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, h, rfl⟩ := h
    refine ⟨matrix_eq_lem_780 h, ⟨_, Submonoid.subset_closure ⟨-x, matrix_linear_eq_lem_11984 (L := L) x ▸ h.neg, rfl⟩, matrix_linear_eq_lem_11984 (L := L) x ▸ h.exp_mul_exp_neg_self⟩,
      fun g g' a i => ?_⟩
    have m : IsNilpotent (ad L K (g *ᵥ x)) := h.imp fun k e => by
      rw [← mul_one (_ ^ k), ← i, ← mul_assoc, ← (SemiconjBy.pow_right (a x) k).eq, e, mul_zero, zero_mul]
    exact Submonoid.subset_closure ⟨_, m, by rw [mvpoly_poly_eq_lem_416 (a x) h m, mul_assoc, i, mul_one]⟩
  | one => exact ⟨fun x => by simp, ⟨1, one_mem _, mul_one 1⟩, fun g g' _ i => by rw [mul_one, i]; exact one_mem _⟩
  | mul A B _ _ a b =>
    obtain ⟨A', a1, a2⟩ := a.2.1
    obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b.2.1
    refine ⟨a.1.mul b.1, ⟨_, mul_mem mvpoly_poly_eq_lem_1986 a1, by rw [mul_assoc, ← mul_assoc B, polynomial_rings_eq_lem_4406, one_mul, a2]⟩, fun g g' c i => ?_⟩
    have := mul_mem (a.2.2 g g' c i) (b.2.2 g g' c i)
    rwa [mul_assoc _ g', ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc, mul_assoc g] at this

variable {s : Finset ℤ} {O : Finset (IsPolynomialRingsEqPred490 n K)} {χ ψ : IsPolynomialRingsEqPred490 n K → ℤ}
variable (L s) in
def MatrixLinearNs2282 (t : IsPolynomialRingsEqPred490 n K) : Prop := aeval (ad L K t) (Lagrange.nodal s (Int.cast : ℤ → K)) = 0
variable (L O) in
def ConvexMeasureNs1494 (χ : IsPolynomialRingsEqPred490 n K → ℤ) (x : IsPolynomialRingsEqPred490 n K) : Prop := ∀ t ∈ O, ad L K t *ᵥ x = (χ t : K) • x
variable (L s) in
def linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (φ : ℤ → K) (t : IsPolynomialRingsEqPred490 n K) : CoreArithmeticNs1920 n K := aeval (ad L K t) (Lagrange.interpolate s Int.cast φ)
theorem MatrixLinearNs2282.convex_measure_mem_lem_12 (h : MatrixLinearNs2282 L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (x0 : x ≠ 0) : i ∈ s := by
  have := ev e (Lagrange.nodal s (Int.cast : ℤ → K))
  rw [h, zero_mulVec, Lagrange.eval_nodal] at this
  obtain ⟨j, m, z⟩ := Finset.prod_eq_zero_iff.1 ((smul_eq_zero.1 this.symm).resolve_right x0)
  rwa [Int.cast_injective (sub_eq_zero.1 z)]
theorem MatrixLinearNs2282.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (h : MatrixLinearNs2282 L s t) {i : ℤ} (e : ad L K t *ᵥ x = (i : K) • x) (φ : ℤ → K) : linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s φ t *ᵥ x = φ i • x := by
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [CombinatoricsGraphNs408.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, ev e, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (h.convex_measure_mem_lem_12 e x0)]
omit [CharZero K] in
theorem ConvexMeasureNs1494.matrix_linear_le_of_matrix_lem_2 {y : IsPolynomialRingsEqPred490 n K} (h : ConvexMeasureNs1494 L O χ x) (k : ConvexMeasureNs1494 L O ψ y) : ConvexMeasureNs1494 L O (χ + ψ) (ad L K x *ᵥ y) := fun t m => by
  rw [matrix_linear_eq_lem_128, h t m, k t m, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, Pi.add_apply, Int.cast_add, add_smul]
theorem submodule_abs_le_of_matrix_lem (i : ∀ t ∈ O, MatrixLinearNs2282 L s t) (c : ∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) (N : Submodule K (IsPolynomialRingsEqPred490 n K)) (h : ∀ χ x, ConvexMeasureNs1494 L O χ x → x ∈ N)
    (x : IsPolynomialRingsEqPred490 n K) : x ∈ N := by
  classical
  induction O using Finset.induction generalizing x with
  | empty => exact h 0 x (by simp [ConvexMeasureNs1494])
  | insert t O m ih =>
    have polynomial_rings_eq_lem := @Finset.mem_insert_of_mem _ _ O
    have it := i t (Finset.mem_insert_self _ _)
    refine ih (fun t m => i t (polynomial_rings_eq_lem m)) (fun t m u m' => c t (polynomial_rings_eq_lem m) u (polynomial_rings_eq_lem m')) (fun χ x w => ?_) x
    obtain rfl | ne := s.eq_empty_or_nonempty
    · rw [MatrixLinearNs2282, Lagrange.nodal_empty, map_one] at it
      rw [← one_mulVec x, it, zero_mulVec]
      exact zero_mem N
    rw [← one_mulVec x, ← map_one (aeval (R := K) (ad L K t)), ← Lagrange.sum_basis (Int.cast_injective (α := K)).injOn ne, map_sum,
      sum_mulVec]
    refine sum_mem fun j hj => h (Function.update χ t j) _ fun u m' => ?_
    obtain rfl | m' := Finset.mem_insert.1 m'
    · have : aeval (ad L K u) ((Polynomial.X - C (j : K)) * Lagrange.basis s Int.cast j) = 0 := by
        rw [Lagrange.basis, Finset.prod_congr rfl fun _ _ => Lagrange.basisDivisor.eq_1 _ _, Finset.prod_mul_distrib, mul_left_comm,
          Finset.mul_prod_erase s (fun i : ℤ => Polynomial.X - C (i : K)) hj, map_mul]
        exact mul_eq_zero_of_right _ it
      rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
      rw [Function.update_self, mulVec_mulVec, this, smul_mulVec]
    · have : ad L K u * ad L K t = ad L K t * ad L K u := by
        rw [← sub_eq_zero, ← matrix_linear_eq_lem_4996, c t (Finset.mem_insert_self _ _) u (polynomial_rings_eq_lem m')]
        simp [sum_eq_zero_lem_176]
      rw [Function.update_of_ne (ne_of_mem_of_not_mem m' m), mulVec_mulVec, polynomialRingsDef_692 this, ← mulVec_mulVec, w u m', mulVec_smul]
theorem matrix_eq_lem_776 (i : ∀ t ∈ O, MatrixLinearNs2282 L s t) (c : ∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) (h : ∀ χ x, ConvexMeasureNs1494 L O χ x → X *ᵥ x = Y *ᵥ x) : X = Y :=
  mulVec_injective (funext (submodule_abs_le_of_matrix_lem i c (LinearMap.eqLocus X.mulVecLin Y.mulVecLin) h))
omit [CharZero K] in
theorem sum_prod_mem_of_mvpoly_poly_lem (S : Submonoid (CoreArithmeticNs1920 n K)) (φ : IsPolynomialRingsEqPred490 n K → (IsPolynomialRingsEqPred490 n K → ℤ) → K) (T : Finset (IsPolynomialRingsEqPred490 n K))
    (h : ∀ t ∈ T, ∃ M ∈ S, ∀ χ x, ConvexMeasureNs1494 L O χ x → M *ᵥ x = φ t χ • x) : ∃ M ∈ S, ∀ χ x, ConvexMeasureNs1494 L O χ x → M *ᵥ x = (∏ t ∈ T, φ t χ) • x := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert t T m ih =>
    obtain ⟨M, a, b⟩ := ih fun t m => h t (Finset.mem_insert_of_mem m)
    obtain ⟨M', c, d⟩ := h t (Finset.mem_insert_self _ _)
    exact ⟨_, mul_mem a c, fun χ x w => by rw [← mulVec_mulVec, d χ x w, mulVec_smul, b χ x w, smul_smul, Finset.prod_insert m]⟩
theorem ConvexMeasureNs1494.witt_subspace_exists_lem_2 (i : ∀ t ∈ O, MatrixLinearNs2282 L s t) (c : ∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) (w : ConvexMeasureNs1494 L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    IsNilpotent (ad L K e) := ⟨2 * s.sup Int.natAbs + 1, matrix_eq_lem_776 i c fun ψ x v => by
  have : ∀ k : ℕ, ConvexMeasureNs1494 L O (k • χ + ψ) (ad L K e ^ k *ᵥ x) := fun k => by
    induction k with
    | zero => simpa using v
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, succ_nsmul', add_assoc]; exact w.matrix_linear_le_of_matrix_lem_2 ih
  rw [zero_mulVec]
  by_contra n
  have a := Finset.le_sup (f := Int.natAbs) ((i t m).convex_measure_mem_lem_12 (this _ t m) n)
  have b := Finset.le_sup (f := Int.natAbs) ((i t m).convex_measure_mem_lem_12 (v t m) fun e => n (by rw [e, mulVec_zero]))
  generalize s.sup Int.natAbs = B at a b
  have := Nat.le_mul_of_pos_right (2 * B + 1) (Int.natAbs_pos.2 z)
  rw [← Int.natAbs_natCast (2 * B + 1), ← Int.natAbs_mul, Int.natAbs_natCast] at this
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at a
  omega⟩

theorem core_arithmetic_eq_lem_114 (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (i : ∀ t ∈ O, MatrixLinearNs2282 L s t) (c : ∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) (w : ConvexMeasureNs1494 L O χ e) (m : t ∈ O) (z : χ t ≠ 0) :
    ∃ r ∈ U L K, ∃ k, ConvexMeasureNs1494 L O 0 k ∧ ad L K k *ᵥ e = (2 : K) • e ∧ ∀ t ∈ O, r *ᵥ t = t - (χ t : K) • k := by
  classical
  have coreArithmeticDef_1968 := w.witt_subspace_exists_lem_2 i c m z
  have pr : ∀ χ : IsPolynomialRingsEqPred490 n K → ℤ, ∃ M : CoreArithmeticNs1920 n K, ∀ ψ x, ConvexMeasureNs1494 L O ψ x → M *ᵥ x = if ∀ t ∈ O, ψ t = χ t then x else 0 := fun χ =>
    (sum_prod_mem_of_mvpoly_poly_lem (L := L) (O := O) ⊤ (fun t ψ => if ψ t = χ t then 1 else 0) O fun t m => ⟨_, trivial, fun ψ x v =>
      (i t m).linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (v t m) fun j => if j = χ t then 1 else 0⟩).imp fun M h ψ x v => by
        rw [h.2 ψ x v, Finset.prod_boole]
        split_ifs <;> simp
  let W : Submodule K (IsPolynomialRingsEqPred490 n K) := ⨅ t ∈ O, LinearMap.eqLocus (ad L K t).mulVecLin (((-χ) t : K) • LinearMap.id)
  have coreArithmeticDef_1512 : ∀ x, x ∈ W ↔ ConvexMeasureNs1494 L O (-χ) x := fun x => by simp only [W, Submodule.mem_iInf]; rfl
  obtain ⟨f, wf, hf⟩ : ∃ f, ConvexMeasureNs1494 L O (-χ) f ∧ ad L K (ad L K e *ᵥ f) *ᵥ e = (2 : K) • e := by
    obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1440 u coreArithmeticDef_1968
    obtain ⟨P, hP⟩ := pr χ
    obtain ⟨Q, hQ⟩ := pr (-χ)
    have : ad L K e * ad L K e * Q = P * (ad L K e * ad L K e) := matrix_eq_lem_776 i c fun ψ x v => by
      simp only [← mulVec_mulVec]
      rw [hQ ψ x v, hP _ _ (w.matrix_linear_le_of_matrix_lem_2 (w.matrix_linear_le_of_matrix_lem_2 v)), apply_ite (ad L K e *ᵥ ad L K e *ᵥ ·), mulVec_zero, mulVec_zero]
      exact if_congr (forall₂_congr fun t _ => by simp only [Pi.add_apply, Pi.neg_apply]; omega) rfl rfl
    refine ⟨Q *ᵥ (-2 : K) • y, (coreArithmeticDef_1512 _).1 (submodule_abs_le_of_matrix_lem i c (W.comap Q.mulVecLin) (fun ψ x v => (coreArithmeticDef_1512 _).2 fun t m => ?_) _), ?_⟩
    · rw [mulVecLin_apply, hQ ψ x v]
      split_ifs with q
      exacts [q t m ▸ v t m, by simp]
    · rw [matrix_eq_lem_1910, mulVec_mulVec, mulVec_mulVec, this, mulVec_smul, ← mulVec_mulVec, hy, hP χ e w, if_pos fun _ _ => rfl, neg_smul,
        neg_neg]
  have core_arithmetic_eq_lem_20546 : ConvexMeasureNs1494 L O 0 (ad L K e *ᵥ f) := add_neg_cancel χ ▸ w.matrix_linear_le_of_matrix_lem_2 wf
  have s1 := eq_add_of_sub_eq' (matrix_linear_eq_lem_4996 (L := L) e f).symm
  generalize hk : ad L K e *ᵥ f = k at hf core_arithmetic_eq_lem_20546 s1
  have s2 : ad L K e * ad L K k = ad L K k * ad L K e - (2 : K) • ad L K e := by rw [← matrix_linear_eq_zero_lem_1314, ← hf, matrix_linear_eq_lem_4996, sub_sub_cancel]
  have st : ∀ x ∈ W ⊓ LinearMap.ker (ad L K e).mulVecLin, ((ad L K k).mulVecLin + (2 : K) • LinearMap.id : Module.End K _) x ∈
      W ⊓ LinearMap.ker (ad L K e).mulVecLin := fun x hx => add_mem ⟨(coreArithmeticDef_1512 _).2 (zero_add (-χ) ▸ core_arithmetic_eq_lem_20546.matrix_linear_le_of_matrix_lem_2 ((coreArithmeticDef_1512 x).1 hx.1)),
    show ad L K e *ᵥ ad L K k *ᵥ x = 0 by
      rw [mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, show ad L K e *ᵥ x = 0 from hx.2]; simp⟩
      (Submodule.smul_mem _ _ hx)
  obtain ⟨⟨y, core_arithmetic_le_lem_1694, y2⟩, hy⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (LinearMap.restrict _ st)).2
    fun ⟨x, _, core_arithmetic_le_lem_5742⟩ e0 => Subtype.ext (by
      replace e0 : ad L K k *ᵥ x = -((2 : K) • x) := eq_neg_of_add_eq_zero_left (congrArg Subtype.val e0)
      have : ∀ j, ∃ y, ad L K e ^ j *ᵥ y = x := fun j => by
        induction j with
        | zero => exact ⟨x, by simp⟩
        | succ j ih =>
          obtain ⟨y, hy⟩ := ih
          have n1 : (j + 1 : K) ≠ 0 := by exact_mod_cast j.succ_ne_zero
          have polynomial_rings_not_lem_24 : (j + 2 : K) ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
          refine ⟨(-((j + 1) * (j + 2)) : K)⁻¹ • ad L K f *ᵥ y, ?_⟩
          rw [mulVec_smul, mulVec_mulVec, matrix_linear_eq_lem_2618 s1 s2, inv_smul_eq_iff₀ (neg_ne_zero.2 (mul_ne_zero n1 polynomial_rings_not_lem_24)), pow_succ']
          simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hy, e0, show ad L K e *ᵥ x = 0 from core_arithmetic_le_lem_5742, mulVec_zero]
          module
      obtain ⟨j, hj⟩ := coreArithmeticDef_1968
      obtain ⟨y, rfl⟩ := this j
      exact (congrArg (· *ᵥ y) hj).trans (zero_mulVec y))) ⟨ad L K k *ᵥ f + (2 : K) • f,
    add_mem ((coreArithmeticDef_1512 _).2 (zero_add (-χ) ▸ core_arithmetic_eq_lem_20546.matrix_linear_le_of_matrix_lem_2 wf)) (Submodule.smul_mem _ _ ((coreArithmeticDef_1512 _).2 wf)), show ad L K e *ᵥ _ = 0 by
      rw [mulVec_add, mulVec_mulVec, s2, sub_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hk, matrix_linear_eq_zero_lem_986]; simp⟩
  replace hy : ad L K k *ᵥ y + (2 : K) • y = _ := congrArg Subtype.val hy
  obtain ⟨g, matrixDef_798, g1, g2⟩ : ∃ g, ConvexMeasureNs1494 L O (-χ) g ∧ ad L K g *ᵥ e = k ∧ ad L K g *ᵥ k = (2 : K) • g :=
    ⟨y - f, (coreArithmeticDef_1512 _).1 (sub_mem core_arithmetic_le_lem_1694 ((coreArithmeticDef_1512 _).2 wf)), by rw [matrix_eq_lem_1910, mulVec_sub, hk, show ad L K e *ᵥ y = 0 from y2]; simp, by
      rw [matrix_eq_lem_1910, mulVec_sub, eq_sub_of_add_eq hy]; module⟩
  have h_le_hyp_672 := matrixDef_798.witt_subspace_exists_lem_2 i c m (neg_ne_zero.2 z)
  have e1 : ad L K e *ᵥ k = -((2 : K) • e) := by rw [matrix_eq_lem_1910, hf]
  have core_arithmetic_eq_lem_15772 : exp (ad L K e) ∈ U L K := Submonoid.subset_closure ⟨e, coreArithmeticDef_1968, rfl⟩
  refine ⟨_, mul_mem core_arithmetic_eq_lem_15772 (mul_mem (Submonoid.subset_closure ⟨g, h_le_hyp_672, rfl⟩) core_arithmetic_eq_lem_15772), k, core_arithmetic_eq_lem_20546, hf, fun t m => ?_⟩
  have t1 : ad L K e *ᵥ t = -((χ t : K) • e) := by rw [matrix_eq_lem_1910, w t m]
  have t2 : ad L K g *ᵥ t = (χ t : K) • g := by rw [matrix_eq_lem_1910, matrixDef_798 t m]; simp
  rw [← mulVec_mulVec, ← mulVec_mulVec, combinatorics_graph_eq_lem_6236 coreArithmeticDef_1968 (x := t), combinatorics_graph_eq_lem_6236 h_le_hyp_672, combinatorics_graph_eq_lem_6236 coreArithmeticDef_1968] <;>
    simp only [mulVec_add, mulVec_neg, mulVec_smul, t1, t2, g1, g2, e1, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 e g, mulVec_zero] <;> module

theorem bound (u : (matrix_linear_mem_lem_2370 L K).det ≠ 0) (i : ∀ t ∈ O, MatrixLinearNs2282 L s t) (c : ∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) (o : ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t) :
    O.card ≤ (n + 1) ^ n := by
  classical
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := exists_linearIndependent K {x | ∃ χ, ConvexMeasureNs1494 L O χ x}
  have := polynomial_rings_eq_lem_3516.setFinite.fintype
  choose χ hχ using fun x : b => mvpoly_poly_eq_lem_1986 x.2
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : b => (ad L K h).charpoly.roots.toFinset)
    (fun t x => (χ x t : K)) (fun t m => Fintype.mem_piFinset.2 fun x => ?_) fun t m t' m' e => ?_).trans ?_
  · obtain ⟨w, abelianHeightsDef_260, rfl⟩ := o t m
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := abs_exists_lem_162 abelianHeightsDef_260
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic _).ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨w' *ᵥ x, fun z => polynomial_rings_eq_lem_3516.ne_zero x (by rw [← one_mulVec x.1, ← j, ← mulVec_mulVec, z, mulVec_zero]), ?_⟩
    have := a.core_arithmetic_eq_lem_90 j (w *ᵥ h)
    rw [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec] at this
    rw [sub_mulVec, mulVec_mulVec _ (ad L K h), ← this, ← mulVec_mulVec, hχ x _ m, mulVec_smul, scalar_apply, ← smul_one_eq_diagonal,
      smul_mulVec, one_mulVec, sub_self]
  · refine sub_eq_zero.1 (matrix_sum_eq_zero_lem_8 u (by
      rw [matrix_linear_eq_lem_7996, sub_eq_zero]
      refine matrix_eq_lem_776 i c fun ψ x v => Submodule.span_le (p := LinearMap.eqLocus (ad L K t).mulVecLin (ad L K t').mulVecLin).2
        (fun y hy => ?_) (polynomial_rings_eq_lem_4406.ge (Submodule.subset_span ⟨ψ, v⟩))
      exact (hχ ⟨y, hy⟩ t m).trans ((congrArg (· • y) (congrFun e ⟨y, hy⟩)).trans (hχ ⟨y, hy⟩ t' m').symm)))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  exact (Nat.pow_le_pow_left ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp))) _).trans
    (Nat.pow_le_pow_right n.succ_pos (by simpa using polynomial_rings_eq_lem_3516.fintype_card_le_finrank))

theorem artin_galois_exists_lem_268 : AbelianHeightsStruct196 := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (matrix_linear_mem_lem_2370 L K).det ≠ 0 := by
    rw [show matrix_linear_mem_lem_2370 L K = (Rat.castHom K).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : MatrixLinearNs2282 L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [MatrixLinearNs2282, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → MatrixLinearNs2282 L s t := by
    rintro _ ⟨w, abelianHeightsDef_260, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := abs_exists_lem_162 abelianHeightsDef_260
    rw [MatrixLinearNs2282, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← polynomialRingsDef_692 (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, IsMatrixLinearLePred76⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (IsPolynomialRingsEqPred490 n K) | h ∈ O ∧ (∀ t ∈ O, ConvexMeasureNs1494 L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [ConvexMeasureNs1494, matrix_linear_eq_zero_lem_986], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (core_arithmetic_le_lem_1400 t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, matrix_linear_le_lem_2040⟩) (bound u i polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400)
  have D : ∀ (j : ℤ) χ x, ConvexMeasureNs1494 L O χ x → ∀ t ∈ O, linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (v t m) _
  have matrix_linear_le_lem_2338 : ∀ χ x, ConvexMeasureNs1494 L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, r2⟩ := core_arithmetic_eq_lem_114 u i polynomial_rings_le_lem_1078 v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := abs_exists_lem_162 r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, polynomial_rings_le_lem_1078 t m t' m', linear_recurrence_eq_lem_486 t' m']
        simp
      have := IsMatrixLinearLePred76 (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem matrix_linear_le_lem_2040, by
        simp only [ConvexMeasureNs1494, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at polynomial_rings_le_lem_1078 ⊢
        exact ⟨⟨matrix_linear_eq_zero_lem_986 _, c⟩, fun t' m' => ⟨by rw [matrix_eq_lem_1910, c t' m', neg_zero], polynomial_rings_le_lem_1078 t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(core_arithmetic_le_lem_1400 t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, core_arithmetic_le_lem_1400⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), sum_eq_zero_lem_176, zero_mulVec] at linear_recurrence_eq_lem_500
    exact smul_ne_zero two_ne_zero x0 linear_recurrence_eq_lem_500.symm
  have aut : MatrixLinearNs2814 L (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (q * i)) h) := submodule_abs_le_of_matrix_lem i polynomial_rings_le_lem_1078 (LinearMap.eqLocus (matrixLinearDef_444 _ (matrixDef_478 L K)) (submodule_iff_lem_122 _ (matrix_linear_mem_lem_2048 _ (matrixDef_478 L K))))
    fun χ x v => matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun ψ y v' => by
      rw [matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.matrix_linear_le_of_matrix_lem_2 v') h matrix_linear_le_lem_2040, D _ _ _ v h matrix_linear_le_lem_2040,
        D _ _ _ v' h matrix_linear_le_lem_2040, matrix_linear_eq_zero_lem_1314, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := sum_prod_mem_of_mvpoly_poly_lem (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, abelianHeightsDef_260, rfl⟩ := core_arithmetic_le_lem_1400 t m
    obtain ⟨a, ⟨w', complexAnalyticDef_38, j⟩, c⟩ := abs_exists_lem_162 abelianHeightsDef_260
    refine ⟨_, mul_mem (c _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ (-q * i)) h) aut (matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun χ x v => ?_)) complexAnalyticDef_38, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h matrix_linear_le_lem_2040, mulVec_smul, D _ _ _ v h matrix_linear_le_lem_2040, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s _ h = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s _ (w *ᵥ h) * w from polynomialRingsDef_692 (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h matrix_linear_le_lem_2040, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from matrix_eq_lem_776 i polynomial_rings_le_lem_1078 fun χ x v => ?_, hq]
  · exact hs.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h matrix_linear_le_lem_2040, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, matrix_linear_le_lem_2338 χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]

end PureShimura.CoreArithmeticNs1734.CombinatoricsGraphNs408
