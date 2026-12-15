import Proofs.MatrixLinear.CoreArithmeticNs170Cont18
import Proofs.MatrixLinear.MatrixLinearNs1782DerivSumEq
import Proofs.MatrixLinear.MatrixLinearNs1782CombinatoricsGraphNs1064
import Proofs.ArtinGalois.MPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
open Matrix Polynomial CoreArithmeticNs170 CoreArithmeticNs3740.A Topology
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 Pair)
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A B : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {g h : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
def artinGaloisDef_132 : CoreArithmeticNs1920 m ℝ →ₐ[ℝ] CoreArithmeticNs1920 m ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
theorem matrix_inj_eq_lem_34 : Function.Injective (artinGaloisDef_132 (m := m)) := Matrix.map_injective (f := algebraMap ℝ ℂ) Complex.ofReal_injective
theorem matrix_eq_lem_1054 (σ : ℂ →+* ℂ) (c : CoreArithmeticNs1920 m ℚ) : (artinGaloisDef_132 (artin_galois_iff_lem_86 c)).map σ = artinGaloisDef_132 (artin_galois_iff_lem_86 c) := Matrix.ext fun i j => map_ratCast σ (c i j)
theorem matrix_linear_eq_lem_2196 (v : IsPolynomialRingsEqPred490 m ℂ) : artinGaloisDef_132 A *ᵥ star v = star (artinGaloisDef_132 A *ᵥ v) := funext fun i => by simp [artinGaloisDef_132, mulVec, dotProduct]
theorem matrix_linear_eq_lem_11190 (v : IsPolynomialRingsEqPred490 m ℝ) : artinGaloisDef_132 A *ᵥ (fun i => (v i : ℂ)) = fun i => ((A *ᵥ v) i : ℂ) := funext fun i => by simp [artinGaloisDef_132, mulVec, dotProduct]
theorem matrix_linear_eq_lem_9600 (c : CoreArithmeticNs1920 m ℚ) : (artinGaloisDef_132 (artin_galois_iff_lem_86 c)).rank = c.rank ∧ (artin_galois_iff_lem_86 c).rank = c.rank :=
  ⟨LT.M.matrix_linear_eq_of_matrix_lem_188 (algebraMap ℚ ℂ) c, LT.M.matrix_linear_eq_of_matrix_lem_188 (algebraMap ℚ ℝ) c⟩
theorem artinGaloisDef_56 {U : CoreArithmeticNs1920 m ℝ} (u : IsUnit U) (h : A * U = U * B) : A.rank = B.rank := by
  rw [← rank_mul_eq_left_of_isUnit_det U A ((isUnit_iff_isUnit_det U).1 u), h,
    rank_mul_eq_right_of_isUnit_det U B ((isUnit_iff_isUnit_det U).1 u)]
theorem mk {s : Finset ℂ} {P : ℂ → CoreArithmeticNs1920 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, MatrixLinearNs342 (artinGaloisDef_132 A) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0)
    {ε : ℂ → ℂ} (h : ∀ l ∈ s, ε l * ε l = -1) : ∃ u, (u ∈ Algebra.adjoin ℝ {A} ∧ u ^ 2 = -1) ∧
      ∀ l ∈ s, 0 < l.im → ∀ v, artinGaloisDef_132 A *ᵥ v = l • v → artinGaloisDef_132 u *ᵥ v = ε l • v := by
  obtain ⟨Q, k⟩ := rel (s := s) (ε := fun l => if 0 < l.im then ε l else starRingEnd ℂ (ε (starRingEnd ℂ l))) fun l a =>
    ⟨(hs l a).2.1, by rcases (hs l a).2.2.lt_or_gt with b | b <;> simp [b, b.not_gt]⟩
  have c : artinGaloisDef_132 (aeval A Q) = aeval (artinGaloisDef_132 A) (Q.map (algebraMap ℝ ℂ)) := by rw [aeval_map_algebraMap, aeval_algHom_apply]
  refine ⟨_, ⟨aeval_mem_adjoin_singleton ℝ A (p := Q), matrix_inj_eq_lem_34 ?_⟩, fun l a b v w => by rw [c, polynomial_rings_eq_lem_2052 w, k l a]; simp [b]⟩
  rw [map_pow, map_neg, map_one, c, ← map_pow, ← mul_one (aeval _ _), ← s1, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l a => ?_
  rw [ev (hs l a).1.1, eval_pow, k l a, ← neg_one_smul ℂ, sq]
  congr 1
  split_ifs
  exacts [h l a, by rw [← map_mul, h _ (hs l a).2.1, map_neg, map_one]]
variable (ρ) in
def matrixMatrixDef_14 : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 m ℂ := artinGaloisDef_132.toLinearMap ∘ₗ contDef_18 ρ
variable (ρ z y) in
def CoreArithmeticNs2466 : Set (CoreArithmeticNs1920 m ℂ) := {T ∈ Set.range (matrixMatrixDef_14 ρ) | Commute (artinGaloisDef_132 (matrixDef_326 ρ z y)) T}
variable (p : Pair D m ρ ψ a z t e)
include p
theorem matrix_linear_eq_lem_13958 (i) : Commute (artin_galois_iff_lem_86 (e i)) (artin_galois_iff_lem_86 a) := Commute.map (p.inv i).2.2.2.2.2.1.symm matrixDef_730
theorem subsetEqualIndicator (u : Lift ρ ψ a g A) : IsUnit A := .of_mul_eq_one _ (det_abs_eq_lem_8 p u).2.1
theorem matrix_linear_eventually_lem_2 (u : Lift ρ ψ a g A) {i} (h : B * A = A * artin_galois_iff_lem_86 (e i)) : Bᵀ * artin_galois_iff_lem_86 ψ = artin_galois_iff_lem_86 ψ * B := by
  refine (subsetEqualIndicator p u).mul_right_cancel (((isUnit_transpose A).2 (subsetEqualIndicator p u)).mul_left_cancel ?_)
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, h, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc Aᵀ, u.1, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, u.1]
  simpa only [map_mul, submodule_mem_lem_234, sum_eq_lem_954] using congrArg matrixDef_730 (p.inv i).2.2.2.2.1
theorem abs_exists_lem (i) (v : IsPolynomialRingsEqPred490 D.n ℝ) : Commute (combinatoricsGraphDef_26 ρ (artin_galois_iff_lem_86 (1 + t i) *ᵥ v)) (artin_galois_iff_lem_86 (e i)) := by
  refine (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (artin_galois_iff_lem_86 (e i)) ∘ₗ contDef_18 ρ)
    (LinearMap.mulLeft ℝ (artin_galois_iff_lem_86 (e i)) ∘ₗ contDef_18 ρ))).2 (Set.forall_mem_range.2 fun k => ?_) ((range_mulVecLin (artin_galois_iff_lem_86 (1 + t i))).le ⟨v, rfl⟩)
  have := Commute.map (((p.inv i).2.2.2.2.2.2 ((1 + t i).col k)).1 (funext fun j => congrFun₂
    (by rw [mul_add, mul_one, (p.inv i).2.1, add_comm] : t i * (1 + t i) = 1 + t i) j k)) matrixDef_730
  rwa [← sum_eq_lem_954, sum_eq_lem_2360] at this
theorem matrix_linear_exists_lem_22 (hy : y ∈ D.X) (absMeasurableDef : ∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) (x : IsPolynomialRingsEqPred490 D.n ℝ) : ∃ (w : Fin 2 → _) (k : _),
    x = w 0 + w 1 + k ∧ (∀ i, Commute (combinatoricsGraphDef_26 ρ (w i)) (artin_galois_iff_lem_86 (e i))) ∧ Commute (combinatoricsGraphDef_26 ρ k) (matrixDef_326 ρ z y) := by
  have top : LinearMap.range (artin_galois_iff_lem_86 (1 + t 0)).mulVecLin ⊔ LinearMap.range (artin_galois_iff_lem_86 (1 + t 1)).mulVecLin ⊔
      LinearMap.range (1 + ad D.L ℝ y ^ 2).mulVecLin = ⊤ := by
    by_contra n
    obtain ⟨φ, linear_recurrence_eq_lem_96, f⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have d := L.det_ne_zero_lem_14 (R := ℝ) (L.matrix_linear_mem_lem_2604 hy)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) fun i => φ (Pi.single i 1)
    have integralDef_28 : ∀ x, φ x = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [core_arithmetic_eq_lem_15176, dotProduct]
    have k : ∀ M : CoreArithmeticNs1920 D.n ℝ, (∀ x, (M *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ M *ᵥ v) → (∀ x, φ ((1 + M) *ᵥ x) = 0) →
        M *ᵥ v = -v := fun M s h => eq_neg_of_add_eq_zero_right (eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero _ fun x => by
      rw [dotProduct_comm, mulVec_add, dotProduct_add, ← s, ← add_dotProduct, ← integralDef_28, ← h x, add_mulVec, one_mulVec]))
    simp only [sup_le_iff] at f
    refine linear_recurrence_eq_lem_96 (LinearMap.ext fun x => ?_)
    rw [integralDef_28, absMeasurableDef v ⟨-(ad D.L ℝ y *ᵥ v), ?_⟩ fun i => k (artin_galois_iff_lem_86 (t i)) (fun x => ?_) fun x => ?_]
    · simp
    · rw [mulVecLin_apply, mulVec_neg, mulVec_mulVec, ← sq, k _ (fun x => by
        rw [sq, ← mulVec_mulVec, L.matrix_eq_lem_1636, L.matrix_eq_lem_1636, neg_neg, mulVec_mulVec v]) fun x => f.2 ⟨x, rfl⟩, neg_neg]
    · have s : artin_galois_iff_lem_86 (t i) * artin_galois_iff_lem_86 (t i) = 1 := by rw [sum_eq_lem_954, ← map_mul, (p.inv i).2.1, map_one]
      have c : ∀ x, ad D.L ℝ (artin_galois_iff_lem_86 (t i) *ᵥ x) = artin_galois_iff_lem_86 (t i) * ad D.L ℝ x * artin_galois_iff_lem_86 (t i) := fun x => by
        rw [show artin_galois_iff_lem_86 (t i) * ad D.L ℝ x = ad D.L ℝ (artin_galois_iff_lem_86 (t i) *ᵥ x) * artin_galois_iff_lem_86 (t i) from L.submodule_abs_mem_lem_16 (p.inv i).1.2.2 x, mul_assoc, s, mul_one]
      rw [L.matrix_linear_eq_lem_12614, L.matrix_linear_eq_lem_12614, c, c, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
    · rw [sum_eq_lem_954, ← map_one matrixDef_730, ← map_add]
      fin_cases i
      exacts [f.1.1 ⟨x, rfl⟩, f.1.2 ⟨x, rfl⟩]
  obtain ⟨_, h, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := x)))
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  refine ⟨![_, _], _, rfl, Fin.forall_fin_two.2 ⟨abs_exists_lem p 0 u, abs_exists_lem p 1 v⟩, matrix_linear_eq_lem_7920 p (matrix_linear_eq_lem_3282 p _) (sub_eq_zero.1 ((sum_eq_lem_454 p y _).symm.trans ?_)).symm⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_add, mul_one, ← pow_succ', (L.matrix_linear_mem_lem_2604 hy).1, add_neg_cancel, zero_mulVec, complex_analytic_eq_lem_734, map_zero]
theorem matrix_linear_eq_zero_lem_1262 (k : MatrixLinearProductsNs ρ ψ z y) {c : ℝ} (c0 : c ≠ 0) {v : IsPolynomialRingsEqPred490 m ℝ} (h : artin_galois_iff_lem_86 a *ᵥ v = c • v) : v = 0 := by_contra fun n => by
  have := k.dotProduct_mulVec_pos n
  have s : (artin_galois_iff_lem_86 a *ᵥ v) ⬝ᵥ (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z y) *ᵥ v = -(v ⬝ᵥ (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z y) *ᵥ artin_galois_iff_lem_86 a *ᵥ v) := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, matrix_linear_eq_lem_2466 p, neg_mul, mul_assoc,
      (matrix_linear_mem_lem_486 p (.refl _) (matrix_linear_eq_lem_3282 p y).symm).eq, mul_assoc, neg_mulVec, dotProduct_neg]
  rw [h, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, self_eq_neg, mul_eq_zero] at s
  exact this.ne' (s.resolve_left c0)
theorem artin_galois_exists_of_submodule_lem (hy : y ∈ D.X) (u : g ∈ CoreArithmeticNs4008 D) (v : g *ᵥ y = y) : ∃ B, Lift ρ ψ a g B ∧ artinGaloisDef_132 B ∈ Submonoid.closure (exp '' CoreArithmeticNs2466 ρ z y) := by
  refine linear_recurrence_le_lem_38 (P := fun g => ∃ B, Lift ρ ψ a g B ∧ artinGaloisDef_132 B ∈ Submonoid.closure (exp '' CoreArithmeticNs2466 ρ z y)) ((mvpolyPolySumDef D).2.2.2.2 y hy).2.1
    (Set.sep_subset _ _) ⟨matrix_linear_mem_lem_1212, one_mulVec _⟩ (((contDef_18 ρ).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).eventually
    (core_arithmetic_eq_lem_236 (matrixDef_326 ρ z y))) (fun g a x o b => ?_) ⟨1, core_arithmetic_eq_lem_198, by rw [map_one]; exact one_mem _⟩ g ⟨u, v⟩
  have c : Commute (matrixDef_326 ρ z y) (combinatoricsGraphDef_26 ρ x) := o (by
    have := matrix_linear_eq_lem_866 p (matrix_linear_eq_lem_616 p x) y
    rw [show exp (ad D.L ℝ x) *ᵥ y = y by simpa only [← mulVec_mulVec, a.2] using b.2] at this; exact this.symm)
  have k : ∀ x, Commute (matrixDef_326 ρ z y) (combinatoricsGraphDef_26 ρ x) → artinGaloisDef_132 (exp (combinatoricsGraphDef_26 ρ x)) ∈ Submonoid.closure (exp '' CoreArithmeticNs2466 ρ z y) := fun x c => by
    open scoped Matrix.Norms.Operator in
    exact Submonoid.subset_closure ⟨_, ⟨⟨x, rfl⟩, c.map artinGaloisDef_132⟩,
      (NormedSpace.map_exp artinGaloisDef_132 artinGaloisDef_132.toLinearMap.continuous_of_finiteDimensional _).symm⟩
  exact ⟨fun ⟨_, u, v⟩ => ⟨_, matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p x) u, by rw [map_mul]; exact mul_mem (k x c) v⟩, fun ⟨_, u, v⟩ => ⟨_, by
    simpa only [← mul_assoc, L.matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (L.core_arithmetic_eq_lem_19690 (ad D.L ℝ x)), one_mul] using matrix_linear_eq_lem_102 (matrix_linear_eq_lem_616 p (-x)) u, by
    rw [map_mul]; exact mul_mem (k _ (by rw [complex_analytic_eq_lem_734, map_neg]; exact c.neg_right)) v⟩⟩
theorem sum_eq_lem_20 (hy : y ∈ D.X) (ty : ∀ i, coreArithmeticDef_224 (t i) y = y) (absMeasurableDef : ∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) {s : Finset ℂ}
    {P : ℂ → CoreArithmeticNs1920 m ℂ} (s1 : ∑ l ∈ s, P l = 1) (hs : ∀ l ∈ s, MatrixLinearNs342 (artinGaloisDef_132 (artin_galois_iff_lem_86 a)) l (P l) ∧ ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l') {l₀ l : ℂ}
    (h₀ : l₀ ∈ s) (d : ∀ i, (artinGaloisDef_132 (matrixDef_326 ρ z y) * (P l₀ * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)))).trace ≠ (artinGaloisDef_132 (matrixDef_326 ρ z y) * (P l₀ * artinGaloisDef_132 (artin_galois_iff_lem_86 (e (i + 1))))).trace)
    (i) (h : l ∈ s) : ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' CoreArithmeticNs2466 ρ z y), Commute B (artinGaloisDef_132 (artin_galois_iff_lem_86 a)) → ∃ v, v ≠ 0 ∧
      artinGaloisDef_132 (artin_galois_iff_lem_86 a) *ᵥ v = l • v ∧ artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) *ᵥ v = v ∧ artinGaloisDef_132 (matrixDef_326 ρ z y) *ᵥ v = ε • v ∧ artinGaloisDef_132 (artin_galois_iff_lem_86 (e (i + 1))) *ᵥ B *ᵥ v = 0 := by
  have complexAnalyticDef_42 : ∀ i, artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) = artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) := fun i => by rw [← map_mul, sum_eq_lem_954, ← map_mul, (p.inv i).2.2.2.1]
  have combinatorics_graph_eq_lem_5482 := fun l h i => (hs l h).1.polynomialRingsDef_124 ((matrix_linear_eq_lem_13958 p i).map artinGaloisDef_132)
  have id : ∀ l ∈ s, ∀ i, P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) * (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i))) = P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) := fun l h i => by
    rw [(combinatorics_graph_eq_lem_5482 l h i).mul_mul_mul_comm, complexAnalyticDef_42, (hs l h).1.mul (hs l h).1]
  have mv : ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, ∀ i, (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i))).map σ = P l' * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)) := fun l' h' =>
    ((hs l h).2 l' h').imp fun σ k i => by
      subst k; rw [Matrix.map_mul, matrix_eq_lem_1054, ((hs l h).1.map σ (matrix_eq_lem_1054 σ a)).eq (hs _ h').1]
  have tr : ∀ i, (s.card : ℂ) * (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i))).trace = (e 0).rank := fun i => by
    rw [show (e 0).rank = (e i).rank by fin_cases i; exacts [rfl, p.cross.1], ← (matrix_linear_eq_lem_9600 _).1, ← matrix_linear_exists_lem_1406 (complexAnalyticDef_42 i), ← nsmul_eq_mul,
      ← Finset.sum_const]
    conv_rhs => rw [← one_mul (artinGaloisDef_132 _), ← s1, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun l' h' => by
      obtain ⟨σ, k⟩ := mv l' h'
      rw [matrix_linear_exists_lem_1406 (id l h i), matrix_linear_exists_lem_1406 (id l' h' i), ← k, LT.M.matrix_linear_eq_of_matrix_lem_188]
  have matrix_linear_eq_lem_534 : ∀ i, Commute (matrixDef_326 ρ z y) (artin_galois_iff_lem_86 (e i)) := fun i => (matrix_linear_eq_lem_7920 p (matrix_linear_eq_lem_13958 p i) (by
    have := (abs_exists_lem p i ((2 : ℝ)⁻¹ • y)).symm
    rwa [sum_eq_lem_954 (1 + _), map_add, map_one, mulVec_smul, add_mulVec, one_mulVec, show matrixDef_730 (t i) *ᵥ y = y from ty i, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero] at this)).symm
  have cp : ∀ l ∈ s, ∀ i T, Commute T (artin_galois_iff_lem_86 a) → Commute T (artin_galois_iff_lem_86 (e i)) → Commute (artinGaloisDef_132 T) (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i))) := fun l h i T u v =>
    ((hs l h).1.polynomialRingsDef_124 (u.map artinGaloisDef_132)).mul_right (v.map artinGaloisDef_132)
  have ja := (matrix_linear_eq_lem_7920 p (.refl _) (matrix_linear_eq_lem_3282 p y).symm).symm
  obtain ⟨σ, k⟩ := mv l₀ h₀
  have V := matrix_det_eq_lem_252 (matrixMatrixDef_14 ρ) (fun x y => ⟨_, (congrArg artinGaloisDef_132 (sum_eq_lem_454 p x y)).trans (by rw [map_sub, map_mul, map_mul]; rfl)⟩) σ
    (fun k => by change (artinGaloisDef_132 (combinatoricsGraphDef_26 ρ _)).map σ = artinGaloisDef_132 (combinatoricsGraphDef_26 ρ _); rw [submodule_mem_lem_64, matrix_eq_lem_1054]) (id l h i) (id l h (i + 1))
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h)) ((tr i).trans (tr _).symm)) (j := artinGaloisDef_132 (matrixDef_326 ρ z y))
  simp only [k] at V
  obtain ⟨ε, e1, e2⟩ := TensorLiouvilleStruct26 (S := CoreArithmeticNs2466 ρ z y) (fun _ ⟨⟨x, u⟩, v⟩ => ⟨v, fun t => ⟨⟨t • x, u ▸ map_smul _ t x⟩, v.smul_right t⟩⟩) (id l h i)
    (cp l h i _ ja (matrix_linear_eq_lem_534 i)) (by
      rw [← (combinatorics_graph_eq_lem_5482 l h i).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sq, show matrixDef_326 ρ z y ^ 2 * _ = _ from (p.two i y hy (ty i)).1,
        map_neg, neg_mul]) (cp l h _ _ ja (matrix_linear_eq_lem_534 _)) fun B b => V (cp l₀ h₀ _ _ ja (matrix_linear_eq_lem_534 _)) (cp l₀ h₀ _ _ ja (matrix_linear_eq_lem_534 _)) (d i) (fun x => by
      obtain ⟨w, c, rfl, u, v⟩ := matrix_linear_exists_lem_22 p hy absMeasurableDef x
      exact ⟨w (i + 1), c, w i, by fin_cases i <;> simp <;> abel, cp l₀ h₀ _ _ (matrix_linear_eq_lem_3282 p _) (u _), v.map artinGaloisDef_132,
        cp l₀ h₀ _ _ (matrix_linear_eq_lem_3282 p _) (u _)⟩) B (Submonoid.closure_mono (Set.image_mono (Set.sep_subset _ _)) b)
  refine ⟨ε, e1, fun B b c => (e2 B b).imp fun v ⟨v0, v1, v2, v3⟩ => ⟨v0, ?_, ?_, v2, ?_⟩⟩
  · rw [← v1, mulVec_mulVec, ← mul_assoc, (hs l h).1.1, smul_mul_assoc, smul_mulVec]
  · rw [← v1, mulVec_mulVec, ← (combinatorics_graph_eq_lem_5482 l h i).eq, ← mul_assoc, complexAnalyticDef_42]
  · rwa [← (combinatorics_graph_eq_lem_5482 l h _).eq, ← mulVec_mulVec, mulVec_mulVec v, ← ((hs l h).1.polynomialRingsDef_124 c).eq, ← mulVec_mulVec, ← v1, mulVec_mulVec v,
      ← mul_assoc, (hs l h).1.mul (hs l h).1, v1] at v3
end PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
