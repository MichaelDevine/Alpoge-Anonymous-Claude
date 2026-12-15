module
public import Proofs.MatrixLinear.MatrixLinearSaturationNsThetaMatrixLinearNs2764Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : ConvexMeasureNs106 dep}

theorem witt_subspace_eq_lem_924 (x : ConvexMeasureNs106 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [deriv_prop_of_sum_lem_2 x (Q * R), deriv_prop_of_sum_lem_2 x Q, deriv_prop_of_sum_lem_2 x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem matrix_linear_mem_lem_208 (hy : y.1.2 + 1 = dep y.1.1) (x u : ConvexMeasureNs106 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ MatrixLinearNs2764 K y := by
  refine supported_mono ?_ (supp_abs_eq_zero_lem x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem matrix_linear_mem_lem_2640 (hy : y.1.2 + 1 = dep y.1.1) (x : ConvexMeasureNs106 dep) {a : CoreArithmeticNs16 K dep}
    (ha : a ∈ MatrixLinearNs2764 K y) : D p K (Finsupp.single x 1) a ∈ MatrixLinearNs2764 K y := by
  have h1 := witt_subspace_eq_lem_924 (p := p) x (1 : CoreArithmeticNs16 K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact matrix_linear_mem_lem_208 hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [witt_subspace_eq_lem_924]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem deriv_eq_lem_146 (hy : y.1.2 + 1 = dep y.1.1) (Q : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [deriv_prop_of_sum_lem_2, Fintype.sum_eq_single y, (supp_abs_eq_zero_lem y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((supp_abs_eq_zero_lem y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (CoreArithmeticNs16 K dep)) : Polynomial (MatrixLinearNs2764 K y) →+ Polynomial (MatrixLinearNs2764 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem matrix_linear_eq_of_poly_lem (E : Module.End K (CoreArithmeticNs16 K dep)) (f : Polynomial (MatrixLinearNs2764 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem matrix_linear_eq_lem_9446 (E : Module.End K (CoreArithmeticNs16 K dep)) (i : ℕ) (Q : CoreArithmeticNs16 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [matrix_linear_eq_of_poly_lem, mvpoly_poly_abs_eq_lem_4]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem matrix_linear_prop_lem_410 (hy : y.1.2 + 1 = dep y.1.1) (x : ConvexMeasureNs106 dep) :
    CoreArithmeticNs1322 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [matrix_linear_eq_of_poly_lem, map_mul, witt_subspace_eq_lem_924, map_add, mvpoly_poly_deriv_eq_lem_186]
  const a := ⟨⟨_, matrix_linear_mem_lem_2640 hy x a.2⟩, by rw [matrix_linear_eq_of_poly_lem, mvpoly_poly_eq_lem_1474]; exact poly_eq_lem_142 ⟨_, _⟩⟩
  var := ⟨⟨_, matrix_linear_mem_lem_208 hy x y⟩, by rw [matrix_linear_eq_of_poly_lem, poly_eq_lem_100]; exact poly_eq_lem_142 ⟨_, _⟩⟩

theorem matrix_linear_mem_lem_1808 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (I : CombinatoricsGraphNs4 dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ submoduleAbsDef_16 p dep K ω (γ - i * deg_ne_lem p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * deg_ne_lem p ω I = γ - i * deg_ne_lem p ω I - deg_ne_lem p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact witt_subspace_mem_lem_86 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_236 (hy : y.1.2 + 1 = dep y.1.1) : val_iff_lem_160 p y = 1 := by
  rw [val_iff_lem_160, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem matrix_linear_eq_lem_2286 {ω : ι → ℝ} {I J : CombinatoricsGraphNs4 dep} {k : ℕ} (h : absDef_436 p J = k • absDef_436 p I) :
    deg_ne_lem p ω J = k * deg_ne_lem p ω I := by
  rw [sum_eq_lem_1924, sum_eq_lem_1924, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem ideal_abs_exists_lem_30 (I : CombinatoricsGraphNs4 dep) (i : ℕ) {c : ℝ} (h : i * deg_ne_lem p 1 I ≤ c) (Q : CoreArithmeticNs16 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : CombinatoricsGraphNs4 dep, absDef_436 p J = i • absDef_436 p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, matrix_eq_zero_lem_168, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (matrix_linear_eq_lem_2286 matrix_eq_zero_lem_168).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (submodule_le_lem_118 (p := p) (K := K) I i)

theorem polynomial_rings_ne_zero_lem_2 [CharP K p] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : ConvexMeasureNs106 dep, val_iff_lem_160 p x * p = 1 ∧
      ∀ Q : CoreArithmeticNs16 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← prime_eq_lem_236 (p := p) hy]
    simp only [val_iff_lem_160, div_mul_eq_mul_div, ← pow_succ]
  · rw [matrix_linear_eq_lem_7084 l j 1 hj]
    exact deriv_eq_lem_146 hy Q

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
