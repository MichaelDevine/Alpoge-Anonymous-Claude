module
public import Proofs.MatrixLinear.MatrixLinearSaturationNsThetaMatrixLinearNs2764

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : ConvexMeasureNs106 dep}

theorem witt_subspace_eq_lem_924 (x : ConvexMeasureNs106 dep) (Q R : CoreArithmeticNs16 K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [deriv_prop_of_sum_lem_2 x (Q * R), deriv_prop_of_sum_lem_2 x Q, deriv_prop_of_sum_lem_2 x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem matrix_linear_mem_lem_208 (hy : y.1.2 + 1 = dep y.1.1) (x u : ConvexMeasureNs106 dep) :
    D p K (Finsupp.single x 1) (X u) ∈ MatrixLinearNs2764 K y := by
  refine supported_mono ?_ (supp_abs_eq_zero_lem x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem matrix_linear_mem_lem_2640 (hy : y.1.2 + 1 = dep y.1.1) (x : ConvexMeasureNs106 dep) {a : CoreArithmeticNs16 K dep} (ha : a ∈ MatrixLinearNs2764 K y) :
    D p K (Finsupp.single x 1) a ∈ MatrixLinearNs2764 K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact matrix_linear_mem_lem_208 hy x u
  | algebraMap c =>
    rw [deriv_prop_of_sum_lem_2]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [witt_subspace_eq_lem_924]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem deriv_eq_lem_146 (hy : y.1.2 + 1 = dep y.1.1) (Q : CoreArithmeticNs16 K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [deriv_prop_of_sum_lem_2, Finset.sum_eq_single y, (supp_abs_eq_zero_lem y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(supp_abs_eq_zero_lem y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (CoreArithmeticNs16 K dep)) : Polynomial (MatrixLinearNs2764 K y) →+ Polynomial (MatrixLinearNs2764 K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem matrix_linear_eq_of_poly_lem (E : Module.End K (CoreArithmeticNs16 K dep)) (f : Polynomial (MatrixLinearNs2764 K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem matrix_linear_eq_lem_9446 (E : Module.End K (CoreArithmeticNs16 K dep)) (i : ℕ) (Q : CoreArithmeticNs16 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, matrix_linear_eq_of_poly_lem, mvpoly_poly_abs_eq_lem_4, pow_succ', Module.End.mul_apply]

theorem matrix_linear_prop_lem_410 (hy : y.1.2 + 1 = dep y.1.1) (x : ConvexMeasureNs106 dep) : CoreArithmeticNs1322 (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [matrix_linear_eq_of_poly_lem, matrix_linear_eq_of_poly_lem, matrix_linear_eq_of_poly_lem, map_mul, witt_subspace_eq_lem_924, map_add, map_mul, map_mul, mvpoly_poly_deriv_eq_lem_186, mvpoly_poly_deriv_eq_lem_186]
  const a := ⟨⟨_, matrix_linear_mem_lem_2640 hy x a.2⟩, by rw [matrix_linear_eq_of_poly_lem, mvpoly_poly_eq_lem_1474]; exact poly_eq_lem_142 ⟨_, matrix_linear_mem_lem_2640 hy x a.2⟩⟩
  var := ⟨⟨_, matrix_linear_mem_lem_208 hy x y⟩, by rw [matrix_linear_eq_of_poly_lem, poly_eq_lem_100]; exact poly_eq_lem_142 ⟨_, matrix_linear_mem_lem_208 hy x y⟩⟩

theorem matrix_linear_mem_lem_1808 {ω : ι → ℝ} {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (I : CombinatoricsGraphNs4 dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ submoduleAbsDef_16 p dep K ω (γ - i * deg_ne_lem p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact witt_subspace_mem_lem_86 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_236 (hy : y.1.2 + 1 = dep y.1.1) : val_iff_lem_160 p y = 1 := by
  rw [val_iff_lem_160, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem matrix_linear_eq_lem_2286 {ω : ι → ℝ} {I J : CombinatoricsGraphNs4 dep} {k : ℕ} (h : absDef_436 p J = k • absDef_436 p I) :
    deg_ne_lem p ω J = k * deg_ne_lem p ω I := by
  rw [sum_eq_lem_1924, sum_eq_lem_1924, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem ideal_abs_exists_lem_30 (I : CombinatoricsGraphNs4 dep) (i : ℕ) {c : ℝ} (h : i * deg_ne_lem p 1 I ≤ c) (Q : CoreArithmeticNs16 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : CombinatoricsGraphNs4 dep, deg_ne_lem p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := submodule_le_lem_118 (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, matrix_eq_zero_lem_168, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (matrix_linear_eq_lem_2286 matrix_eq_zero_lem_168).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE h_exp_le_hyp_114 => exact add_mem hE h_exp_le_hyp_114
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem polynomial_rings_ne_zero_lem_2 [CharP K p] {y : ConvexMeasureNs106 dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : ConvexMeasureNs106 dep, val_iff_lem_160 p x * p = 1 ∧ ∀ Q : CoreArithmeticNs16 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [matrix_linear_eq_lem_7084 l j 1 hj]
    exact deriv_eq_lem_146 hy Q

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
