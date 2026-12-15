module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFac
public import Proofs.MatrixLinear.MatrixLinearSaturationNsSaturationAbsExistsPred10

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev MatrixLinearNs2764 (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvpoly_poly_mem_lem_114 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ MatrixLinearNs2764 K y :=
  Algebra.subset_adjoin ⟨u, h, rfl⟩

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (MatrixLinearNs2764 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvpoly_poly_mem_lem_114 h⟩

variable (K) in
def ε (y : σ) : Polynomial (MatrixLinearNs2764 K y) →ₐ[MatrixLinearNs2764 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem poly_ne_lem : θ K y (X y) = Polynomial.X := by simp [θ]

theorem poly_eq_lem_254 {u : σ} (h : u ≠ y) : θ K y (X u) = Polynomial.C ⟨X u, mvpoly_poly_mem_lem_114 h⟩ := by simp [θ, h]

theorem poly_eq_lem_142 (a : MatrixLinearNs2764 K y) : θ K y a = Polynomial.C a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, hu, rfl⟩ := ha; exact poly_eq_lem_254 hu
  | algebraMap c => rw [AlgHom.commutes]; rfl
  | add a b ha hb iha ihb => rw [map_add, iha, ihb, ← map_add]; rfl
  | mul a b ha hb iha ihb => rw [map_mul, iha, ihb, ← map_mul]; rfl

omit [DecidableEq σ] in
theorem poly_eq_lem_100 : ε K y Polynomial.X = X y := Polynomial.aeval_X _

omit [DecidableEq σ] in
theorem mvpoly_poly_eq_lem_1474 (a : MatrixLinearNs2764 K y) : ε K y (Polynomial.C a) = a := Polynomial.aeval_C _ _

theorem mvpoly_poly_abs_eq_lem_4 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact (congrArg (ε K y) (poly_eq_lem_142 (algebraMap K (MatrixLinearNs2764 K y) c))).trans (mvpoly_poly_eq_lem_1474 _)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, map_mul, hP]
    by_cases h : u = y
    · rw [h, poly_ne_lem, poly_eq_lem_100]
    · rw [poly_eq_lem_254 h, mvpoly_poly_eq_lem_1474]

theorem mvpoly_poly_deriv_eq_lem_186 (f : Polynomial (MatrixLinearNs2764 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, mvpoly_poly_eq_lem_1474, poly_eq_lem_100, poly_eq_lem_142, poly_ne_lem]

theorem mvpoly_poly_deriv_eq_lem_212 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have : θ K y (C c) = Polynomial.C (algebraMap K (MatrixLinearNs2764 K y) c) := poly_eq_lem_142 (algebraMap K (MatrixLinearNs2764 K y) c)
    rw [pderiv_C, map_zero, this, Polynomial.derivative_C]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P u hP =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hP, Polynomial.derivative_mul]
    by_cases h : u = y
    · rw [h, poly_ne_lem, pderiv_X_self, map_one, Polynomial.derivative_X]
    · rw [poly_eq_lem_254 h, pderiv_X_of_ne h, map_zero, Polynomial.derivative_C]

theorem poly_supp_mem_lem (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ MatrixLinearNs2764 K y := by
  rw [monomial_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ c) (prod_mem fun u hu => pow_mem (mvpoly_poly_mem_lem_114 ?_) _)
  rw [Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem poly_eq_lem_98 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) = Polynomial.monomial (a y) ⟨monomial (a.erase y) c, poly_supp_mem_lem a c⟩ := by
  have : monomial a c = monomial (a.erase y) c * X y ^ a y := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
  rw [this, map_mul, map_pow, poly_ne_lem, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  exact poly_eq_lem_142 ⟨_, poly_supp_mem_lem a c⟩
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) : deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem supp_mem_lem_64 {a : CombinatoricsGraphNs4 dep} {γ : ℝ} (h : deg_ne_lem p ω a = γ) (c : K) : monomial a c ∈ submoduleAbsDef_16 p dep K ω γ := by
  classical
  refine supp_iff_lem_32.2 fun b hb => ?_
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

omit [DecidableEq ι] in
theorem sum_prod_mem_lem_84 {κ : Type} (s : Finset κ) {f : κ → CoreArithmeticNs16 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K ω (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact supp_mem_lem_64 (a := 0) (map_zero _) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_150 (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] in
theorem det_sum_mem_of_matrix_lem {n : ℕ} {M : Matrix (Fin n) (Fin n) (CoreArithmeticNs16 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ submoduleAbsDef_16 p dep K ω (r i - c k)) : M.det ∈ submoduleAbsDef_16 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs : ∑ i, (r i - c i) = ∑ i, (r (s i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp s r]
  rw [hs, Units.smul_def]
  exact zsmul_mem (sum_prod_mem_lem_84 _ fun i _ => h (s i) i) _

theorem coeff_mem_lem_10 {y : ConvexMeasureNs106 dep} {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (γ - k * (ω y.1.1 * val_iff_lem_160 p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [poly_eq_lem_98, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine supp_mem_lem_64 ?_ _
    rw [← supp_iff_lem_32.1 h a ha, ← hk, ← polynomial_rings_eq_lem_1690, eq_sub_iff_add_eq, ← witt_subspace_le_lem_1044, Finsupp.erase_add_single]
  · exact zero_mem _
end degree

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
