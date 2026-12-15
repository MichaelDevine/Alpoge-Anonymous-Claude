module
public import Proofs.MatrixLinear.WittSubspaceNs1048CommWittSubspaceFacPart2
public import Proofs.MatrixLinear.MatrixLinearSaturationNsSaturationAbsExistsPred10Part2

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
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (MatrixLinearNs2764 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvpoly_poly_mem_lem_114 h⟩

variable (K) in
def ε (y : σ) : Polynomial (MatrixLinearNs2764 K y) →ₐ[MatrixLinearNs2764 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem poly_ne_lem : θ K y (X y) = Polynomial.X := by simp [θ]

theorem poly_eq_lem_254 {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, mvpoly_poly_mem_lem_114 h⟩ := by simp [θ, h]

theorem poly_eq_lem_142 (a : MatrixLinearNs2764 K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] MatrixLinearNs2764 K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, poly_eq_lem_254 u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem poly_eq_lem_100 : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem mvpoly_poly_eq_lem_1474 (a : MatrixLinearNs2764 K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem mvpoly_poly_abs_eq_lem_4 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) poly_ne_lem).trans poly_eq_lem_100
  · exact (congrArg (ε K y) (poly_eq_lem_254 h)).trans (mvpoly_poly_eq_lem_1474 _)

theorem mvpoly_poly_deriv_eq_lem_186 (f : Polynomial (MatrixLinearNs2764 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [mvpoly_poly_eq_lem_1474, poly_eq_lem_142]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, poly_eq_lem_100, poly_ne_lem]

theorem mvpoly_poly_deriv_eq_lem_212 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, poly_ne_lem]; ring
    · simp [hP, Polynomial.derivative_mul, poly_eq_lem_254 h, pderiv_X_of_ne h, mul_comm]

theorem poly_supp_mem_lem (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ MatrixLinearNs2764 K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem poly_eq_lem_98 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, poly_supp_mem_lem a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (mvpoly_poly_deriv_eq_lem_186 _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem polynomial_rings_eq_lem_1690 (v : ConvexMeasureNs106 dep) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem supp_mem_lem_64 {a : CombinatoricsGraphNs4 dep} {γ : ℝ} (h : deg_ne_lem p ω a = γ) (c : K) :
    monomial a c ∈ submoduleAbsDef_16 p dep K ω γ := by
  classical
  exact supp_iff_lem_32.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem sum_prod_mem_lem_84 {κ : Type} (s : Finset κ) {f : κ → CoreArithmeticNs16 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ submoduleAbsDef_16 p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact supp_mem_lem_64 (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact witt_subspace_mem_lem_150 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem det_sum_mem_of_matrix_lem {n : ℕ} {M : Matrix (Fin n) (Fin n) (CoreArithmeticNs16 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ submoduleAbsDef_16 p dep K ω (r i - c k)) : M.det ∈ submoduleAbsDef_16 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := sum_prod_mem_lem_84 Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem coeff_mem_lem_10 {y : ConvexMeasureNs106 dep} {Q : CoreArithmeticNs16 K dep} {γ : ℝ} (h : Q ∈ submoduleAbsDef_16 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K ω (γ - k * (ω y.1.1 * val_iff_lem_160 p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [poly_eq_lem_98, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine supp_mem_lem_64 ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← polynomial_rings_eq_lem_1690, ← witt_subspace_le_lem_1044, Finsupp.erase_add_single]
    exact supp_iff_lem_32.1 h a ha
  · exact zero_mem _
end degree

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs
