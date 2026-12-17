module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3
public import Proofs.Polynomial.PolyMatrixDet70

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev aux_sym_10349 (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem mvpoly_mem_lem_12 {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ aux_sym_10349 K y :=
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (aux_sym_10349 K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, mvpoly_mem_lem_12 h⟩

variable (K) in
def ε (y : σ) : Polynomial (aux_sym_10349 K y) →ₐ[aux_sym_10349 K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem poly_eq_lem_50 : θ K y (X y) = Polynomial.X := by simp [θ]

theorem poly_eq_lem_144 {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, mvpoly_mem_lem_12 h⟩ := by simp [θ, h]

theorem poly_eq_lem_93 (a : aux_sym_10349 K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] aux_sym_10349 K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, poly_eq_lem_144 u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem poly_eq_lem_62 : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem poly_eq_lem_116 (a : aux_sym_10349 K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem eq_of_mvpoly_lem_8 (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) poly_eq_lem_50).trans poly_eq_lem_62
  · exact (congrArg (ε K y) (poly_eq_lem_144 h)).trans (poly_eq_lem_116 _)

theorem eq_of_poly_lem_185 (f : Polynomial (aux_sym_10349 K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [poly_eq_lem_116, poly_eq_lem_93]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, poly_eq_lem_62, poly_eq_lem_50]

theorem mvpoly_poly_eq_lem_66 (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, poly_eq_lem_50]; ring
    · simp [hP, Polynomial.derivative_mul, poly_eq_lem_144 h, pderiv_X_of_ne h, mul_comm]

theorem aux_mem_lem_927 (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ aux_sym_10349 K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem poly_lem_44 (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, aux_mem_lem_927 a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (eq_of_poly_lem_185 _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem finsupp_eq_lem_38 (v : aux_sym_384 dep) (k : ℕ) :
    aux_sym_377 p ω (Finsupp.single v k) = k * (ω v.1.1 * aux_sym_3308 p v) := by
  simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem aux_mem_lem_1791 {a : aux_sym_87 dep} {γ : ℝ} (h : aux_sym_377 p ω a = γ) (c : K) :
    monomial a c ∈ submoduleDef_85 p dep K ω γ := by
  classical
  exact aux_iff_lem_956.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem sum_prod_mem_of_finset_lem_20 {κ : Type} (s : Finset κ) {f : κ → AuxStruct4 K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ submoduleDef_85 p dep K ω (g i)) : ∏ i ∈ s, f i ∈ submoduleDef_85 p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_mem_lem_1791 (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact aux_mem_lem_745 (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem det_sum_mem_of_matrix_lem {n : ℕ} {M : Matrix (Fin n) (Fin n) (AuxStruct4 K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ submoduleDef_85 p dep K ω (r i - c k)) : M.det ∈ submoduleDef_85 p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := sum_prod_mem_of_finset_lem_20 Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem coeff_mem_lem_3 {y : aux_sym_384 dep} {Q : AuxStruct4 K dep} {γ : ℝ} (h : Q ∈ submoduleDef_85 p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (γ - k * (ω y.1.1 * aux_sym_3308 p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [poly_lem_44, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine aux_mem_lem_1791 ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← finsupp_eq_lem_38, ← aux_lem_25787, Finsupp.erase_add_single]
    exact aux_iff_lem_956.1 h a ha
  · exact zero_mem _
end degree

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267
