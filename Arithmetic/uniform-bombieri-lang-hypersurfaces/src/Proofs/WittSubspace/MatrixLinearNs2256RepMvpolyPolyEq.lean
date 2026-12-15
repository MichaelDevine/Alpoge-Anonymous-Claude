module
public import Proofs.MatrixLinear.MatrixLinearNs2256PointsMatrixLinearEq
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_lem_1694 [Infinite K] {P Q : CoreArithmeticNs16 K dep} (h : ∀ y : ArtinGaloisNs1088 p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : ArtinGaloisNs1088 p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : CombinatoricsGraphNs4 dep →₀ E}

def matrix_linear_eq_of_mvpoly_poly_lem_274 (t : CombinatoricsGraphNs4 dep →₀ E) (φ : Module.Dual K E) : CoreArithmeticNs16 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_nat_deg_le_lem_106 (φ : Module.Dual K E) (I : CombinatoricsGraphNs4 dep) : (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ).coeff I = φ (t I) := by
  classical
  rw [matrix_linear_eq_of_mvpoly_poly_lem_274, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem prime_supp_subset_lem (φ : Module.Dual K E) : (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeff_nat_deg_le_lem_106] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_148 (φ : Module.Dual K E) (y : ArtinGaloisNs1088 p ι K) : ev K dep y (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = φ (val t y) := by
  rw [supp_coeff_mem_of_witt_lem y _ (prime_supp_subset_lem φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_nat_deg_le_lem_106, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem inj_supp_coeff_exists_lem (y : ArtinGaloisNs1088 p ι K) : ArtinGaloisNs1088.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [ArtinGaloisNs1088.map]

theorem convex_measure_prop_lem_20 {A : Type} [CommRing A] (t : CombinatoricsGraphNs4 dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : CoreArithmeticNs16 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : CoreArithmeticNs16 A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem witt_subspace_eq_lem_2066 (h : MatrixLinearCommNs p K t) (φ : Module.Dual K E) (y : ArtinGaloisNs1088 p ι K) :
    mvpoly_poly_eq_lem_4 dep K y (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = matrix_linear_eq_of_mvpoly_poly_lem_274 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  mvpoly_poly_eq_lem_1694 (p := p) fun x => by
    rw [witt_subspace_eq_lem_2376, inj_supp_coeff_exists_lem, witt_subspace_eq_lem_148, witt_subspace_eq_lem_148, h.add]
    rfl

theorem witt_subspace_eq_lem_2802 (h : MatrixLinearCommNs p K t) (φ : Module.Dual K E) (J : CombinatoricsGraphNs4 dep) :
    D p K J (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = matrix_linear_eq_of_mvpoly_poly_lem_274 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  mvpoly_poly_eq_lem_1694 (p := p) fun y => by
    rw [← coeff_eq_lem_68, witt_subspace_eq_lem_2066 h, coeff_nat_deg_le_lem_106, witt_subspace_eq_lem_148]
    rfl

theorem supp_sum_mem_lem_2 (h : MatrixLinearCommNs p K t) (I J : CombinatoricsGraphNs4 dep) : t I * t J = ∑ L ∈ t.support, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_sum_mem_of_supp_lem_2 (p := p) I J (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) (prime_supp_subset_lem φ)
  rw [witt_subspace_eq_lem_2802 h, coeff_nat_deg_le_lem_106] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_nat_deg_le_lem_106, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem witt_subspace_mem_lem_48 {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (I : CombinatoricsGraphNs4 dep) (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 γ) :
    D p K I Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 (γ - deg_ne_lem p 1 I) := by
  refine supp_iff_lem_40.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := supp_exists_lem_6 ha
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 b = deg_ne_lem p 1 a + deg_ne_lem p 1 I := by
    rw [← witt_subspace_le_lem_1044, sum_eq_lem_1924, sum_eq_lem_1924, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [absDef_436, map_add, Pi.add_apply]
  have := supp_iff_lem_40.mp h b hb
  linarith

theorem witt_subspace_mem_lem_592 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) (h : Q ∈ submoduleDef_258 p dep K N) : D p K I Q ∈ submoduleDef_258 p dep K N := by
  refine supp_iff_lem_40.mpr fun a ha => ?_
  have h1 := supp_iff_lem_40.mp (witt_subspace_mem_lem_48 I h) a ha
  have h2 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  linarith

theorem witt_subspace_eq_zero_lem_238 {N : ℝ} {I : CombinatoricsGraphNs4 dep} (hI : N < deg_ne_lem p 1 I) {Q : CoreArithmeticNs16 K dep} (h : Q ∈ submoduleDef_258 p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := supp_iff_lem_40.mp (witt_subspace_mem_lem_48 I h) a ha
  have h2 : 0 ≤ deg_ne_lem p 1 a := witt_subspace_le_lem_98 (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def matrixDef_8 (N : ℝ) : CombinatoricsGraphNs4 dep →₀ Module.End K (submoduleDef_258 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (witt_subspace_mem_lem_592 I)) <|
    (abs_le_lem_1396 (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (witt_subspace_eq_zero_lem_238 (not_le.mp hlt) Q.2))

theorem witt_subspace_eq_lem_1750 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (Q : submoduleDef_258 p dep K N) : (matrixDef_8 p dep K N I Q : CoreArithmeticNs16 K dep) = D p K I Q := rfl

theorem witt_subspace_eq_lem_2280 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (k : ℕ) (Q : submoduleDef_258 p dep K N) :
    ((matrixDef_8 p dep K N I ^ k) Q : CoreArithmeticNs16 K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, witt_subspace_eq_lem_1750, ih]

theorem witt_subspace_eq_lem_3506 {N : ℝ} (y : ArtinGaloisNs1088 p ι K) (Q : submoduleDef_258 p dep K N) :
    (val (matrixDef_8 p dep K N) y Q : CoreArithmeticNs16 K dep) = mvpoly_poly_eq_lem_4 dep K y Q := by
  have hs : (core_arithmetic_eq_of_prime_lem_4 p dep K (Q : CoreArithmeticNs16 K dep)).support ⊆ (matrixDef_8 p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← coeff_eq_lem_280, ← witt_subspace_eq_lem_1750] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [mvpoly_poly_eq_lem_4, add_comm, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [witt_subspace_eq_lem_1172, ← algebraMap_eq, matrix_linear_eq_lem_12108, LinearMap.smul_apply, Submodule.coe_smul, witt_subspace_eq_lem_1750, mul_comm,
    Algebra.smul_def]

theorem witt_subspace_prop_lem_204 (N : ℝ) : MatrixLinearCommNs p K (matrixDef_8 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [witt_subspace_eq_lem_1750, witt_subspace_eq_lem_1384]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, witt_subspace_eq_lem_3506, witt_subspace_eq_lem_3506, witt_subspace_eq_lem_3506, artin_galois_eq_zero_lem_142])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem witt_subspace_mem_lem_108 (Q : CoreArithmeticNs16 K dep) : ∃ N : ℝ, Q ∈ submoduleDef_258 p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (deg_ne_lem p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : deg_ne_lem p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
