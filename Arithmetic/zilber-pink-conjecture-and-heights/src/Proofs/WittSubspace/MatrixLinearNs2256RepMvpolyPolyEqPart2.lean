module
public import Proofs.WittSubspace.MatrixLinearNs2256PointsMatrixLinearEq
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem mvpoly_poly_eq_lem_1694 [Infinite K] {P Q : CoreArithmeticNs16 K dep} (h : ∀ y : ArtinGaloisNs1088 p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : ArtinGaloisNs1088 p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : ConvexMeasureNs106 dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : CombinatoricsGraphNs4 dep →₀ E}

def matrix_linear_eq_of_mvpoly_poly_lem_274 (t : CombinatoricsGraphNs4 dep →₀ E) (φ : Module.Dual K E) : CoreArithmeticNs16 K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_nat_deg_le_lem_106 (φ : Module.Dual K E) (I : CombinatoricsGraphNs4 dep) : (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ).coeff I = φ (t I) := by
  classical
  rw [matrix_linear_eq_of_mvpoly_poly_lem_274, coeff_sum, Finset.sum_eq_single I (fun J _ matrix_eq_zero_lem_168 => by rw [coeff_monomial, if_neg matrix_eq_zero_lem_168])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem prime_supp_subset_lem (φ : Module.Dual K E) : (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, coeff_nat_deg_le_lem_106, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_148 (φ : Module.Dual K E) (y : ArtinGaloisNs1088 p ι K) : ev K dep y (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = φ (val t y) := by
  rw [matrix_linear_eq_of_mvpoly_poly_lem_274, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem inj_supp_coeff_exists_lem (y : ArtinGaloisNs1088 p ι K) : ArtinGaloisNs1088.map (algebraMap K K) y = y := by
  funext l
  simp only [ArtinGaloisNs1088.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem convex_measure_prop_lem_20 {A : Type} [CommRing A] (t : CombinatoricsGraphNs4 dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : CoreArithmeticNs16 A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ matrix_eq_zero_lem_168 => by rw [coeff_monomial, if_neg matrix_eq_zero_lem_168])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem witt_subspace_eq_lem_2066 (h : MatrixLinearCommNs p K t) (φ : Module.Dual K E) (y : ArtinGaloisNs1088 p ι K) :
    mvpoly_poly_eq_lem_4 dep K y (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = matrix_linear_eq_of_mvpoly_poly_lem_274 t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  mvpoly_poly_eq_lem_1694 (p := p) fun x => by
    simp only [witt_subspace_eq_lem_2376, inj_supp_coeff_exists_lem, witt_subspace_eq_lem_148, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem witt_subspace_eq_lem_2802 (h : MatrixLinearCommNs p K t) (φ : Module.Dual K E) (J : CombinatoricsGraphNs4 dep) :
    D p K J (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) = matrix_linear_eq_of_mvpoly_poly_lem_274 t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  mvpoly_poly_eq_lem_1694 (p := p) fun y => by
    simp only [← coeff_eq_lem_68, witt_subspace_eq_lem_2066 h, coeff_nat_deg_le_lem_106, witt_subspace_eq_lem_148, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem supp_sum_mem_lem_2 (h : MatrixLinearCommNs p K t) (I J : CombinatoricsGraphNs4 dep) :
    t I * t J = ∑ L ∈ t.support, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := coeff_sum_mem_of_supp_lem_2 (p := p) I J (matrix_linear_eq_of_mvpoly_poly_lem_274 t φ) (prime_supp_subset_lem φ)
  simp only [witt_subspace_eq_lem_2802 h, coeff_nat_deg_le_lem_106, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem witt_subspace_mem_lem_48 {γ : ℝ} {Q : CoreArithmeticNs16 K dep} (I : CombinatoricsGraphNs4 dep) (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 γ) :
    D p K I Q ∈ IsSubmoduleAbsLtPred2 p dep K 1 (γ - deg_ne_lem p 1 I) := supp_iff_lem_40.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := supp_exists_lem_6 ha
  have hd : deg_ne_lem p 1 b = deg_ne_lem p 1 a + deg_ne_lem p 1 I := by
    rw [sum_eq_lem_1924, sum_eq_lem_1924, sum_eq_lem_1924, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [supp_iff_lem_40.mp h b hb]

theorem witt_subspace_mem_lem_592 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 K dep) (h : Q ∈ submoduleDef_258 p dep K N) :
    D p K I Q ∈ submoduleDef_258 p dep K N := supp_iff_lem_40.mpr fun a ha =>
  (supp_iff_lem_40.mp (witt_subspace_mem_lem_48 I h) a ha).trans_le (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))

theorem witt_subspace_eq_zero_lem_238 {N : ℝ} {I : CombinatoricsGraphNs4 dep} (hI : N < deg_ne_lem p 1 I) {Q : CoreArithmeticNs16 K dep}
    (h : Q ∈ submoduleDef_258 p dep K N) : D p K I Q = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha⟩ := ne_zero_iff.mp coeff_ne_zero_of_val_lem
  have h1 := supp_iff_lem_40.mp (witt_subspace_mem_lem_48 I h) a (mem_support_iff.mpr ha)
  linarith [witt_subspace_le_lem_98 (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def matrixDef_8 (N : ℝ) : CombinatoricsGraphNs4 dep →₀ Module.End K (submoduleDef_258 p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (witt_subspace_mem_lem_592 I)) <|
    (abs_le_lem_1396 (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (witt_subspace_eq_zero_lem_238 hlt Q.2))

theorem witt_subspace_eq_lem_1750 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (Q : submoduleDef_258 p dep K N) :
    (matrixDef_8 p dep K N I Q : CoreArithmeticNs16 K dep) = D p K I Q := rfl

theorem witt_subspace_eq_lem_2280 {N : ℝ} (I : CombinatoricsGraphNs4 dep) (k : ℕ) (Q : submoduleDef_258 p dep K N) :
    ((matrixDef_8 p dep K N I ^ k) Q : CoreArithmeticNs16 K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, witt_subspace_eq_lem_1750]

theorem witt_subspace_eq_lem_3506 {N : ℝ} (y : ArtinGaloisNs1088 p ι K) (Q : submoduleDef_258 p dep K N) :
    (val (matrixDef_8 p dep K N) y Q : CoreArithmeticNs16 K dep) = mvpoly_poly_eq_lem_4 dep K y Q := by
  have hs : (core_arithmetic_eq_of_prime_lem_4 p dep K (Q : CoreArithmeticNs16 K dep)).support ⊆ (matrixDef_8 p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← coeff_eq_lem_280, ← witt_subspace_eq_lem_1750, h0]
      rfl)
  rw [mvpoly_poly_eq_lem_4, add_comm, deriv_sum_eq_of_mvpoly_poly_lem_4 _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, witt_subspace_eq_lem_1750, Algebra.smul_def, witt_subspace_eq_lem_1172,
    ← algebraMap_eq, matrix_linear_eq_lem_12108, mul_comm]

theorem witt_subspace_prop_lem_204 (N : ℝ) : MatrixLinearCommNs p K (matrixDef_8 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((witt_subspace_eq_lem_1750 0 Q).trans (by rw [witt_subspace_eq_lem_1384]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, witt_subspace_eq_lem_3506, artin_galois_eq_zero_lem_142])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem witt_subspace_mem_lem_108 (Q : CoreArithmeticNs16 K dep) : ∃ N : ℝ, Q ∈ submoduleDef_258 p dep K N := by
  exact ⟨∑ a ∈ Q.support, |deg_ne_lem p 1 a| + 1, fun a ha => show deg_ne_lem p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|deg_ne_lem p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (deg_ne_lem p 1 a)]⟩

end regular

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
