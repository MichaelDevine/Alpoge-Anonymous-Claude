module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def matrix_linear_eq_of_mvpoly_poly_lem_4 (I J L : CombinatoricsGraphNs4 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_eq_lem_522 (I J L : CombinatoricsGraphNs4 dep) : (D p A J (monomial L 1)).coeff I = (matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L : A) := by
  have h := mvpoly_poly_eq_lem_860 (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem matrix_linear_eq_lem_5788 [DecidableEq ι] {I J L : CombinatoricsGraphNs4 dep} (h : matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L ≠ 0) : absDef_436 p L = absDef_436 p I + absDef_436 p J := by
  obtain ⟨b, hb, hw⟩ := supp_exists_lem_6 (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem matrix_linear_eq_lem_10580 (I J L : CombinatoricsGraphNs4 dep) : matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L = matrix_linear_eq_of_mvpoly_poly_lem_4 p J I L := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [← coeff_eq_lem_818 (p := p) I, ← coeff_eq_lem_818 (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (mvpoly_poly_eq_lem_1188 I J).eq]

theorem coeff_sum_mem_of_supp_lem_2 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 A dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_eq_lem_522, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem supp_coeff_mem_of_witt_lem (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 A dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem matrix_linear_eq_lem_12108 {B : Type} [CommRing B] [Algebra B S] (y : ArtinGaloisNs1088 p ι A) (I : CombinatoricsGraphNs4 dep) :
    ev B dep (ArtinGaloisNs1088.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, ArtinGaloisNs1088.map, map_finsuppProd]

theorem matrix_linear_eq_lem_6028 (Q : CoreArithmeticNs16 A dep) : ev A dep (0 : ArtinGaloisNs1088 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := witt_eq_lem_238 (Algebra.ofId A S) (0 : ArtinGaloisNs1088 p ι A) Q
  have h0 : ArtinGaloisNs1088.map (Algebra.ofId A S : A →+* S) (0 : ArtinGaloisNs1088 p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, polynomial_rings_iff_lem_318] at h
  exact h.symm

theorem coeff_eq_lem_996 {T : CoreArithmeticNs16 A dep}
    (h : ∀ x y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (I : CombinatoricsGraphNs4 dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 A dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep) (threeSiteGhzOrWittVar p dep A)) T = C T := by
    have := witt_eq_lem_238 (IsScalarTower.toAlgHom A (CoreArithmeticNs16 A dep) (CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep)) (threeSiteGhzOrWittVar p dep A) T
    rw [witt_subspace_eq_lem_1172] at this
    exact this.symm
  have h2 : ev A dep (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 A dep)) = mapAlgHom (Algebra.ofId A (CoreArithmeticNs16 A dep)) := by
      refine algHom_ext fun v => ?_
      rw [ideal_eq_lem_354]
      simp [threeSiteGhzOrWittVar, v.2]
      rfl
    rw [this]
    rfl
  rw [coeff_eq_lem_280, core_arithmetic_eq_of_prime_lem_4, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem matrix_linear_eq_of_coeff_lem_18 {T : CoreArithmeticNs16 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : ArtinGaloisNs1088 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 x y T (s := (core_arithmetic_eq_of_prime_lem_4 p dep A T).support ∪ T.support) Finset.subset_union_left,
    supp_coeff_mem_of_witt_lem y T (s := (core_arithmetic_eq_of_prime_lem_4 p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem submodule_mem_lem_218 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem sum_mem_of_submodule_lem_4 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : CombinatoricsGraphNs4 dep) (s : Finset (CombinatoricsGraphNs4 dep)) {t : CombinatoricsGraphNs4 dep → E} (h : ∀ L, absDef_436 p L = absDef_436 p I + absDef_436 p J → t L ∈ M) :
    ∑ L ∈ s, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (matrix_linear_eq_lem_5788 h0)) _

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
