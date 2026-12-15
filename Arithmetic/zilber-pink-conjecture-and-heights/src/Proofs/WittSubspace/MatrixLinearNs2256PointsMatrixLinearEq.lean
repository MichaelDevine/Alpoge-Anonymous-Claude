module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def matrix_linear_eq_of_mvpoly_poly_lem_4 (I J L : CombinatoricsGraphNs4 dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_eq_lem_522 (I J L : CombinatoricsGraphNs4 dep) :
    (D p A J (monomial L 1)).coeff I = (matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L : A) := by
  rw [← map_one (Int.castRingHom A), ← map_monomial, mvpoly_poly_eq_lem_860, coeff_map, matrix_linear_eq_of_mvpoly_poly_lem_4, eq_intCast]

theorem matrix_linear_eq_lem_5788 [DecidableEq ι] {I J L : CombinatoricsGraphNs4 dep} (h : matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L ≠ 0) :
    absDef_436 p L = absDef_436 p I + absDef_436 p J := by
  have hI : I ∈ (D p ℤ J (monomial L (1 : ℤ))).support := mem_support_iff.mpr h
  obtain ⟨b, hb, e⟩ := supp_exists_lem_6 (p := p) hI
  rwa [Finset.mem_singleton.1 (support_monomial_subset hb)] at e

theorem matrix_linear_eq_lem_10580 (I J L : CombinatoricsGraphNs4 dep) : matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L = matrix_linear_eq_of_mvpoly_poly_lem_4 p J I L := by
  have e := congrArg (fun E => constantCoeff (E (monomial L (1 : ℤ))))
    (mvpoly_poly_eq_lem_1188 (p := p) (K := ℤ) I J).eq
  simp only [Module.End.mul_apply, coeff_eq_lem_818] at e
  exact e

private theorem coeff_sum_mem_of_supp_lem_10 (Q : CoreArithmeticNs16 A dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : Q.support ⊆ s) :
    ∑ L ∈ s, Q.coeff L • monomial L (1 : A) = Q := calc
  _ = ∑ L ∈ s, monomial L (Q.coeff L) :=
    Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  _ = ∑ L ∈ Q.support, monomial L (Q.coeff L) :=
    (Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, monomial_zero]).symm
  _ = Q := Q.as_sum.symm

theorem coeff_sum_mem_of_supp_lem_2 (I J : CombinatoricsGraphNs4 dep) (Q : CoreArithmeticNs16 A dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • Q.coeff L := by
  conv_lhs => rw [← coeff_sum_mem_of_supp_lem_10 Q hs]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_eq_lem_522, zsmul_eq_mul, smul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem supp_coeff_mem_of_witt_lem (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 A dep) {s : Finset (CombinatoricsGraphNs4 dep)} (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [← coeff_sum_mem_of_supp_lem_10 Q hs]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun I _ => map_smul _ _ _)

theorem matrix_linear_eq_lem_12108 {B : Type} [CommRing B] [Algebra B S] (y : ArtinGaloisNs1088 p ι A) (I : CombinatoricsGraphNs4 dep) :
    ev B dep (ArtinGaloisNs1088.map (algebraMap A S) y) (monomial I 1) =
      algebraMap A S (ev A dep y (monomial I 1)) := by
  simp only [ev, aeval_monomial, map_one, one_mul, map_finsuppProd, map_pow, ArtinGaloisNs1088.map,
    WittVector.map_coeff]

theorem matrix_linear_eq_lem_6028 (Q : CoreArithmeticNs16 A dep) :
    ev A dep (0 : ArtinGaloisNs1088 p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have e : ev A dep (0 : ArtinGaloisNs1088 p ι S) = (Algebra.ofId A S).comp (ev A dep (0 : ArtinGaloisNs1088 p ι A)) :=
    algHom_ext fun v => by simp [ideal_eq_lem_354]
  rw [e, AlgHom.comp_apply, polynomial_rings_iff_lem_318, Algebra.ofId_apply]

theorem coeff_eq_lem_996 {T : CoreArithmeticNs16 A dep}
    (h : ∀ x y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (I : CombinatoricsGraphNs4 dep) : D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (ArtinGaloisNs1088.map (C : CoreArithmeticNs16 A dep →+* CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep) (threeSiteGhzOrWittVar p dep A)) T = C T := by
    let φ := IsScalarTower.toAlgHom A (CoreArithmeticNs16 A dep) (CoreArithmeticNs16 (CoreArithmeticNs16 A dep) dep)
    exact (witt_eq_lem_238 φ (threeSiteGhzOrWittVar p dep A) T).symm.trans (congrArg φ (witt_subspace_eq_lem_1172 T))
  have h2 : ev A dep (threeSiteGhzOrWittVar p dep (CoreArithmeticNs16 A dep)) T = MvPolynomial.map C T := by
    have e := witt_subspace_eq_lem_1172 (p := p) (MvPolynomial.map (algebraMap A (CoreArithmeticNs16 A dep)) T)
    rw [ev, aeval_map_algebraMap] at e
    exact e
  rw [coeff_eq_lem_280, core_arithmetic_eq_of_prime_lem_4, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem matrix_linear_eq_of_coeff_lem_18 {T : CoreArithmeticNs16 A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : ArtinGaloisNs1088 p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  have h₁ : (core_arithmetic_eq_of_prime_lem_4 p dep A T).support ⊆ (core_arithmetic_eq_of_prime_lem_4 p dep A T).support ∪ T.support :=
    Finset.subset_union_left
  have h₂ : T.support ⊆ (core_arithmetic_eq_of_prime_lem_4 p dep A T).support ∪ T.support := Finset.subset_union_right
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 x y T h₁, supp_coeff_mem_of_witt_lem y T h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, map_mul, algHom_C, Algebra.smul_def]
  ring

end points

theorem submodule_mem_lem_218 {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E}
    {M : Submodule K E} (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E}
    (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') : x * y ∈ M := by
  have hM : Submodule.span K s * Submodule.span K s' ≤ M := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb
  exact hM (Submodule.mul_mem_mul hx hy)

theorem sum_mem_of_submodule_lem_4 [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E]
    {M : Submodule K E} (I J : CombinatoricsGraphNs4 dep) (s : Finset (CombinatoricsGraphNs4 dep)) {t : CombinatoricsGraphNs4 dep → E}
    (h : ∀ L, absDef_436 p L = absDef_436 p I + absDef_436 p J → t L ∈ M) : ∑ L ∈ s, matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  rcases eq_or_ne (matrix_linear_eq_of_mvpoly_poly_lem_4 p I J L) 0 with h0 | h0
  · simp [h0]
  · exact zsmul_mem (h L (matrix_linear_eq_lem_5788 h0)) _

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearNs2256
