module
public import Proofs.ArtinGalois.ArtinGaloisNs1294PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1264
open MvPolynomial PolynomialRingsNs1216
variable (S : MatrixLinearNs708)

private theorem artin_galois_iff_of_mvpoly_poly_lem_12 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_154 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.CoreArithmeticNs62 S.E)} {δ : S.G.CoreArithmeticNs62 M} (hδ : S.IsMvpolyPolyEqZeroPred46 H δ) {x : Fin (S.r + 1) → M} (hx : δ.ConvexMeasureNs74 x)
    {Ψ : MvPolynomial (Fin (S.r + 1)) M} {d : ℕ} (hΨ : Ψ.IsHomogeneous d)
    (hH : ∀ h ∈ H, aeval (fun l => algebraMap S.E M (h.1.rep l)) Ψ = 0) : aeval x Ψ = 0 := by
  classical
  let b := Module.Free.chooseBasis S.E M
  let part : Module.Free.ChooseBasisIndex S.E M → MvPolynomial (Fin (S.r + 1)) S.E := fun β =>
    ∑ m ∈ Ψ.support, monomial m (b.repr (Ψ.coeff m) β)
  have hcoeff : ∀ β m, (part β).coeff m = b.repr (Ψ.coeff m) β := by
    intro β m
    simp only [part, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      simp
  let T := Ψ.support.biUnion fun m => (b.repr (Ψ.coeff m)).support
  have hsplit : Ψ = ∑ β ∈ T, C (b β) * map (algebraMap S.E M) (part β) := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
    by_cases hm : m ∈ Ψ.support
    · conv_lhs => rw [← b.linearCombination_repr (Ψ.coeff m), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset (b.repr (Ψ.coeff m))
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (Ψ.coeff m)).support) hm) (fun β a => a • b β)
        fun β _ => zero_smul S.E (b β)]
      exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.1 hm]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z : Fin (S.r + 1) → M, aeval z Ψ = ∑ β ∈ T, b β * aeval z (part β) := by
    intro z
    conv_lhs => rw [hsplit]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  have core_arithmetic_le_lem_6836 : ∀ β, (part β).IsHomogeneous d := by
    intro β m hm
    apply hΨ
    intro h0
    apply hm
    rw [hcoeff, h0]
    simp
  have h_mem_hyp_1406 : ∀ β ∈ T, ∀ h ∈ H, aeval h.1.rep (part β) = 0 := by
    intro β hβ h hh
    have h0 := hH h hh
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
    have li := (linearIndependent_iff'.1 b.linearIndependent) T (fun β => aeval h.1.rep (part β)) ?_ β hβ
    · exact li
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId S.E M) h.1.rep (part β)
    simp only [Algebra.ofId_apply] at e
    rw [e, Algebra.smul_def, mul_comm]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [(artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) hx (core_arithmetic_le_lem_6836 β)).1 (hδ _ d (core_arithmetic_le_lem_6836 β) (h_mem_hyp_1406 β hβ)), mul_zero]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_44 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.CoreArithmeticNs62 S.E)} {δ : S.G.CoreArithmeticNs62 M} (hδ : S.IsMvpolyPolyEqZeroPred46 H δ) {x : Fin (S.r + 1) → M} (hx : δ.ConvexMeasureNs74 x)
    (Ψ : MvPolynomial (Fin (S.r + 1)) M)
    (hH : ∀ h ∈ H, ∀ t : S.E, t ≠ 0 → aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ = 0) :
    aeval x Ψ = 0 := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  rw [← sum_homogeneousComponent Ψ, map_sum]
  refine Finset.sum_eq_zero fun d hd =>
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_154 S hδ hx (homogeneousComponent_isHomogeneous d Ψ) fun h hh => ?_
  set y : Fin (S.r + 1) → M := fun l => algebraMap S.E M (h.1.rep l) with hy
  set F : Polynomial M := ∑ d ∈ Finset.range (Ψ.totalDegree + 1),
    Polynomial.C (aeval y (homogeneousComponent d Ψ)) * Polynomial.X ^ d with h_step_hyp_33128
  have hF : ∀ t : S.E, F.eval (algebraMap S.E M t) = aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ := by
    intro t
    have e : (fun l => algebraMap S.E M (t * h.1.rep l)) = algebraMap S.E M t • y := by
      funext l
      simp [hy, smul_eq_mul]
    rw [e]
    simp only [h_step_hyp_33128, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent Ψ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous d Ψ)]
    ring
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((algebraMap S.E M) '' ({0}ᶜ : Set S.E)).Infinite :=
      Set.Infinite.image (algebraMap S.E M).injective.injOn (Set.finite_singleton 0).infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact hH h hh t ht
  have := congrArg (fun q : Polynomial M => q.coeff d) hF0
  simp only [h_step_hyp_33128, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at this
  simpa [Finset.mem_range.1 hd] using this

private theorem mvpoly_poly_eq_lem_2476 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (z : Fin (S.r + 1) → N) (g : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) N) (j : Fin S.G.n)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval z (aeval (fun l => aeval g (S.G.law j l)) q) =
      aeval (fun l => aeval (fun s => aeval z (g s)) (S.G.law j l)) q := by
  have e1 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval z).restrictScalars S.E) (fun l => aeval g (S.G.law j l)) q
  simp only [AlgHom.restrictScalars_apply] at e1
  rw [← e1]
  refine congrArg (fun v => aeval v q) (funext fun l => ?_)
  have e2 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval z).restrictScalars S.k) g (S.G.law j l)
  simp only [AlgHom.restrictScalars_apply] at e2
  exact e2.symm

private theorem polynomial_rings_eq_lem_1522 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (c : S.G.CoreArithmeticNs62 S.E) {t : S.E} (ht : t ≠ 0) : (S.const N c).ConvexMeasureNs74 fun l => algebraMap S.E N (t * c.1.rep l) := by
  have h1 : (S.const N c).ConvexMeasureNs74 fun l => algebraMap S.E N (c.1.rep l) := by
    have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E N) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
    simpa [MatrixLinearNs708.const] using this
  convert h1.smul ((map_ne_zero (algebraMap S.E N)).2 ht) using 1
  funext l
  simp [smul_eq_mul]

private theorem polynomial_rings_eq_lem_1096 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : Set (S.G.CoreArithmeticNs62 S.E)} {c : S.G.CoreArithmeticNs62 S.E} (hc : c ∈ H) : S.IsMvpolyPolyEqZeroPred46 H (S.const N c) := by
  intro q e hq h_mem_hyp_1406
  rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) (polynomial_rings_eq_lem_1522 S c one_ne_zero) hq]
  have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId S.E N) c.1.rep q
  simp only [Algebra.ofId_apply] at this
  simp only [one_mul]
  rw [this, h_mem_hyp_1406 c hc, map_zero]

private theorem polynomial_rings_prop_lem_1146 {K N : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N] (f : K →ₐ[S.E] N) {H : Set (S.G.CoreArithmeticNs62 S.E)} {δ : S.G.CoreArithmeticNs62 K} (hδ : S.IsMvpolyPolyEqZeroPred46 H δ) :
    S.IsMvpolyPolyEqZeroPred46 H (S.G.map S.homogeneous (f.restrictScalars S.k) δ) := by
  intro q e hq h_mem_hyp_1406
  have hy := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ)
  rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hy hq]
  show aeval (fun l => f (δ.1.rep l)) q = 0
  rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 f, hδ q e hq h_mem_hyp_1406, map_zero]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_72 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h_mem_hyp_1406 : ∀ p ∈ (H : Set (S.G.CoreArithmeticNs62 S.E)), aeval p.1.rep q = 0) {A B : S.G.CoreArithmeticNs62 N}
    {a b : Fin (S.r + 1) → N} (ha : A.ConvexMeasureNs74 a) (hb : B.ConvexMeasureNs74 b) (hAB : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (A - B))
    (j : Fin S.G.n) : aeval (fun l => aeval (Sum.elim a b) (S.G.law j l)) q = 0 := by
  by_cases h0 : (fun l => aeval (Sum.elim a b) (S.G.law j l)) = 0
  · rw [h0]
    have e0 := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Algebra.ofId S.E N) (0 : S.G.CoreArithmeticNs62 S.E).1.rep q
    rw [h_mem_hyp_1406 0 H.zero_mem, map_zero] at e0
    have h1 := MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq (0 : N)
      (fun l => Algebra.ofId S.E N ((0 : S.G.CoreArithmeticNs62 S.E).1.rep l))
    rw [zero_smul, e0, mul_zero] at h1
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs := S.G.sound N A B a b ha hb j l hl
    exact (artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hs hq).1 (hAB q e hq h_mem_hyp_1406)

private theorem polynomial_rings_prop_lem_1926 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) {δ δ' : S.G.CoreArithmeticNs62 M} (hδ : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) δ)
    (prop_fld_1140 : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) δ') : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (δ - δ') := by
  intro q e hq h_mem_hyp_1406
  have hX : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim X (fun m => C (w m)) s)) = Sum.elim z w := by
    intro w z
    funext s
    cases s <;> simp
  have hY : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim (fun m => C (w m)) X s)) = Sum.elim w z := by
    intro w z
    funext s
    cases s <;> simp
  have h_mem_hyp_694 : ∀ {x : Fin (S.r + 1) → M}, δ.ConvexMeasureNs74 x → ∀ h' ∈ H, ∀ t : S.E, t ≠ 0 → ∀ j,
      aeval (fun l => aeval (Sum.elim x fun m => algebraMap S.E M (t * h'.1.rep m)) (S.G.law j l)) q = 0 := by
    intro x hx h' hh' t ht j
    have hΨ := fun z => mvpoly_poly_eq_lem_2476 S z
      (Sum.elim X fun m => C (algebraMap S.E M (t * h'.1.rep m))) j q
    simp only [hX] at hΨ
    rw [← hΨ]
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_44 S hδ hx _ fun h hh s hs => ?_
    rw [hΨ]
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_72 S hq h_mem_hyp_1406 (polynomial_rings_eq_lem_1522 S h hs) (polynomial_rings_eq_lem_1522 S h' ht) ?_ j
    rw [← map_sub]
    exact polynomial_rings_eq_lem_1096 S (H.sub_mem hh hh')
  have h_le_hyp_8442 : ∀ {x x' : Fin (S.r + 1) → M}, δ.ConvexMeasureNs74 x → δ'.ConvexMeasureNs74 x' → ∀ j,
      aeval (fun l => aeval (Sum.elim x x') (S.G.law j l)) q = 0 := by
    intro x x' hx hx' j
    have hΨ := fun z => mvpoly_poly_eq_lem_2476 S z (Sum.elim (fun m => C (x m)) X) j q
    simp only [hY] at hΨ
    rw [← hΨ]
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_44 S prop_fld_1140 hx' _ fun h hh s hs => ?_
    rw [hΨ]
    exact h_mem_hyp_694 hx h hh s hs j
  obtain ⟨j, l, hjl⟩ := S.G.complete M δ δ' _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ')
  have hs := S.G.sound M δ δ' _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ') j l hjl
  exact (artin_galois_iff_of_mvpoly_poly_lem_12 S hs (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hq).1 (h_le_hyp_8442 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ') j)

theorem polynomial_rings_prop_of_inj_lem_4 (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) {K K' K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K'] [Field K₂]
    [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂] (i : K →ₐ[S.E] K₂) (i' : K' →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : S.G.CoreArithmeticNs62 K} {P' : S.G.CoreArithmeticNs62 K'}
    (hP : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) P) (hP' : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) P') :
    S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E))
      (S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P') :=
  polynomial_rings_prop_lem_1926 S H (polynomial_rings_prop_lem_1146 S i hP) (polynomial_rings_prop_lem_1146 S i' hP')

theorem polynomial_rings_prop_lem_1886 (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K} (hP : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) P) {c : S.G.CoreArithmeticNs62 S.E}
    (hc : c ∈ H) : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) (P + S.const K c) := by
  have := polynomial_rings_prop_lem_1926 S H hP (polynomial_rings_eq_lem_1096 S (N := K) (H.neg_mem hc))
  rwa [map_neg, sub_neg_eq_add] at this

end Corollaries.LogCotangent.ArtinGaloisNs1264
