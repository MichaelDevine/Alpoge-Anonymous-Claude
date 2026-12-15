module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.PolynomialRings.PolynomialRingsNs262MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs262
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {E : Type} [Field E] [Algebra k E]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_80 (G : ω.PolynomialRingsNs1508) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) {P Q : G.CoreArithmeticNs62 E} {x y : Fin (r + 1) → E} (hx : P.ConvexMeasureNs74 x) (hy : Q.ConvexMeasureNs74 y)
    (hPQ : (P - Q).ArtinGaloisNs2186 σ) (i : ι') (j : Fin G.n) : aeval x (mvpolyPolyMvpolyDef_338 (σ i) (G.law j) y) = 0 := by
  obtain ⟨e, he⟩ := hσ i
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1258]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (fun l => aeval (Sum.elim x y) (G.law j l)) = 0
  · obtain ⟨z, hz⟩ : ∃ z, (P - Q).ConvexMeasureNs74 z := ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _⟩
    have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_662 he (0 : E) z
    rw [zero_smul, (hz.ideal_iff_lem_104 hσ).1 hPQ i, mul_zero] at h1
    rw [h0]
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs : (P - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P Q x y hx hy j l hl
    exact (hs.ideal_iff_lem_104 hσ).1 hPQ i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_730 (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) {P' Q : G.CoreArithmeticNs62 E} {x y : Fin (r + 1) → E} (hx : P'.ConvexMeasureNs74 x) (hy : Q.ConvexMeasureNs74 y)
    (h : ∀ i j, aeval x (mvpolyPolyMvpolyDef_338 (σ i) (G.law j) y) = 0) : (P' - Q).ArtinGaloisNs2186 σ := by
  obtain ⟨j, l, hjl⟩ := G.complete E P' Q x y hx hy
  have hs : (P' - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (G.law j l) := G.sound E P' Q x y hx hy j l hjl
  refine (hs.ideal_iff_lem_104 hσ).2 fun i => ?_
  have := h i j
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1258] at this
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this

theorem mvpoly_poly_eq_zero_lem [Infinite E] (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508)
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : Homogeneous2 σ) {P Q : G.CoreArithmeticNs62 E} {x y : Fin (r + 1) → E}
    (hx : P.ConvexMeasureNs74 x) (hy : Q.ConvexMeasureNs74 y) (hPQ : (P - Q).ArtinGaloisNs2186 σ) (i : ι') (j : Fin G.n) (d : ℕ) :
    aeval x (homogeneousComponent d (mvpolyPolyMvpolyDef_338 (σ i) (G.law j) y)) = 0 := by
  set p := mvpolyPolyMvpolyDef_338 (σ i) (G.law j) y
  have hsum : ∀ t : E, aeval (t • x) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), t ^ d * aeval x (homogeneousComponent d p) := by
    intro t
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous d p) t x
  set F : Polynomial E := ∑ d ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (aeval x (homogeneousComponent d p)) * Polynomial.X ^ d with h_step_hyp_33128
  have hF : ∀ t, F.eval t = aeval (t • x) p := by
    intro t
    simp only [h_step_hyp_33128, hsum, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : E))).mono fun t ht => ?_
    simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and] at ht
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_80 G hσ (hx.smul ht) hy hPQ i j
  by_cases hd : d ≤ p.totalDegree
  · have := congrArg (fun q : Polynomial E => q.coeff d) hF0
    simp only [h_step_hyp_33128, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      Finset.sum_ite_eq, Finset.mem_range] at this
    simpa [Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero d p (by omega), map_zero]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_424 (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508) {σ : ι' → MvPolynomial (Fin (r + 1)) k}
    (hσ : Homogeneous2 σ) (f : E →ₐ[k] E) {P Q : G.CoreArithmeticNs62 E} {x y : Fin (r + 1) → E} (hx : P.ConvexMeasureNs74 x)
    (hfx : ∀ l, f (x l) = x l) (hy : Q.ConvexMeasureNs74 y) (hPQ : (P - Q).ArtinGaloisNs2186 σ) :
    ∃ Q' : G.CoreArithmeticNs62 E, Q'.ConvexMeasureNs74 (fun l => f (y l)) ∧ (P - Q').ArtinGaloisNs2186 σ := by
  refine ⟨G.map hρ f Q, G.polynomial_rings_eq_lem_3870 hρ f hy, ?_⟩
  have hP : G.map hρ f P = P := by
    refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext ?_ hx
    have := G.polynomial_rings_eq_lem_3870 hρ f hx
    simpa only [hfx] using this
  obtain ⟨z, hz⟩ : ∃ z, (P - Q).ConvexMeasureNs74 z := ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _⟩
  have hfz := G.polynomial_rings_eq_lem_3870 hρ f hz
  rw [map_sub, hP] at hfz
  refine (hfz.ideal_iff_lem_104 hσ).2 fun i => ?_
  have hcomp := congrArg (fun φ : MvPolynomial (Fin (r + 1)) k →ₐ[k] E => φ (σ i)) (MvPolynomial.comp_aeval z f)
  simp only [AlgHom.comp_apply] at hcomp
  rw [← hcomp, (hz.ideal_iff_lem_104 hσ).1 hPQ i, map_zero]

end Corollaries.LogCotangent.PolynomialRingsNs262
