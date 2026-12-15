module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.TensorLiouvilleNs90
open MvPolynomial

variable (S : MatrixLinearNs708)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.CoreArithmeticNs62 L} {x}
    (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem mvpoly_poly_abs_ne_zero_lem_26 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.CoreArithmeticNs62 K) {A : Set (S.G.CoreArithmeticNs62 S.E)} (hA : S.IsMvpolyPolyEqZeroPred46 A P) :
    ∃ 𝒰 : Ultrafilter (S.G.CoreArithmeticNs62 S.E), A ∈ 𝒰 ∧ ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ),
      q.IsHomogeneous e → aeval P.1.rep q ≠ 0 → {p : S.G.CoreArithmeticNs62 S.E | aeval p.1.rep q ≠ 0} ∈ 𝒰 := by
  let F : Filter (S.G.CoreArithmeticNs62 S.E) :=
    { sets := {B | ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧ aeval P.1.rep q ≠ 0 ∧
        A ∩ {p | aeval p.1.rep q ≠ 0} ⊆ B}
      univ_sets := ⟨1, 0, isHomogeneous_one _ _, by simp, Set.subset_univ _⟩
      sets_of_superset := fun ⟨q, e, hq, hP, hB⟩ hBC => ⟨q, e, hq, hP, hB.trans hBC⟩
      inter_sets := fun ⟨q, e, hq, hP, hB⟩ ⟨q', e', hq', hP', hB'⟩ =>
        ⟨q * q', e + e', hq.mul hq', by rw [map_mul]; exact mul_ne_zero hP hP', fun p ⟨h_step_hyp_53576, hp⟩ => by
          simp only [Set.mem_setOf_eq, map_mul, ne_eq, mul_eq_zero, not_or] at hp
          exact ⟨hB ⟨h_step_hyp_53576, hp.1⟩, hB' ⟨h_step_hyp_53576, hp.2⟩⟩⟩ }
  have hF : F.NeBot := by
    refine ⟨fun hbot => ?_⟩
    obtain ⟨q, e, hq, hP, hB⟩ : (∅ : Set (S.G.CoreArithmeticNs62 S.E)) ∈ F := hbot ▸ Filter.mem_bot
    refine hP (hA q e hq fun p hp => ?_)
    by_contra h
    exact hB ⟨hp, h⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨1, 0, isHomogeneous_one _ _, by simp, Set.inter_subset_left⟩,
    fun q e hq hP => Ultrafilter.of_le F ⟨q, e, hq, hP, Set.inter_subset_right⟩⟩

theorem tensor_liouville_prop_of_mvpoly_poly_lem {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] (g : (I → S.E) →ₐ[S.E] L)
    (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) (γ : (I → S.G.CoreArithmeticNs62 S.E) →+ S.G.CoreArithmeticNs62 L)
    (hγ : ∀ (t : I → S.G.CoreArithmeticNs62 S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).ConvexMeasureNs74 (x i)) →
      (γ t).ConvexMeasureNs74 fun l => g fun i => x i l)
    (t : I → S.G.CoreArithmeticNs62 S.E) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (γ t).1.rep q = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), aeval (t i).1.rep q = 0 := by
  let X : Fin (S.r + 1) → I → S.E := fun l i => (t i).1.rep l
  have hX : (γ t).ConvexMeasureNs74 fun l => g (X l) :=
    hγ t (fun i => (t i).1.rep) (Filter.Eventually.of_forall fun i => PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, aeval X q i = aeval (t i).1.rep q := fun i => by
    rw [show aeval X q i = Pi.evalAlgHom S.E (fun _ : I => S.E) i (aeval X q) from rfl, ← AlgHom.comp_apply,
      comp_aeval]
    rfl
  rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 S hX hq, ← comp_aeval, AlgHom.comp_apply, hg]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]

end Corollaries.LogCotangent.TensorLiouvilleNs90
