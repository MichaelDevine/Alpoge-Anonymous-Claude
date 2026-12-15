module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial PolynomialRingsNs1216 Pointwise

namespace PolynomialRingsNs1484
variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem mvpoly_poly_eq_zero_lem {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem artin_galois_iff_of_mvpoly_poly_lem_12 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem mvpoly_poly_eq_lem_1484 (c : S.G.CoreArithmeticNs62 S.E) : S.const S.E c = c := by
  have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact CoreArithmeticNs62.ConvexMeasureNs74.ext this (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)

theorem polynomial_rings_prop_lem_508 {A : Set (S.G.CoreArithmeticNs62 S.E)} {δ : S.G.CoreArithmeticNs62 K} (h : S.IsMvpolyPolyEqZeroPred46 A δ) (b : S.G.CoreArithmeticNs62 S.E) :
    S.IsMvpolyPolyEqZeroPred46 ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq h_mem_hyp_1406
  have h_eq_hyp_8878 : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => h_mem_hyp_1406 _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have h_step_hyp_17542 : (S.const K (-b)).ConvexMeasureNs74 fun l => algebraMap S.E K (y l) := by
    have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (-b))
    simpa [MatrixLinearNs708.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) h_step_hyp_17542
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have h_mem_hyp_180 : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul ht) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (-b)) j l hl
      have hs' : (p + b).ConvexMeasureNs74 fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hs' hq).1 (h_eq_hyp_8878 p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, h_eq_hyp_8878 p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      mvpoly_poly_eq_zero_lem _ _ (h_mem_hyp_180 p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 δ) h_step_hyp_17542 j l₀ hjl
  have hs' : (δ + S.const K b).ConvexMeasureNs74 fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (artin_galois_iff_of_mvpoly_poly_lem_12 S hs' (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hq).1 hδ

theorem polynomial_rings_mem_lem_286 {P : S.G.CoreArithmeticNs62 K} {u : S.G.CoreArithmeticNs62 S.E}
    (h : P.Specialises S.E (P + S.const K u)) : u ∈ S.artinGaloisDef_1462 P := by
  rw [MatrixLinearNs708.artin_galois_iff_lem_514]
  intro x hx
  have h2 := MatrixLinearNs708.ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hx u
  rw [mvpoly_poly_eq_lem_1484] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end PolynomialRingsNs1484

theorem polynomial_rings_eq_lem_6714 : PolynomialRingsNs1484 := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [MatrixLinearNs708.artin_galois_iff_lem_514]
    intro x hx
    have h1 := PolynomialRingsNs1484.polynomial_rings_prop_lem_508 S hp x
    rw [PolynomialRingsNs1484.mvpoly_poly_eq_lem_1484] at h1
    have h2 : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) (p + x) := fun q e hq h_mem_hyp_1406 => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact h_mem_hyp_1406 _ (by show b + x ∈ S.abelianHeightsDef_224 P; rw [add_comm]; exact (S.artin_galois_iff_lem_514 P b).1 hb x hx))
    rw [MatrixLinearNs708.matrix_linear_iff_lem_322] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.abelianHeightsDef_224 P, p + u ∈ S.abelianHeightsDef_224 P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      apply hU u hu
      apply PolynomialRingsNs1484.polynomial_rings_mem_lem_286 S
      have IsConvexMeasureExistsPred82 : S.IsMvpolyPolyEqZeroPred46 {p | p ∈ S.abelianHeightsDef_224 P ∧ p + u ∈ S.abelianHeightsDef_224 P} P := fun q e hq h_mem_hyp_1406 =>
        coeff_ne_zero_of_val_lem q e hq fun p hp hpu => h_mem_hyp_1406 p ⟨hp, hpu⟩
      have h1 := PolynomialRingsNs1484.polynomial_rings_prop_lem_508 S IsConvexMeasureExistsPred82 u
      rw [← MatrixLinearNs708.matrix_linear_iff_lem_322]
      exact fun q e hq h_mem_hyp_1406 => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact h_mem_hyp_1406 _ hp.2)
    choose! g e hg h_lt_hyp_1028 h_step_hyp_13988 using key
    intro f d hf h_mem_hyp_1406
    have mvpoly_poly_tot_deg_le_lem_206 := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases h_step_hyp_53576 : ∀ u ∈ U, p + u ∉ S.abelianHeightsDef_224 P
        · rw [h_mem_hyp_1406 p ⟨hp, h_step_hyp_53576⟩, zero_mul]
        · push_neg at h_step_hyp_53576
          obtain ⟨u, hu, hpu⟩ := h_step_hyp_53576
          rw [Finset.prod_eq_zero hu (h_lt_hyp_1028 u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at mvpoly_poly_tot_deg_le_lem_206
    rcases mvpoly_poly_tot_deg_le_lem_206 with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (h_step_hyp_13988 u hu)

end Corollaries.LogCotangent
