module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.PolynomialRings.MatrixLinearNs2620PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

namespace MatrixLinearNs2620

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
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

theorem artin_galois_eq_of_mvpoly_poly_lem_32 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

end MatrixLinearNs2620

namespace PolynomialRingsNs1216
variable {E K L L' R : Type} [Field E] [Field K] [Field L] [Field L'] [Algebra k E] [Algebra k K] [Algebra k L] [Algebra k L']
  [Algebra E K] [Algebra E L] [Algebra E L']

theorem CoreArithmeticNs62.Specialises.trans {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L} {p' : ω.CoreArithmeticNs62 L'} (h : P.Specialises E p)
    (h' : p.Specialises E p') : P.Specialises E p' :=
  fun q e hq h0 => h' q e hq (h q e hq h0)

theorem CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 [CommRing R] [Algebra E R] (i : R →ₐ[E] K) (hi : Function.Injective i)
    (φ : R →ₐ[E] L) {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L} (z : Fin (r + 1) → R) (hP : P.ConvexMeasureNs74 fun l => i (z l))
    (hp : p.ConvexMeasureNs74 fun l => φ (z l)) : P.Specialises E p := by
  intro q e hq h0
  obtain ⟨u, hu, hrep⟩ := hP.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hrep, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32] at h0
  have h1 : aeval z q = 0 := hi (by rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu))
  obtain ⟨v, -, h_eq_hyp_5202⟩ := hp.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
  rw [h_eq_hyp_5202, MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, h1, map_zero,
    mul_zero]

theorem CoreArithmeticNs62.Specialises.convex_measure_exists_lem_112 (hρ : Homogeneous2 ρ) {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L}
    (h : P.Specialises E p) : ∃ (b : Fin (r + 1)) (ξ : Fin (r + 1) → K) (x : Fin (r + 1) → L), P.ConvexMeasureNs74 ξ ∧ p.ConvexMeasureNs74 x ∧
      ω.IsAbelianHeightsEqZeroPred8 b ξ ∧ ω.IsAbelianHeightsEqZeroPred8 b x ∧ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  obtain ⟨b, x, hx, hpx⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ p
  have h_ne_zero_hyp_416 : P.1.rep b ≠ 0 := h.matrix_linear_ne_zero_lem_18 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) hpx (by rw [hx.2.1]; exact one_ne_zero)
  have h_step_hyp_44974 : P.ConvexMeasureNs74 ((P.1.rep b)⁻¹ • P.1.rep) := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P).smul (inv_ne_zero h_ne_zero_hyp_416)
  have h_mem_hyp_2296 : ((P.1.rep b)⁻¹ • P.1.rep) b = 1 := by simp [h_ne_zero_hyp_416]
  refine ⟨b, _, x, h_step_hyp_44974, hpx, ⟨hx.1, h_mem_hyp_2296, h_step_hyp_44974.mvpoly_poly_iff_lem_6 hρ⟩, hx, ?_⟩
  exact (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 hpx h_mem_hyp_2296 hx.2.1).1 h

theorem CoreArithmeticNs62.Specialises.artin_galois_prop_lem_134 {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L} {ξ : Fin (r + 1) → K}
    {x : Fin (r + 1) → L} {b : Fin (r + 1)} (h : P.Specialises E p) (hP : P.ConvexMeasureNs74 ξ) (hp : p.ConvexMeasureNs74 x) (hξ : ξ b = 1)
    (hx : x b = 1) (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x))) : p.Specialises E P := by
  rw [CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hp hP hx hξ]
  exact fun q hq => MatrixLinearNs2620.polynomial_rings_eq_zero_of_mvpoly_poly_lem_162 ξ x ((CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hP hp hξ hx).1 h) ht q hq

end PolynomialRingsNs1216
end Corollaries.LogCotangent
