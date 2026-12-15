import Proofs.LinearRecurrence.MatrixLinearNs188Coeff2

section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878
namespace MatrixLinearNs188
open Arithmetic2.V.WittSubspaceNs878.MatrixLinearNs188
namespace PolynomialRingsNs200
open MvPolynomial TrivSqZeroExt

theorem deriv_sum_eq_of_mvpoly_poly_lem_74 {ι A : Type} [CommRing A] [Fintype ι] (y v : ι → A) (f : MvPolynomial ι ℤ) :
    aeval (MatrixLinearNs188.det_sum_exists_lem y v) f = inl (aeval y f) + inr (mvpolyPolyDerivDef_50 y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [mvpolyPolyDerivDef_50]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [mvpolyPolyDerivDef_50, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : mvpolyPolyDerivDef_50 y v (f * X i) = mvpolyPolyDerivDef_50 y v f * y i + v i * aeval y f := by
      have hx : ∀ x, v x * aeval y (pderiv x (f * X i)) =
          v x * aeval y (pderiv x f) * y i + if x = i then v i * aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, pderiv_X]
        by_cases h : x = i
        · subst h
          simp
          try ring
        · simp [Ne.symm h, h]
          try ring
      unfold mvpolyPolyDerivDef_50
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ← Finset.sum_mul]
      simp
    rw [map_mul, hf, aeval_X]
    ext <;> simp [hs, MatrixLinearNs188.det_sum_exists_lem] <;> ring

theorem sum_prod_mem_lem_228 {ι R : Type} [CommRing R] [DecidableEq ι] (e : R)
    (he : e * e = 0) (p q : ι → R)
    (s : Finset ι) : ∏ a ∈ s, (p a + e * q a) = ∏ a ∈ s, p a + e * ∑ b ∈ s,
        q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
        Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a = p c *
        (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb), Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

theorem polynomial_rings_eq_lem_542 {d : ℕ} {A : Type} [CommRing A] (z β : Fin d → A) :
    MatrixLinearNs188.coeffDef_2 (MatrixLinearNs188.det_sum_exists_lem z β) = MatrixLinearNs188.det_sum_exists_lem (MatrixLinearNs188.coeffDef_2 z) (MatrixLinearNs188.polyCoeffSumDef z β) := by
  set e : Polynomial (DualNumber A) := Polynomial.C (inr 1) with h_step_hyp_55846
  have he : e * e = 0 := by rw [h_step_hyp_55846, ← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map
      (inlHom A A) = ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod, Polynomial.map_sum, Finset.sum_neg_distrib]
  have key : ∏ a, (Polynomial.X - Polynomial.C (MatrixLinearNs188.det_sum_exists_lem z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) + e *
        (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z a))).map
          (inlHom A A) := by
    rw [h1, h2, ← sum_prod_mem_lem_228 e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : MatrixLinearNs188.det_sum_exists_lem z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, h_step_hyp_55846, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (MatrixLinearNs188.det_sum_exists_lem z β a))).coeff i = inl (MatrixLinearNs188.coeffDef_2 z i) + inr
      (MatrixLinearNs188.polyCoeffSumDef z β i)
  rw [key, Polynomial.coeff_add, h_step_hyp_55846, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_map]
  ext <;> simp [MatrixLinearNs188.coeffDef_2, MatrixLinearNs188.polyCoeffSumDef]

end PolynomialRingsNs200

theorem combinatoricsGraphDef_376 : MatrixLinearNs188.PolynomialRingsNs200 := fun _ _ =>
  ⟨fun _ _ y v f => PolynomialRingsNs200.deriv_sum_eq_of_mvpoly_poly_lem_74 y v f, fun _ z β => PolynomialRingsNs200.polynomial_rings_eq_lem_542 z β⟩

end ExplicitBounds.CountingFieldsBounds.MatrixLinearNs188
