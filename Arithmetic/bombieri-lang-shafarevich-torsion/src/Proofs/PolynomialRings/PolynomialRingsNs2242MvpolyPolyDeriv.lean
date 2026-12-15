import Proofs.AbelianHeights.SmoothHypersurfacesSmoothForm

namespace SmoothHypersurfaces.PolynomialRingsNs2242
open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

theorem mvpoly_poly_deriv_eq_lem_278 (e : ℕ) (j : Fin n) :
    pderiv j (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) A) = ((e + 1 : ℕ) : MvPolynomial (Fin n) A) * X j ^ e := by
  rw [map_sum, Finset.sum_eq_single j (fun i _ h => by simp [pderiv_X_of_ne h]) (by simp)]
  simp

theorem mvpoly_poly_sum_eq_lem_82 (d : ℕ) : (∑ i, X i ^ d : MvPolynomial (Fin n) A).IsHomogeneous d :=
  .sum _ _ _ fun i _ => isHomogeneous_X_pow i d

theorem mvpoly_poly_sum_prop_lem_6 (e : ℕ) (h : IsUnit ((e + 1 : ℕ) : A)) :
    IsSmoothForm (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) A) := by
  intro k _ φ x _ h2
  funext j
  have := h2 j
  rw [mvpoly_poly_deriv_eq_lem_278, ← coe_eval₂Hom, map_mul, map_natCast, map_pow, eval₂Hom_X'] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (map_natCast φ (e + 1) ▸ (h.map φ).ne_zero))

theorem mvpoly_poly_ideal_mem_lem_28 (e : ℕ) (i : Fin n) : ∃ N : ℕ, (((e + 1 : ℕ) : ℤ) : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert (∑ i, X i ^ (e + 1)) (Set.range fun j => pderiv j (∑ i, X i ^ (e + 1) : MvPolynomial (Fin n) ℤ))) :=
  ⟨e, Ideal.subset_span (.inr ⟨i, by rw [Int.cast_natCast]; exact mvpoly_poly_deriv_eq_lem_278 e i⟩)⟩

theorem mvpoly_poly_eq_lem_1802 : ¬ IsSmoothForm (X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) := fun h => by
  have := h ℚ (RingHom.id ℚ) ![0, 1] (by simp) fun i => by simp [-coe_eval₂Hom]
  simpa using congrFun this 1

theorem mvpoly_poly_prime_eq_lem_12 : ¬ IsSmoothForm (∑ i, X i ^ (2 + 1) : MvPolynomial (Fin 2) ℤ) := fun h => by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := h (ZMod 3) (Int.castRingHom _) ![1, -1] (by simp [-coe_eval₂Hom]) fun i => by
    rw [mvpoly_poly_deriv_eq_lem_278, ← coe_eval₂Hom, map_mul, map_natCast]
    exact mul_eq_zero_of_left rfl _
  simpa using congrFun this 0

end SmoothHypersurfaces.PolynomialRingsNs2242
