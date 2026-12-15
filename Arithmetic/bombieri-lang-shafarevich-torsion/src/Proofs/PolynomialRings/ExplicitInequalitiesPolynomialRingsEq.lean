module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_980 (w : ι → B) (P : MvPolynomial ι ℤ) :
    specialise c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialise]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [specialise]

private theorem polynomial_rings_eq_lem_2262 (w : ι → B) (a : c) :
    specialise c w (X (Sum.inl a)) = X a := by
  simp [specialise]

theorem mvpoly_poly_abs_eq_lem_40 : IsMvpolyPolyExistsPred64 := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_980, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, polynomial_rings_eq_lem_2262, ← hP, mul_assoc]

end Arithmetic2.AbelianHeights.ExplicitInequalities
