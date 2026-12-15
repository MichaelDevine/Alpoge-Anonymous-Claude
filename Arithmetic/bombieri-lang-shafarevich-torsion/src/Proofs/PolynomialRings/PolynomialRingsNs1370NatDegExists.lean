import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
set_option autoImplicit false

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial PolynomialRingsNs

theorem CoreArithmeticInjNs2.nat_deg_exists_lem_2 {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → MatrixLinearNs2040 κ 1} {q : MatrixLinearNs2040 κ 2} (h : CoreArithmeticInjNs2 m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end ArtinGaloisNs2890.PolynomialRingsNs1370
