import Proofs.PolynomialRings.GCoreArithmeticNs2390
import Proofs.PolynomialRings.PolynomialRingsNs1990MatrixLinearEq

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.GeneralTypeCase

namespace ProjectiveVarieties.G

open PolynomialRingsNs1990 in
theorem polynomial_rings_eq_lem_1628 : PolynomialRingsStruct178 → CoreArithmeticNs2030 := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, IsMatrixLinearLePred76⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 IsMatrixLinearLePred76
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (val_iff_lem_160 n0).2 (IsMatrixLinearLePred76 j)⟩, fun l n =>
    ⟨fun q => (k l (val_eq_lem_8 IsMatrixLinearLePred76 n q)).1, fun B' d' q => (k l (val_eq_lem_8 IsMatrixLinearLePred76 n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (val_iff_lem_160 n0).2 (IsMatrixLinearLePred76 j), (val_iff_lem_404 (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((val_iff_lem_404 (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, val_eq_lem_8 IsMatrixLinearLePred76 n q]), r⟩

end ProjectiveVarieties.G
