module
public import Proofs.MatrixLinear.PolynomialRingsNs1904ArtinGalois3028
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}
private theorem mvpoly_poly_le_lem_296 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 s P) (hst : s ≤ t) : Bounded2 t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem PolynomialRingsNs894.mono {P : PolynomialRingsNs1208 g M} {s t : ℕ} (h : PolynomialRingsNs894 P s) (hst : s ≤ t) :
    PolynomialRingsNs894 P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, mvpoly_poly_le_lem_296 hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => mvpoly_poly_le_lem_296 (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.forms
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem polynomial_rings_eq_lem_3988 : PolynomialRingsNs738 := by
  intro hF G G' hL hT g M s h_step_hyp_58940 hs hw
  obtain ⟨P, hP⟩ := matrix_linear_prop_lem hL.1 hT hF h_step_hyp_58940 hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
