import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs2746Null

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.E

theorem polynomial_rings_eq_lem_142 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred102 := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, ArtinGaloisNs1088 G x → ArtinGaloisNs2186 (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, MatrixLinearNs2746.abs_le_of_sum_lem o.gen o.val_fld_4662 hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (CoreArithmeticNs1206.matrix_det_prod_eq_lem_68 (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (sum_eq_lem_1670 (G ∘ ι) κ (μ i) (X m)))
      (fun i j => MatrixLinearNs2746.deriv_sum_eq_zero_lem o.gen o.cramer o.val_fld_4662 hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.val_fld_4662 N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => MatrixLinearNs2746.artin_galois_eq_lem_56 o.gen h (on x hx) w hw⟩⟩

end ProjectiveVarieties.E
