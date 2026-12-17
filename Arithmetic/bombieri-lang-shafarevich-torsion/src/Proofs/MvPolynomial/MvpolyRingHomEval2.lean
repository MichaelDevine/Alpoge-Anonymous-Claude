import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixDetEqZero2

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace aux_sym_7646.E

theorem aux_lem_752 : AuxStruct3 → AuxStruct338 → auxDef_10983 := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, aux_sym_3628 G x → aux_sym_7508 (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, aux_sym_10289.aux_decl_16 o.gen o.fld_2043 hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (aux_sym_3159.aux_sym_9844 (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (aux_decl_801 (G ∘ ι) κ (μ i) (X m)))
      (fun i j => aux_sym_10289.aux_decl_380 o.gen o.cramer o.fld_2043 hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.fld_2043 N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => aux_sym_10289.aux_sym_177 o.gen h (on x hx) w hw⟩⟩

end aux_sym_7646.E
