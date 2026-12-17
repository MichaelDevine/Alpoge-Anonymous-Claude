import Proofs.MvPolynomial.MvpolyPolyMatrixEq93
import Proofs.Matrix.MatrixLinearMapLocalRing

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix

theorem aux_lem_14037 : aux_sym_7961.subringDef_19 := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.aux_sym_9587
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.aux_decl_305
  refine aux_sym_5566.aux_lem_7219 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem aux_sym_8831 (hR : aux_sym_5566.auxDef_3761) (hB : aux_sym_5566.auxDef_10264) (h_step_46061 : aux_sym_5566.subringFinsetCardDef) (hA : aux_sym_5566.auxDef_11238) (hI : aux_sym_5566.auxDef_10987) : aux_sym_7961.auxDef_13993 := aux_sym_7961.aux_lem_32007 hR hB h_step_46061 hA hI aux_lem_14037

end aux_sym_6671.aux_sym_4504.aux_sym_3159
