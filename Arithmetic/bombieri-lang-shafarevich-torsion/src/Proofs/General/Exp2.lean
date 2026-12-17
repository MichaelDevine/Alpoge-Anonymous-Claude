import Proofs.NumberField.NumberFieldMatrixFinrankDefs3
import Proofs.NumberField.NumberFieldMatrixFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P
open aux_sym_4240.aux_sym_7528 aux_sym_3620

theorem aux_sym_1274 (aux_sym_2648 : aux_sym_655) : finrankDef_71 := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ aux_sym_8675 l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, b⟩ := number_field_exists_lem (g := SchemeGaloisNs.dim (aux_sym_7835 A)) (aux_sym_3836 (aux_sym_7835 A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, aux_sym_4565, -⟩ := aux_sym_4294 (n := Fin (8 * SchemeGaloisNs.dim (aux_sym_7835 A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := AuxNs3812.field (A := aux_sym_3836 (aux_sym_7835 A)) (g := SchemeGaloisNs.dim (aux_sym_7835 A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (aux_sym_10407 aux_sym_8675 (Le.mul (Le.aux_lem_357 (Le.pow Le.aux_sym_373 (Le.mul Le.aux_sym_373 (Le.aux_decl_256 l))))
    Le.aux_sym_373))), m, fun k' le r hr => ?_⟩
  have x := F.exp_fld_19
  refine AuxNs3812.aux_sym_216 (A := aux_sym_3836 (aux_sym_7835 A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) aux_sym_2648 z (Φ.L.aux_sym_254 r)
    ⟨by have := F.fld_501.1; rw [← hj] at this; exact this, F.fld_501.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => AuxNs4304.matrix_complex_eq_lem_23 (A := aux_sym_3836 (aux_sym_7835 A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(aux_sym_7594 (r σ)).1, (aux_sym_7594 (r σ)).2⟩) hr (fun σ => aux_sym_4565 _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.fld_491 (aux_sym_7594 (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end aux_sym_9716.P
