import Proofs.Matrix.MatrixIdealRingHom18
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal3
import Proofs.Matrix.MatrixIdealRingHom21
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.T
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_10933 K A MvPowerSeries
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121)
open aux_sym_7836 (AuxNs34 AuxNs781 aux_sym_3395)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d M M' B : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q Q' : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ} {F F' : AuxStruct153 e}
  {a a' k k' : aux_sym_5046 D.n (aux_sym_1633 p)} {α : aux_sym_5046 D.n ℚ} {c c' : AuxStruct121 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : aux_sym_5046 e.s.N ℂ}
  {j Y : aux_sym_5046 e.s.N e.w.V} {Z : aux_sym_3583 e.s.N e.w.V} {z : aux_sym_3583 e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace aux_sym_5356
variable (E : aux_sym_5356 e)
include E
end aux_sym_5356
variable (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : aux_sym_4504.auxDef_6625) (lx : complexAnalyticNhdsDef_3)
include ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx
theorem aux_lem_24810 : AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 14)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => aux_sym_5356 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  obtain ⟨c2, -, h2⟩ := aux_lem_1869 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem aux_lem_4135 (aux_sym_5103 : auxDef_3111) : ringHomAlgHomDef_30 := fun D C g s => (aux_lem_24810 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s).aux_lem_508 fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).aux_sym_5695 aux_sym_5103 L u co⟩
theorem aux_lem_23019 : auxDef_4198 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := aux_lem_24810 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => aux_iff_lem_2065 E.aux_lem_226 L r, fun Q s _ => aux_exists_lem_120 E.aux_lem_226 L r s,
    fun _ _ _ _ _ => aux_eq_lem_10983 E.aux_lem_226 L.2.1 r⟩, fun P h aux_sym_4565 => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, aux_mem_lem_2615, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id aux_sym_4565
  have a : auxDef_3608 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (aux_iff_lem_89 lx (aux_sym_4737 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (of_ring_hom_lem_48 a _).1).2 (aux_decl_667 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := aux_lem_12302 s
  rw [pow_one]
  have t := aux_sym_8712 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := aux_sym_5 (E.K ⊤) (aux_decl_7 u.1) E.aux_sym_2167 x (aux_lem_31527 (aux_lem_11257 E.aux_sym_1573 (aux_eq_zero_lem_239 t) fun _ _ => trivial) a) (aux_lem_14316 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.aux_sym_4565 t aux_sym_4565 s, fun _ => E.aux_lem_361 t aux_sym_4565 s⟩⟩
end aux_sym_6671.aux_sym_5162.T
