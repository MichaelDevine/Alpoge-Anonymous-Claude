import Proofs.Matrix.MatrixDetRingHom38
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealCoprime
import Proofs.Matrix.MatrixIdealRingHom21
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.Y
open Matrix K A
open aux_sym_6424 (of_ring_hom_lem_48 det_lem_27 aux_lem_28096 aux_decl_667 aux_sym_3805 aux_lem_100)
open aux_sym_10933 hiding aux_lem_33302
open AuxNs6498 (aux_decl_38)
theorem aux_lem_2709 (ty : idealDef_53) (nat : idealRingHomDef_2) (aux_sym_7426 : idealDef_23) (fb : derivationIdealRingHomDef) (aux_sym_1524 : aux_sym_5566.localRingSubringFinsetDef) (aux_sym_7314 : auxDef_6781) (red : auxDef_6625) : idealCoprimeDef_2 := fun D 𝒞 g aux_sym_10991 => by
  obtain ⟨c1, -, E⟩ := aux_lem_5124 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D 𝒞 g aux_sym_10991
  obtain ⟨c2, -, aux_sym_10648⟩ := aux_lem_1869 ty nat aux_sym_7426 fb aux_sym_1524 aux_sym_7314 red D 𝒞 g aux_sym_10991
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a aux_sym_9440 P P' b x h k x' h' k' Y aux_sym_1615 ⟨F₀, o, w⟩ n ⟨k₁, aux_sym_5336, aux_sym_5555, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace aux_sym_10648 := (aux_sym_10648 p e rfl (by omega)).1
  have h3 := E.aux_lem_226
  obtain ⟨-, c, m, j, s, aux_sym_7136⟩ := e.fld_1150.aux_sym_5807 _ a aux_sym_9440
  have aux_sym_9054 : ∀ {x y F}, a.aux_sym_7508 x y F → c.aux_sym_7508 (x.comp j.toRingHom) y F := fun o => by
    have := aux_sym_2900 h3 (Dvd.intro _ rfl) aux_sym_7136 o
    rwa [Units.val_one, aux_sym_341, aux_sym_341, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (aux_decl_7 aux_sym_9440) (E.K ⊤) (aux_decl_7 m) (η := j.toRingHom) aux_lem_28096 (fun i => by
    rw [derivationRingHomSumDef, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : aux_sym_5046 _ a.R).map ((aux_sym_78 a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.aux_decl_266 (t (.id _)).1 (t _)
  rw [aux_sym_341, aux_sym_341, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : aux_sym_6738 P c _ (e.C (h * k.map e.W.subtype)) := aux_sym_4421 m (by rw [← w]; exact aux_lem_10780) aux_sym_1615 (aux_sym_9054 o)
  obtain ⟨U, r, v⟩ := aux_exists_lem_293 h3 u (iff_of_ring_hom_lem_3.1 T.aux_sym_117) (aux_sym_3549 e (h' * aux_sym_4323 e k'))
  have n' : aux_sym_7106 P U := aux_lem_1942 r (by
    rw [show aux_sym_3836 e (Y.map e.ι) = aux_sym_3549 e (aux_sym_4323 e Y) from rfl, ← map_mul (aux_sym_3549 e), Matrix.mul_assoc, ← map_mul (aux_sym_4323 e)]
    exact (congrArg (fun z => aux_sym_6738 P c _ (e.C z)) z).mpr u) v T
  have aux_sym_7635 := aux_sym_9835 (aux_sym_2467 aux_sym_5336)
  have aux_sym_4725 : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ aux_sym_9835 i)
  have e1 := (aux_sym_10648 _ _ (E.trans (aux_sym_10648 _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (aux_sym_9835 i)).map (aux_sym_3549 e)) (by
    rw [← aux_sym_6424.aux_lem_25977 (aux_sym_9835 i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * aux_sym_4323 e k')) ▸ aux_decl_667 ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ aux_sym_4725]
    exact aux_sym_3805 (aux_lem_100 aux_sym_5555 aux_sym_7635) (aux_decl_667 f' _))
  obtain ⟨y, β, F, e2, h_step_24557, o'⟩ := aux_mem_lem_1410 v
  have aux_sym_1492 := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := aux_lem_23561 h3 (aux_lem_6399 h3 (aux_sym_4429 r e2)) aux_sym_10607.aux_sym_169 aux_sym_10607.aux_sym_169 h_step_24557 aux_sym_1615 _
    (Nat.pos_of_ne_zero fun z => (aux_decl_168 (p := p)).ne_one (by simpa [z] using aux_sym_1492)) aux_sym_1492
  obtain ⟨x'', F', o₂, aux_sym_8270⟩ := aux_exists_lem_35 o (aux_lem_32588 sp)
  have aux_sym_2174 := aux_lem_27498 g1 o'
  have aux_sym_7858 := aux_sym_10726 (aux_sym_9054 o₂) aux_sym_2174 (aux_sym_2934.aux_decl_419 (fun f => aux_sym_8270 (j f)) (iff_of_ring_hom_lem_3.1 T.aux_sym_117))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun aux_sym_7858 (j.symm f)
  refine ⟨⟨aux_sym_47 γ y, aux_sym_4055 p (aux_sym_5088 γ) * β, _⟩, aux_lem_291 e1 (aux_lem_291 e2 (aux_lem_26411 g1 rfl rfl ?_)), aux_lem_15787 (aux_mem_lem_1566 h3 (aux_mem_lem_2415 g1)) h_step_24557,
    aux_lem_4726 cg, F', o₂, rfl⟩
  rw [aux_sym_9219 h3 dvd_rfl (aux_sym_9054 o₂) aux_sym_2174, Matrix.mul_assoc, Matrix.mul_assoc, ← aux_lem_692, aux_eq_lem_10626 (aux_lem_11085 g1), Matrix.mul_one]
  rfl
end aux_sym_6671.aux_sym_4504.Y
