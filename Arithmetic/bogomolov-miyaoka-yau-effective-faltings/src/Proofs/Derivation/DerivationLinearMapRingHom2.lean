import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs2386

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

noncomputable def derivationLinearMapRingHomDef (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : AuxNs1031 d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem eq_of_derivation_lem_460 (hL : AuxNs2638) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : AuxNs1031 d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.fld_949 Ω F X.D (derivationLinearMapRingHomDef X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem aux_mem_lem_15 (hL : AuxNs2638) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : AuxNs1031 d a) (aux_sym_10493 : ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 0 (a P.aux_sym_350)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.aux_sym_7194
  unfold Frame.R at hq ⊢
  rw [hL.aux_sym_3971] at hq ⊢
  intro P
  have h_step_38416 := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h_step_38416 ⊢
  have hz : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hL.fld_1474
  obtain ⟨hw, hK⟩ := X.aux_ne_zero_lem_1183 hL.fld_124 hL.aux_sym_4124 hL.fld_949 hL.fld_1197 P hz
  have h_step_44293 := eq_of_derivation_lem_460 hL X ha P.aux_sym_350
  have h_step_48051 : a P.aux_sym_350 ∈ P.R := (hL.aux_sym_1768 Ω F P _).mpr (aux_sym_10493 P)
  rw [hK] at h_step_38416 ⊢
  set z := P.aux_sym_350
  set w := X.D z
  have aux_sym_8602 : q / w ^ 3 ∈ P.R := by
    rw [hL.aux_sym_1768]
    rcases h_step_38416 with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases aux_sym_2439 : q = 0
      · left; rw [aux_sym_2439, zero_div]
      · right
        rw [P.aux_eq_lem_10546 hM aux_sym_2439 (pow_ne_zero 3 hw), P.aux_lem_108 hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have h_step_19629 : q = w ^ 3 * h := by rw [hh]; field_simp
  have h_step_1592 := ((hL.fld_264 Ω F P z a d hz ha).1).mpr h_step_48051
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have h_step_48281 := ((hL.fld_264 Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have h_step_42392 : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (h_step_1592 h aux_sym_8602) (mul_mem (mul_mem ?_ aux_sym_8602) (h_step_48281 _ h_step_48051))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, h_step_44293, h_step_19629, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.aux_sym_61 w) = 3 * P.aux_sym_61 w + 0 by ring]
  refine P.aux_sym_1014 hM ?_ ((hL.aux_sym_1768 Ω F P _).mp h_step_42392)
  right
  rw [P.aux_lem_108 hM hw]
  push_cast
  rfl

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs2386
