import Proofs.Submodule.SubmoduleLinearMapRingHom2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395.AuxNs4214

open aux_sym_5167.AuxNs6291

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_eq_lem_12263 (hO : derivationDef_38) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let D' : Derivation Ω F F :=
    { toFun := fun f => j (X.D (j.symm f))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun c a => by
        change j (X.D (j.symm (c • a))) = c • j (X.D (j.symm a))
        rw [Algebra.smul_def, map_mul, hs, ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def,
          map_mul, hj, RingEquiv.apply_symm_apply, ← Algebra.smul_def]
      map_one_eq_zero' := by
        change j (X.D (j.symm 1)) = 0
        rw [map_one, X.D.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change j (X.D (j.symm (a * b))) = a • j (X.D (j.symm b)) + b • j (X.D (j.symm a))
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.apply_symm_apply] }
  have h_step_12819 : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [h_step_12819, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem aux_eq_lem_16566 (cl : AuxNs2638) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : aux_sym_9762 Ω F) :
    X.K (P.aux_sym_166 ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.aux_eq_lem_12895 cl.fld_1474
  have hz : (P.aux_sym_166 ⟨j, σ, hj⟩).aux_sym_61 (j P.aux_sym_350) = 1 :=
    ((cl.fld_2163 Ω F F ⟨j, σ, hj⟩ P P.aux_sym_350).1).trans hp
  rw [(X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 _ hz).2,
    (X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P hp).2,
    aux_eq_lem_12263 cl.fld_949 X j σ hj hx, (cl.fld_2163 Ω F F ⟨j, σ, hj⟩ P _).1]

theorem of_complex_lem_321 [Algebra ℂ Ω] (cl : AuxNs2638) (X : Frame Ω F) (hx : X.x ∈ aux_sym_10631 Ω F) :
    AuxNs99 (aux_sym_2217 Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.aux_sym_3971] at hq ⊢
  intro Q
  let φ : AuxNs1877 Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := aux_eq_lem_16566 cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have h_step_26621 := (cl.fld_2163 Ω F F φ Q (j q)).1
  change (Q.aux_sym_166 φ).aux_sym_61 (j.symm (j q)) = Q.aux_sym_61 (j q) at h_step_26621
  rw [RingEquiv.symm_apply_apply] at h_step_26621
  rcases hq (Q.aux_sym_166 φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.aux_sym_166 φ)) ≤ (Q.aux_sym_166 φ).aux_sym_61 q at h
    rw [hK, h_step_26621] at h
    exact h

end aux_sym_5167.AuxNs6291.AuxNs395.AuxNs4214
