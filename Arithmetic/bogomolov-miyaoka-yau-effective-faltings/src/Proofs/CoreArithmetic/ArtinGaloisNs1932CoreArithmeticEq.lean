import Proofs.MatrixLinear.ArtinGaloisNs1932CoreArithmeticNs50
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs1932

open Arithmetic2.CoreArithmeticNs3662

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem core_arithmetic_eq_lem_18946 (hO : ArtinGaloisStruct190) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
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
  have h_le_hyp_3524 : D' X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [j.symm_apply_eq.2 hx.symm, X.hD, map_one]
  have h := congrArg (fun E : Derivation Ω F F => E (j f)) (hO Ω F X.D D' X.x X.hD)
  simp only [h_le_hyp_3524, one_smul] at h
  change j (X.D (j.symm (j f))) = X.D (j f) at h
  rw [RingEquiv.symm_apply_apply] at h
  exact h.symm

theorem core_arithmetic_eq_lem_25672 (cl : LinearRecurrenceNs64) (X : Frame Ω F) (j : F ≃+* F) (σ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) (hx : j X.x = X.x) (P : Place Ω F) :
    X.K (P.convex_measure_le_lem_14 ⟨j, σ, hj⟩) = X.K P := by
  have hp := P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  have hz : (P.convex_measure_le_lem_14 ⟨j, σ, hj⟩).nat_deg_exists_lem (j P.polynomial_rings_exists_lem_18) = 1 :=
    ((cl.val_fld_4910 Ω F F ⟨j, σ, hj⟩ P P.polynomial_rings_exists_lem_18).1).trans hp
  rw [(X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 _ hz).2,
    (X.matrix_linear_ne_zero_lem_864 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 cl.val_fld_2682 P hp).2,
    core_arithmetic_eq_lem_18946 cl.val_fld_2134 X j σ hj hx, (cl.val_fld_4910 Ω F F ⟨j, σ, hj⟩ P _).1]

theorem core_arithmetic_prop_lem_1446 [Algebra ℂ Ω] (cl : LinearRecurrenceNs64) (X : Frame Ω F) (hx : X.x ∈ mvpolyPolyDef_1390 Ω F) :
    CoreArithmeticNs50 (matrixDef_200 Ω X.K) := by
  intro j σ hj q hq
  have hs : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, AlgEquiv.apply_symm_apply]
  have hxs : j.symm X.x = X.x := j.symm_apply_eq.2 (hx j σ hj).symm
  rw [cl.val_fld_2362] at hq ⊢
  intro Q
  let φ : CoreArithmeticValuesNs2 Ω F F := ⟨j.symm, σ.symm.toRingEquiv, hs⟩
  have hK := core_arithmetic_eq_lem_25672 cl X j.symm σ.symm.toRingEquiv hs hxs Q
  have h_step_hyp_30152 := (cl.val_fld_4910 Ω F F φ Q (j q)).1
  change (Q.convex_measure_le_lem_14 φ).nat_deg_exists_lem (j.symm (j q)) = Q.nat_deg_exists_lem (j q) at h_step_hyp_30152
  rw [RingEquiv.symm_apply_apply] at h_step_hyp_30152
  rcases hq (Q.convex_measure_le_lem_14 φ) with h | h
  · left
    rw [h, map_zero]
  · right
    change -(X.K (Q.convex_measure_le_lem_14 φ)) ≤ (Q.convex_measure_le_lem_14 φ).nat_deg_exists_lem q at h
    rw [hK, h_step_hyp_30152] at h
    exact h

end Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs1932
