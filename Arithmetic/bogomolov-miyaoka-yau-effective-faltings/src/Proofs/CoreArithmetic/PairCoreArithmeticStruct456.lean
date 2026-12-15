import Proofs.ArtinGalois.PairBirational

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

namespace CoreArithmeticNs1062

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def CoreArithmeticStruct456 (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance h_step_hyp_45756 (σ : k ≃+* k) : Field (CoreArithmeticStruct456 k F σ) := inferInstanceAs (Field F)

instance h_step_hyp_63202 (σ : k ≃+* k) : Algebra k (CoreArithmeticStruct456 k F σ) :=
  @RingHom.toAlgebra k (CoreArithmeticStruct456 k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def coreArithmeticDef_2270 (σ : k ≃+* k) : F ≃+* CoreArithmeticStruct456 k F σ := RingEquiv.refl F

def coreArithmeticDef_1236 (σ : k ≃+* k) : CoreArithmeticValuesNs2 k F (CoreArithmeticStruct456 k F σ) where
  σ := coreArithmeticDef_2270 σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def coreArithmeticDef_1050 (σ : k ≃+* k) : CoreArithmeticValuesNs2 k (CoreArithmeticStruct456 k F σ) F where
  σ := (coreArithmeticDef_2270 σ).symm
  τ := σ.symm
  comm _ := rfl

def coreArithmeticDef_1658 (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (CoreArithmeticStruct456 k F σ) (CoreArithmeticStruct456 k F σ) where
  toFun f := coreArithmeticDef_2270 σ (D ((coreArithmeticDef_2270 σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show coreArithmeticDef_2270 σ (D (algebraMap k F (σ.symm c) * (coreArithmeticDef_2270 σ).symm f)) =
      coreArithmeticDef_2270 σ (algebraMap k F (σ.symm c) * D ((coreArithmeticDef_2270 σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def IsSumLtPred6 (σ : k ≃+* k) (X : Frame k F) : Frame k (CoreArithmeticStruct456 k F σ) where
  x := coreArithmeticDef_2270 σ X.x
  D := coreArithmeticDef_1658 σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem core_arithmetic_iff_lem_170 (hT : ArtinGaloisStruct262) [MatrixLinearNs232 k F] (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F)
    (n : ℤ) (f : F) : (P.convex_measure_le_lem_14 φ).suppSumProdDef n (φ.σ f) ↔ P.suppSumProdDef n f := by
  unfold Place.suppSumProdDef
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem core_arithmetic_eq_lem_25672 (L : LinearRecurrenceNs64) [MatrixLinearNs232 k F] [MatrixLinearNs232 k F'] (φ : CoreArithmeticValuesNs2 k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : Place k F) :
    X'.K (P.convex_measure_le_lem_14 φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.val_fld_3306 k F P
  have hz' : (P.convex_measure_le_lem_14 φ).nat_deg_exists_lem (φ.σ z) = 1 := by rw [(L.val_fld_4910 k F F' φ P z).1, hz]
  rw [L.val_fld_2682 k F' X' _ _ hz', L.val_fld_2682 k F X P z hz, ← hD, (L.val_fld_4910 k F F' φ P _).1]

theorem core_arithmetic_mem_lem_470 (L : LinearRecurrenceNs64) [MatrixLinearNs232 k F] [MatrixLinearNs232 k F'] (φ : CoreArithmeticValuesNs2 k F F')
    (ψ : CoreArithmeticValuesNs2 k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.val_fld_2362] at hq ⊢
  intro P'
  have h := hq (P'.convex_measure_le_lem_14 ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [core_arithmetic_eq_lem_25672 L ψ X' X hD P', ← hψφ q] at h
  exact (core_arithmetic_iff_lem_170 L.val_fld_4910 ψ P' _ _).1 h

end CoreArithmeticNs1062

open CoreArithmeticNs1062 in
theorem matrix_linear_eq_lem_10898 : IsArtinGaloisEqPred478 := by
  intro L k F _ _ _ _ X σ
  have hG := L.val_fld_2928 k F (CoreArithmeticStruct456 k F σ) (coreArithmeticDef_1236 σ)
  have := hG.1
  refine ⟨CoreArithmeticStruct456 k F σ, inferInstance, inferInstance, hG.1, IsSumLtPred6 σ X, coreArithmeticDef_2270 σ,
    (coreArithmeticDef_1236 σ).comm, hG.2, fun n q => ⟨core_arithmetic_mem_lem_470 L (coreArithmeticDef_1236 σ) (coreArithmeticDef_1050 σ)
      (fun _ => rfl) X (IsSumLtPred6 σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact core_arithmetic_mem_lem_470 L (coreArithmeticDef_1050 σ) (coreArithmeticDef_1236 σ) (fun _ => rfl) (IsSumLtPred6 σ X) X
    (fun _ => rfl) n _ h

end Arithmetic2.CoreArithmeticNs3662.Pair
