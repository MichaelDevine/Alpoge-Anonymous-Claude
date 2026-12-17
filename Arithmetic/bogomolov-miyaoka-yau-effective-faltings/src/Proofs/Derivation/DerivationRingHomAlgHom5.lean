import Proofs.Galois.GaloisIntermediateFieldValuation4

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

namespace DerivationRingHomNs

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def ringHomDef_158 (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance h_step_40397 (σ : k ≃+* k) : Field (ringHomDef_158 k F σ) := inferInstanceAs (Field F)

instance h_step_55980 (σ : k ≃+* k) : Algebra k (ringHomDef_158 k F σ) :=
  @RingHom.toAlgebra k (ringHomDef_158 k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def auxDef_10893 (σ : k ≃+* k) : F ≃+* ringHomDef_158 k F σ := RingEquiv.refl F

def ringHomAlgHomDef_36 (σ : k ≃+* k) : AuxNs1877 k F (ringHomDef_158 k F σ) where
  σ := auxDef_10893 σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def ringHomDef_54 (σ : k ≃+* k) : AuxNs1877 k (ringHomDef_158 k F σ) F where
  σ := (auxDef_10893 σ).symm
  τ := σ.symm
  comm _ := rfl

def derivationRingHomAlgHomDef_10 (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (ringHomDef_158 k F σ) (ringHomDef_158 k F σ) where
  toFun f := auxDef_10893 σ (D ((auxDef_10893 σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show auxDef_10893 σ (D (algebraMap k F (σ.symm c) * (auxDef_10893 σ).symm f)) =
      auxDef_10893 σ (algebraMap k F (σ.symm c) * D ((auxDef_10893 σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def auxDef_2266 (σ : k ≃+* k) (X : Frame k F) : Frame k (ringHomDef_158 k F σ) where
  x := auxDef_10893 σ X.x
  D := derivationRingHomAlgHomDef_10 σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem aux_iff_lem_290 (hT : auxDef_5780) [AuxNs699 k F] (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F)
    (n : ℤ) (f : F) : (P.aux_sym_166 φ).aux_decl_218 n (φ.σ f) ↔ P.aux_decl_218 n f := by
  unfold aux_sym_9762.aux_decl_218
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem aux_eq_lem_16566 (L : AuxNs2638) [AuxNs699 k F] [AuxNs699 k F'] (φ : AuxNs1877 k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : aux_sym_9762 k F) :
    X'.K (P.aux_sym_166 φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.fld_1474 k F P
  have hz' : (P.aux_sym_166 φ).aux_sym_61 (φ.σ z) = 1 := by rw [(L.fld_2163 k F F' φ P z).1, hz]
  rw [L.fld_1197 k F' X' _ _ hz', L.fld_1197 k F X P z hz, ← hD, (L.fld_2163 k F F' φ P _).1]

theorem aux_mem_lem_965 (L : AuxNs2638) [AuxNs699 k F] [AuxNs699 k F'] (φ : AuxNs1877 k F F')
    (ψ : AuxNs1877 k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.aux_sym_3971] at hq ⊢
  intro P'
  have h := hq (P'.aux_sym_166 ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [aux_eq_lem_16566 L ψ X' X hD P', ← hψφ q] at h
  exact (aux_iff_lem_290 L.fld_2163 ψ P' _ _).1 h

end DerivationRingHomNs

open DerivationRingHomNs in
theorem aux_lem_25773 : auxDef_2981 := by
  intro L k F _ _ _ _ X σ
  have hG := L.fld_1310 k F (ringHomDef_158 k F σ) (ringHomAlgHomDef_36 σ)
  have := hG.1
  refine ⟨ringHomDef_158 k F σ, inferInstance, inferInstance, hG.1, auxDef_2266 σ X, auxDef_10893 σ,
    (ringHomAlgHomDef_36 σ).comm, hG.2, fun n q => ⟨aux_mem_lem_965 L (ringHomAlgHomDef_36 σ) (ringHomDef_54 σ)
      (fun _ => rfl) X (auxDef_2266 σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact aux_mem_lem_965 L (ringHomDef_54 σ) (ringHomAlgHomDef_36 σ) (fun _ => rfl) (auxDef_2266 σ X) X
    (fun _ => rfl) n _ h

end aux_sym_5167.AuxNs6291.Pair
