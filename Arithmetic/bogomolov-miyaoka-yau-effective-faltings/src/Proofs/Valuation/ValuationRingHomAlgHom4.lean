import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace ValuationRingHomNs

def aux_decl_16 {L : Type} [Field L] {S : AuxNs5357 L} (I : S.AuxNs199 S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem aux_bijective_lem_38 {L : Type} [Field L] {S : AuxNs5357 L} (I : S.AuxNs199 S) : Function.Bijective (aux_decl_16 I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end ValuationRingHomNs

theorem aux_lem_14922 : auxDef_3645 := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, aux_sym_9517, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (aux_sym_369 C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have aux_sym_6589 : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := aux_sym_7635 ▸ hσ
  let G : AuxNs120 S := ⟨I, (AlgEquiv.ofBijective _ (ValuationRingHomNs.aux_bijective_lem_38 I)).symm, .ofBijective _ aux_sym_9517, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (ValuationRingHomNs.aux_bijective_lem_38 I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, aux_sym_5959⟩
  refine ⟨G, fun k => ?_, aux_sym_8537⟩
  have hρ : ∀ (k : ℕ) f, (aux_sym_369 C (γ ^ (k + 1))).σ f = C.ρ γ ((aux_sym_369 C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (aux_sym_369 C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.aux_sym_166 (aux_sym_369 C (γ ^ 0)) = x := aux_sym_9762.aux_eq_lem_14664 (by
        ext a
        change (aux_sym_369 C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact aux_sym_6589 _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (aux_sym_4725 _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.aux_sym_166 (aux_sym_369 C (γ ^ (k + 1))) = (x.aux_sym_166 (aux_sym_369 C (γ ^ k))).aux_sym_166 (aux_sym_369 C γ) :=
        aux_sym_9762.aux_eq_lem_14664 (by
          ext a
          obtain ⟨a, rfl⟩ := (aux_sym_369 C (γ ^ (k + 1))).σ.surjective a
          change (aux_sym_369 C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (aux_sym_369 C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact aux_sym_6145 _ _

end aux_sym_5167.AuxNs6291.AuxNs3879
