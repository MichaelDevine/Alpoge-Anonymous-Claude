import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2

namespace AuxNs6572
namespace AuxNs1605

open MvPolynomial

section h_step_807

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def mvpolyAlgHomDef_20 :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] mvpolyAlgHomDef_20

theorem mvpoly_lem_27 :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def mvpolyAlgHomAevalDef_4 :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def mvpolyDef_175 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (mvpolyAlgHomAevalDef_4 k ι κ).toRingHom.toAlgebra

end h_step_807

section h_step_6558

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def mvpolyRingHomEvalDef_13 :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem aux_eq_lem_6369 (a : k) :
    mvpolyRingHomEvalDef_13 k ι κ (C (C a)) = C a := by
  simp [mvpolyRingHomEvalDef_13]

private theorem aux_eq_lem_377 (i : ι) :
    mvpolyRingHomEvalDef_13 k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [mvpolyRingHomEvalDef_13]

private theorem aux_eq_lem_6861 (j : κ) :
    mvpolyRingHomEvalDef_13 k ι κ (X j) = X (Sum.inr j) := by
  simp [mvpolyRingHomEvalDef_13]

private theorem aux_eq_lem_15175 (a : k) :
    mvpolyAlgHomAevalDef_4 k ι κ (C a) = C (C a) := by
  simp only [mvpolyAlgHomAevalDef_4, MvPolynomial.aeval_C]
  rfl

private theorem aux_eq_lem_14312 (i : ι) :
    mvpolyAlgHomAevalDef_4 k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [mvpolyAlgHomAevalDef_4]

private theorem aux_eq_lem_10315 (j : κ) :
    mvpolyAlgHomAevalDef_4 k ι κ (X (Sum.inr j)) = X j := by
  simp [mvpolyAlgHomAevalDef_4]

private theorem eq_of_mvpoly_lem_73 (p : MvPolynomial (ι ⊕ κ) k) :
    mvpolyRingHomEvalDef_13 k ι κ (mvpolyAlgHomAevalDef_4 k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [aux_eq_lem_15175, aux_eq_lem_6369]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, aux_eq_lem_14312, aux_eq_lem_377]
    · simp only [map_mul, hq, aux_eq_lem_10315, aux_eq_lem_6861]

private theorem eq_of_mvpoly_lem_240 (r : MvPolynomial ι k) :
    mvpolyAlgHomAevalDef_4 k ι κ (mvpolyRingHomEvalDef_13 k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [aux_eq_lem_6369, aux_eq_lem_15175]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, aux_eq_lem_377, aux_eq_lem_14312]

private theorem eq_of_mvpoly_lem_286 (q : MvPolynomial κ (MvPolynomial ι k)) :
    mvpolyAlgHomAevalDef_4 k ι κ (mvpolyRingHomEvalDef_13 k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact eq_of_mvpoly_lem_240 k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, aux_eq_lem_6861, aux_eq_lem_10315]

private theorem aux_bijective_lem_22 :
    Function.Bijective (mvpolyAlgHomAevalDef_4 k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (eq_of_mvpoly_lem_73 k ι κ)
  · exact fun q => ⟨mvpolyRingHomEvalDef_13 k ι κ q, eq_of_mvpoly_lem_286 k ι κ q⟩

attribute [local instance] mvpolyDef_175

private theorem mvpoly_lem_170 :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    aux_bijective_lem_22 k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end h_step_6558

section h_step_31280

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def mvpolyAlgHomDef_25 :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] mvpolyAlgHomDef_25

theorem mvpoly_alg_hom_eq_lem_42 (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end h_step_31280

section h_step_51247

universe u v

private theorem mvpoly_ring_hom_lem_23 (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] (σ : Type*) :
    @Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ A) _ _
      (RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) :=
    RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))
  have : Algebra.FormallyEtale (MvPolynomial σ R)
      (TensorProduct R (MvPolynomial σ R) A) := inferInstance
  have e : TensorProduct R (MvPolynomial σ R) A ≃ₐ[MvPolynomial σ R] MvPolynomial σ A :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv)
      (fun p => by
        have hp : algebraMap (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) A) p
            = p ⊗ₜ[R] (1 : A) := rfl
        have hq : algebraMap (MvPolynomial σ R) (MvPolynomial σ A) p
            = MvPolynomial.map (algebraMap R A) p := rfl
        rw [hp, hq]
        simp)
  exact Algebra.FormallyEtale.of_equiv e

end h_step_51247

section AuxNs5668

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def mvpolyAlgHomAevalDef_10 : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (aux_sym_271 k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def mvpolyDef_281 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (mvpolyAlgHomAevalDef_10 k ι κ S).toRingHom.toAlgebra

attribute [local instance] mvpolyDef_281
attribute [local instance] mvpolyDef_175
attribute [local instance] mvpolyAlgHomDef_25

theorem mvpoly_lem_63 :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((mvpolyAlgHomAevalDef_10 k ι κ S).commutes x).symm

theorem mvpoly_alg_hom_eq_lem_7 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = mvpolyAlgHomAevalDef_10 k ι κ S p := rfl

@[simp] theorem mvpoly_alg_hom_eq_lem_31 (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (aux_sym_271 k ι S i) := by
  simp [mvpoly_alg_hom_eq_lem_7, mvpolyAlgHomAevalDef_10]

@[simp] theorem mvpoly_alg_hom_eq_lem_30 (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [mvpoly_alg_hom_eq_lem_7, mvpolyAlgHomAevalDef_10]

@[simp] theorem mvpoly_eq_lem_19 (i : ι) :
    aux_sym_271 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (aux_sym_271 k ι S i) :=
  (aux_lem_19845 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (mvpoly_alg_hom_eq_lem_31 k ι κ S i)

theorem mvpoly_alg_hom_eq_lem_16 (i : ι) :
    aux_sym_271 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (aux_sym_271 k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact mvpoly_eq_lem_19 k ι κ S i

@[simp] theorem mvpoly_eq_lem_51 (j : κ) :
    aux_sym_271 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (aux_lem_19845 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (mvpoly_alg_hom_eq_lem_30 k ι κ S j)

private theorem mvpoly_alg_hom_eq_lem_22 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = mvpolyAlgHomAevalDef_4 k ι κ p := rfl

theorem mvpoly_lem_296 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, mvpoly_alg_hom_eq_lem_42, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem mvpoly_lem_61 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := mvpoly_lem_296 k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [mvpoly_alg_hom_eq_lem_7, RingHom.comp_apply, mvpoly_alg_hom_eq_lem_22,
      mvpolyAlgHomAevalDef_10, mvpolyAlgHomAevalDef_4, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, mvpoly_alg_hom_eq_lem_7, mvpoly_alg_hom_eq_lem_22,
        mvpolyAlgHomAevalDef_10, mvpolyAlgHomAevalDef_4, mvpoly_alg_hom_eq_lem_42, aux_lem_19845]

theorem mvpoly_lem_284 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := mvpoly_lem_296 k ι κ S
  have := mvpoly_lem_61 k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := mvpoly_lem_170 k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    mvpoly_ring_hom_lem_23 (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem alg_hom_eq_of_mvpoly_lem_19 [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k (ι ⊕ κ) T (Sum.inl i) := by
  rw [aux_lem_19845 k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← aux_lem_19845 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    mvpoly_alg_hom_eq_lem_16 k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem mvpoly_lem_279 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := mvpoly_lem_284 k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end AuxNs5668

end AuxNs1605
end AuxNs6572
