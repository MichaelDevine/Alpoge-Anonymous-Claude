import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

open MvPolynomial

section h_step_hyp_976

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def mvpolyPolyDef_920 :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] mvpolyPolyDef_920

theorem mvpoly_poly_prop_lem_36 :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def mvpolyPolyDef_274 :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def mvpolyPolyDef_768 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (mvpolyPolyDef_274 k ι κ).toRingHom.toAlgebra

end h_step_hyp_976

section h_step_hyp_7476

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def mvpolyPolyDef_1192 :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem schemes_curves_eq_lem_1566 (a : k) :
    mvpolyPolyDef_1192 k ι κ (C (C a)) = C a := by
  simp [mvpolyPolyDef_1192]

private theorem schemes_curves_eq_lem_56 (i : ι) :
    mvpolyPolyDef_1192 k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [mvpolyPolyDef_1192]

private theorem schemes_curves_eq_lem_1700 (j : κ) :
    mvpolyPolyDef_1192 k ι κ (X j) = X (Sum.inr j) := by
  simp [mvpolyPolyDef_1192]

private theorem schemes_curves_eq_lem_3724 (a : k) :
    mvpolyPolyDef_274 k ι κ (C a) = C (C a) := by
  simp only [mvpolyPolyDef_274, MvPolynomial.aeval_C]
  rfl

private theorem schemes_curves_eq_lem_3486 (i : ι) :
    mvpolyPolyDef_274 k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [mvpolyPolyDef_274]

private theorem schemes_curves_eq_lem_2540 (j : κ) :
    mvpolyPolyDef_274 k ι κ (X (Sum.inr j)) = X j := by
  simp [mvpolyPolyDef_274]

private theorem schemes_curves_eq_of_mvpoly_poly_lem_38 (p : MvPolynomial (ι ⊕ κ) k) :
    mvpolyPolyDef_1192 k ι κ (mvpolyPolyDef_274 k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [schemes_curves_eq_lem_3724, schemes_curves_eq_lem_1566]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, schemes_curves_eq_lem_3486, schemes_curves_eq_lem_56]
    · simp only [map_mul, hq, schemes_curves_eq_lem_2540, schemes_curves_eq_lem_1700]

private theorem schemes_curves_eq_of_mvpoly_poly_lem_134 (r : MvPolynomial ι k) :
    mvpolyPolyDef_274 k ι κ (mvpolyPolyDef_1192 k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [schemes_curves_eq_lem_1566, schemes_curves_eq_lem_3724]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, schemes_curves_eq_lem_56, schemes_curves_eq_lem_3486]

private theorem schemes_curves_eq_of_mvpoly_poly_lem_164 (q : MvPolynomial κ (MvPolynomial ι k)) :
    mvpolyPolyDef_274 k ι κ (mvpolyPolyDef_1192 k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact schemes_curves_eq_of_mvpoly_poly_lem_134 k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, schemes_curves_eq_lem_1700, schemes_curves_eq_lem_2540]

private theorem bij_prop_lem_26 :
    Function.Bijective (mvpolyPolyDef_274 k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (schemes_curves_eq_of_mvpoly_poly_lem_38 k ι κ)
  · exact fun q => ⟨mvpolyPolyDef_1192 k ι κ q, schemes_curves_eq_of_mvpoly_poly_lem_164 k ι κ q⟩

attribute [local instance] mvpolyPolyDef_768

private theorem mvpoly_poly_prop_lem_210 :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    bij_prop_lem_26 k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end h_step_hyp_7476

section h_step_hyp_35482

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def mvpolyPolyDef_1196 :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] mvpolyPolyDef_1196

theorem mvpoly_poly_eq_lem_1724 (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end h_step_hyp_35482

section h_step_hyp_57918

universe u v

private theorem mvpoly_poly_prop_lem_386 (R : Type u) [CommRing R] (A : Type v) [CommRing A]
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

end h_step_hyp_57918

section SchemesCurvesNs798

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def mvpolyPolyDef_446 : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (artinGaloisDef_50 k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def mvpolyPolyDef_1168 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (mvpolyPolyDef_446 k ι κ S).toRingHom.toAlgebra

attribute [local instance] mvpolyPolyDef_1168
attribute [local instance] mvpolyPolyDef_768
attribute [local instance] mvpolyPolyDef_1196

theorem mvpoly_poly_prop_lem_88 :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((mvpolyPolyDef_446 k ι κ S).commutes x).symm

theorem mvpoly_poly_eq_lem_250 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = mvpolyPolyDef_446 k ι κ S p := rfl

@[simp] theorem mvpoly_poly_eq_lem_1332 (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (artinGaloisDef_50 k ι S i) := by
  simp [mvpoly_poly_eq_lem_250, mvpolyPolyDef_446]

@[simp] theorem mvpoly_poly_eq_lem_1242 (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [mvpoly_poly_eq_lem_250, mvpolyPolyDef_446]

@[simp] theorem mvpoly_poly_eq_lem_202 (i : ι) :
    artinGaloisDef_50 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (artinGaloisDef_50 k ι S i) :=
  (schemes_curves_eq_lem_2450 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (mvpoly_poly_eq_lem_1332 k ι κ S i)

theorem mvpoly_poly_eq_lem_710 (i : ι) :
    artinGaloisDef_50 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (artinGaloisDef_50 k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact mvpoly_poly_eq_lem_202 k ι κ S i

@[simp] theorem mvpoly_poly_eq_lem_610 (j : κ) :
    artinGaloisDef_50 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (schemes_curves_eq_lem_2450 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (mvpoly_poly_eq_lem_1242 k ι κ S j)

private theorem mvpoly_poly_eq_lem_842 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = mvpolyPolyDef_274 k ι κ p := rfl

theorem mvpoly_poly_prop_lem_362 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, mvpoly_poly_eq_lem_1724, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem mvpoly_poly_prop_lem_84 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := mvpoly_poly_prop_lem_362 k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [mvpoly_poly_eq_lem_250, RingHom.comp_apply, mvpoly_poly_eq_lem_842,
      mvpolyPolyDef_446, mvpolyPolyDef_274, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, mvpoly_poly_eq_lem_250, mvpoly_poly_eq_lem_842,
        mvpolyPolyDef_446, mvpolyPolyDef_274, mvpoly_poly_eq_lem_1724, schemes_curves_eq_lem_2450]

theorem mvpoly_poly_prop_lem_350 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := mvpoly_poly_prop_lem_362 k ι κ S
  have := mvpoly_poly_prop_lem_84 k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := mvpoly_poly_prop_lem_210 k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    mvpoly_poly_prop_lem_386 (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem schemes_curves_eq_of_mvpoly_poly_lem_140 [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k (ι ⊕ κ) T (Sum.inl i) := by
  rw [schemes_curves_eq_lem_2450 k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← schemes_curves_eq_lem_2450 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    mvpoly_poly_eq_lem_710 k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem mvpoly_poly_prop_lem_346 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := mvpoly_poly_prop_lem_350 k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end SchemesCurvesNs798

end SchemesCurvesNs228
end SchemesCurvesNs936
