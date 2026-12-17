import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly2
import Proofs.Scheme.SchemeAlgHom2
import Proofs.Scheme.SchemeNumberFieldSubmoduleNonempty
import Proofs.NumberField.NumberFieldMod18

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs3683

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem aux_lem_8706 (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev aux_decl_100 (A B : AuxNs6036 K) : AuxNs6036 K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := aux_lem_8706 _ _

def ringHomDef_88 (A B : AuxNs6036 K) {R : Type} [CommRing R] (i : K →+* R) :
    (aux_decl_100 A B).aux_decl_252 i ≃+ A.aux_decl_252 i × B.aux_decl_252 i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem card_lem_121 {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def auxDef_3776 (A : AuxNs6036 K) : AuxNs1944.AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem aux_eq_lem_1388 {K : SchemeGaloisNs.AuxStruct297} (A B : AuxNs6036 K) : (aux_decl_100 A B).dim = A.dim + B.dim := by
  have T := AuxNs372.aux_lem_16877 aux_sym_1701.aux_sym_199
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.aux_decl_252 i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (auxDef_3776 A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.aux_decl_252 i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (auxDef_3776 B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (aux_decl_100 A B).aux_decl_252 i) 2).ker = 2 ^ (2 * (aux_decl_100 A B).dim) :=
    T K (auxDef_3776 (aux_decl_100 A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (aux_decl_100 A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, card_lem_121 (ringHomDef_88 A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem of_number_field_lem_68 [NumberField K] {A B : AuxNs6036 K} (hA : auxDef_7796 A)
    (hB : auxDef_7796 B) : auxDef_7796 (aux_decl_100 A B) := by
  obtain ⟨h_step_34259, aux_sym_2443⟩ := hA
  obtain ⟨h_step_45679, pB⟩ := hB
  have := h_step_34259.smooth
  have := h_step_45679.smooth
  have := h_step_34259.separated
  have := h_step_45679.separated
  have := h_step_34259.fld_16
  have := h_step_45679.fld_16
  have h_step_20475 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_34259.aux_sym_7162 ≫ h_step_34259.hom :=
    h_step_34259.isPullback.w.symm
  have h_step_45774 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_45679.aux_sym_7162 ≫ h_step_45679.hom :=
    h_step_45679.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_45679.aux_sym_7162) (pullback.fst A.toOver.hom B.toOver.hom)
      h_step_45679.hom (h_step_34259.aux_sym_7162 ≫ h_step_34259.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_step_45679.isPullback
    rwa [h_step_20475] at this
  have top : IsPullback (pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_step_34259.hom h_step_45679.hom) h_step_34259.aux_sym_7162 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774 ≫ pullback.snd h_step_34259.hom h_step_45679.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_45679.aux_sym_7162 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_step_34259.hom h_step_45679.hom).flip
  exact ⟨{ left := pullback h_step_34259.hom h_step_45679.hom
           hom := pullback.fst h_step_34259.hom h_step_45679.hom ≫ h_step_34259.hom
           smooth := inferInstance
           separated := inferInstance
           fld_16 := inferInstance
           aux_sym_7162 := pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774
           isPullback := top.paste_vert h_step_34259.isPullback }, inferInstanceAs (IsProper (pullback.fst h_step_34259.hom h_step_45679.hom ≫ h_step_34259.hom))⟩

theorem aux_eq_zero_lem_779 : (AuxNs4886.schemeDef_19 K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end AuxNs3683

open CategoryTheory AlgebraicGeometry NumberField in
theorem aux_lem_32474 : AuxNs3683 := fun K _ =>
  ⟨⟨AuxNs4886.schemeDef_19 K, AuxNs3683.aux_eq_zero_lem_779, AuxNs4886.schemeAlgHomDef_7 K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨AuxNs3683.aux_decl_100 A B, AuxNs3683.aux_eq_lem_1388 A B, AuxNs3683.of_number_field_lem_68 hA hB⟩⟩

end aux_sym_5167.aux_sym_6953.Dual
