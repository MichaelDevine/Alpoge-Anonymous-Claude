import Proofs.AbelianHeights.DualAbelianHeightsExists
import Proofs.SchemesCurves.NeronSchemesCurves76
import Proofs.SchemesCurves.SchemesCurvesNs36AlgebraSchemesCurvesEq
import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10

noncomputable section

namespace Arithmetic2.AbelianHeights.Dual.SchemesCurvesNs530

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem schemes_curves_eq_lem_1064 (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev sum_prod_mem_of_mvpoly_poly_lem (A B : AbelianVariety K) : AbelianVariety K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := schemes_curves_eq_lem_1064 _ _

def schemesCurvesDef_496 (A B : AbelianVariety K) {R : Type} [CommRing R] (i : K →+* R) :
    (sum_prod_mem_of_mvpoly_poly_lem A B).points_2 i ≃+ A.points_2 i × B.points_2 i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem card_prop_lem_72 {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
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

private def schemesCurvesDef_238 (A : AbelianVariety K) : ArtinGaloisNs790.SchemesCurvesNs602 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem schemes_curves_eq_lem_338 {K : SchemesCurvesGaloisNs4.AlgClosureLoc10} (A B : AbelianVariety K) : (sum_prod_mem_of_mvpoly_poly_lem A B).dim = A.dim + B.dim := by
  have T := SchemesCurvesNs36.schemes_curves_eq_lem_2082 PolynomialRingsNs410.sumDef_10
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.points_2 i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (schemesCurvesDef_238 A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.points_2 i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (schemesCurvesDef_238 B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (sum_prod_mem_of_mvpoly_poly_lem A B).points_2 i) 2).ker = 2 ^ (2 * (sum_prod_mem_of_mvpoly_poly_lem A B).dim) :=
    T K (schemesCurvesDef_238 (sum_prod_mem_of_mvpoly_poly_lem A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (sum_prod_mem_of_mvpoly_poly_lem A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, card_prop_lem_72 (schemesCurvesDef_496 A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem schemes_curves_prop_lem_1254 [NumberField K] {A B : AbelianVariety K} (hA : IsAbelianHeightsExistsPred154 A)
    (hB : IsAbelianHeightsExistsPred154 B) : IsAbelianHeightsExistsPred154 (sum_prod_mem_of_mvpoly_poly_lem A B) := by
  obtain ⟨h_step_hyp_38778, polynomial_rings_eq_lem_1446⟩ := hA
  obtain ⟨h_step_hyp_51582, pB⟩ := hB
  have := h_step_hyp_38778.smooth
  have := h_step_hyp_51582.smooth
  have := h_step_hyp_38778.separated
  have := h_step_hyp_51582.separated
  have := h_step_hyp_38778.quasiCompact
  have := h_step_hyp_51582.quasiCompact
  have h_step_hyp_23128 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_hyp_38778.generic ≫ h_step_hyp_38778.hom :=
    h_step_hyp_38778.isPullback.w.symm
  have h_step_hyp_51692 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_hyp_51582.generic ≫ h_step_hyp_51582.hom :=
    h_step_hyp_51582.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_hyp_51582.generic) (pullback.fst A.toOver.hom B.toOver.hom)
      h_step_hyp_51582.hom (h_step_hyp_38778.generic ≫ h_step_hyp_38778.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_step_hyp_51582.isPullback
    rwa [h_step_hyp_23128] at this
  have top : IsPullback (pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_step_hyp_38778.hom h_step_hyp_51582.hom) h_step_hyp_38778.generic :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692 ≫ pullback.snd h_step_hyp_38778.hom h_step_hyp_51582.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_hyp_51582.generic from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_step_hyp_38778.hom h_step_hyp_51582.hom).flip
  exact ⟨{ left := pullback h_step_hyp_38778.hom h_step_hyp_51582.hom
           hom := pullback.fst h_step_hyp_38778.hom h_step_hyp_51582.hom ≫ h_step_hyp_38778.hom
           smooth := inferInstance
           separated := inferInstance
           quasiCompact := inferInstance
           generic := pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692
           isPullback := top.paste_vert h_step_hyp_38778.isPullback }, inferInstanceAs (IsProper (pullback.fst h_step_hyp_38778.hom h_step_hyp_51582.hom ≫ h_step_hyp_38778.hom))⟩

theorem prime_eq_zero_lem_22 : (Neron.schemesCurvesDef_76 K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end SchemesCurvesNs530

open CategoryTheory AlgebraicGeometry NumberField in
theorem schemes_curves_eq_lem_3974 : SchemesCurvesNs530 := fun K _ =>
  ⟨⟨Neron.schemesCurvesDef_76 K, SchemesCurvesNs530.prime_eq_zero_lem_22, Neron.schemesCurvesDef_340 K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨SchemesCurvesNs530.sum_prod_mem_of_mvpoly_poly_lem A B, SchemesCurvesNs530.schemes_curves_eq_lem_338 A B, SchemesCurvesNs530.schemes_curves_prop_lem_1254 hA hB⟩⟩

end Arithmetic2.AbelianHeights.Dual
