module
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94

open CategoryTheory AlgebraicGeometry Limits

public theorem schemes_curves_eq_lem_3214 : SchemesCurvesNs190 := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := schemes_curves_eq_lem_1768 𝒩
  have h_step_hyp_21180 := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, h_mem_hyp_1992, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.generic ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.generic
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen h_mem_hyp_1992⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let artinGaloisDef_1580 : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have h_step_hyp_39764 : IsPushout artinGaloisDef_1580 (CommRingCat.ofHom (algebraMap R L)) (𝒩.generic.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [artinGaloisDef_1580])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := artinGaloisDef_1580.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.generic.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (artinGaloisDef_1580 ≫ 𝒩.generic.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) h_step_hyp_39764.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp h_step_hyp_39764
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.SchemesCurvesStruct8
  let j := (𝒩.generic.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (schemesCurvesDef_208 𝒩 h).hom (𝒩.left.presheaf.germ U z h_mem_hyp_1992 s) = ι (j s) :=
    schemes_curves_eq_lem_2128 𝒩 h U h_mem_hyp_1992 s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) h_step_hyp_39764.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp h_step_hyp_21180 _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, matrix_eq_lem_2602⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨matrix_linear_eq_lem_4104, coreArithmeticDef_2492⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨mvpoly_poly_tot_deg_exists_lem_18, hra, matrix_linear_mem_lem_2736⟩ := Submonoid.mem_map.mp matrix_eq_lem_2602.2
  obtain ⟨IsCoreArithmeticEqPred2272, core_arithmetic_eq_lem_22782, hmb⟩ := Submonoid.mem_map.mp coreArithmeticDef_2492.2
  have ha' : j a0 = a * j matrix_eq_lem_2602 := ha.symm
  have hb' : j matrix_linear_eq_lem_4104 = b * j coreArithmeticDef_2492 := hb.symm
  have polynomial_rings_eq_lem_496 : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z h_mem_hyp_1992 (a0 * coreArithmeticDef_2492), 𝒩.left.presheaf.germ U z h_mem_hyp_1992 (matrix_linear_eq_lem_4104 * matrix_eq_lem_2602), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← matrix_linear_mem_lem_2736, ← hmb]
    exact mul_ne_zero (mul_ne_zero polynomial_rings_eq_lem_496 (hunit IsCoreArithmeticEqPred2272 core_arithmetic_eq_lem_22782)) (hunit mvpoly_poly_tot_deg_exists_lem_18 hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end Arithmetic2.AbelianHeights.Neron.SchemesCurvesNs94
