module
public import Proofs.Scheme.SchemeSheafIdeal6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778

open CategoryTheory AlgebraicGeometry Limits

public theorem aux_lem_26258 : AuxNs1423 := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := aux_lem_14357 𝒩
  have h_step_18731 := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, h_step_25586, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.aux_sym_7162 ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.aux_sym_7162
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen h_step_25586⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let aux_sym_10732 : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have h_step_35114 : IsPushout aux_sym_10732 (CommRingCat.ofHom (algebraMap R L)) (𝒩.aux_sym_7162.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [aux_sym_10732])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := aux_sym_10732.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.aux_sym_7162.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (aux_sym_10732 ≫ 𝒩.aux_sym_7162.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) h_step_35114.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp h_step_35114
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.auxDef_212
  let j := (𝒩.aux_sym_7162.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (auxDef_3155 𝒩 h).hom (𝒩.left.presheaf.germ U z h_step_25586 s) = ι (j s) :=
    aux_lem_17270 𝒩 h U h_step_25586 s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) h_step_35114.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp h_step_18731 _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, aux_sym_9440⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨aux_sym_3389, aux_sym_9404⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨aux_sym_5026, hra, aux_sym_10627⟩ := Submonoid.mem_map.mp aux_sym_9440.2
  obtain ⟨aux_sym_8370, aux_sym_9763, hmb⟩ := Submonoid.mem_map.mp aux_sym_9404.2
  have ha' : j a0 = a * j aux_sym_9440 := ha.symm
  have hb' : j aux_sym_3389 = b * j aux_sym_9404 := hb.symm
  have aux_sym_989 : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z h_step_25586 (a0 * aux_sym_9404), 𝒩.left.presheaf.germ U z h_step_25586 (aux_sym_3389 * aux_sym_9440), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← aux_sym_10627, ← hmb]
    exact mul_ne_zero (mul_ne_zero aux_sym_989 (hunit aux_sym_8370 aux_sym_9763)) (hunit aux_sym_5026 hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs778
