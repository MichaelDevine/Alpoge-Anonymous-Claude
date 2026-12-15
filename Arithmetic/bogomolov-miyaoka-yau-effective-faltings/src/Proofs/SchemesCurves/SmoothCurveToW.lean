import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs942

open CategoryTheory AlgebraicGeometry IsLocalRing Module

variable {F : Type} [Field F] (C : SmoothCurve F)

def toW (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = localRing y) :
    C.X.presheaf.stalk y →+* W :=
  (algebraMap (C.X.presheaf.stalk y) C.field).codRestrict W fun a => by
    have h : algebraMap (C.X.presheaf.stalk y) C.field a ∈ localRing y := ⟨a, rfl⟩
    rw [← hW] at h
    exact h

lemma bij_prop_lem_50 (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = localRing y) :
    Function.Bijective (toW C y W hW) := by
  refine ⟨fun a b h => IsFractionRing.injective (C.X.presheaf.stalk y) C.field
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨f, hf⟩
  have h : f ∈ localRing y := by rw [← hW]; exact hf
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, rfl⟩

lemma val_iff_lem_182 (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = localRing y)
    (f : C.field) : VanishesAt y f ↔ W.valuation f < 1 := by
  have hb := bij_prop_lem_50 C y W hW
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine (W.valuation_lt_one_iff (toW C y W hW a)).1 ?_
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    intro hu
    exact ha ((isUnit_map_iff (RingEquiv.ofBijective _ hb) a).1 hu)
  · intro hf
    have h_mem_hyp_3396 : f ∈ W := W.mem_of_valuation_le_one f hf.le
    obtain ⟨a, ha⟩ := hb.2 ⟨f, h_mem_hyp_3396⟩
    refine ⟨a, ?_, congrArg Subtype.val ha⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (W.valuation_lt_one_iff ⟨f, h_mem_hyp_3396⟩).2 hf
    rw [mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 (ha ▸ hu.map (toW C y W hW))

lemma schemes_curves_exists_lem_254 : localRing (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp [RingHom.algebraMap_toAlgebra]

lemma polynomial_rings_eq_lem_5426 (hB : CoreArithmeticStruct334) : ∃ V : ValuationSubring C.field, Over F V ∧ V ≠ ⊤ := by
  obtain ⟨⟨t, ht, -⟩, -⟩ := hB.val_fld_5968 F C
  have : IsIntegrallyClosedIn (integralClosure F C.field).toSubring C.field :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure F C.field) C.field)
  have hR : t ∉ (integralClosure F C.field).toSubring := fun h => ht h.isAlgebraic
  obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine ⟨V, fun c => hV (isIntegral_algebraMap (R := F) (A := C.field) (x := c)), ?_⟩
  rintro rfl
  exact htV trivial

lemma closed_iff_lem (hB : CoreArithmeticStruct334) (y : C.X) (W : ValuationSubring C.field)
    (hW : W.toSubring = localRing y) : IsClosed {y} ↔ W ≠ ⊤ := by
  obtain ⟨-, e, he⟩ := hB.val_fld_5968 F C
  have h_eq_hyp_1750 : W = (e y).1 := ValuationSubring.toSubring_injective (hW.trans (he y).1.symm)
  constructor
  · intro hc h_prod_eq_hyp_8
    have hη : (e (genericPoint C.X)).1.toSubring = ⊤ := (he _).1.trans (schemes_curves_exists_lem_254 C)
    have h_step_hyp_4874 : y = genericPoint C.X := by
      refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
      rw [← h_eq_hyp_1750, hη, h_prod_eq_hyp_8]
      exact eq_top_iff.2 fun x _ => trivial
    obtain ⟨V, hV, h_ne_hyp_236⟩ := polynomial_rings_eq_lem_5426 C hB
    have huniv : ({genericPoint C.X} : Set C.X) = Set.univ := by
      have h1 := (genericPoint_spec C.X).def
      rw [h_step_hyp_4874] at hc
      rw [hc.closure_eq] at h1
      exact h1
    have hx : e.symm ⟨V, hV⟩ = genericPoint C.X := by
      have : e.symm ⟨V, hV⟩ ∈ ({genericPoint C.X} : Set C.X) := huniv ▸ Set.mem_univ _
      exact this
    apply h_ne_hyp_236
    have h2 : (e (e.symm ⟨V, hV⟩)).1.toSubring = ⊤ := hx ▸ hη
    rw [Equiv.apply_symm_apply] at h2
    refine eq_top_iff.2 fun f _ => ?_
    have : f ∈ V.toSubring := h2 ▸ Subring.mem_top f
    exact this
  · intro h
    rw [h_eq_hyp_1750] at h
    exact ((he y).2 h).1

lemma surj_eq_of_prime_lem (p : PrimeSpectrum F) : Function.Surjective (StructureSheaf.toStalk F p).hom := by
  intro s
  set s' : ↑((Spec.structureSheaf F).presheaf.stalk p) := s
  obtain ⟨⟨a, u⟩, h⟩ :=
    IsLocalization.surj (S := (Spec.structureSheaf F).presheaf.stalk p) p.asIdeal.primeCompl s'
  have hu : (u : F) ≠ 0 := fun h0 => u.2 (h0 ▸ p.asIdeal.zero_mem)
  refine ⟨a * (u : F)⁻¹, ?_⟩
  change algebraMap F ((Spec.structureSheaf F).presheaf.stalk p) (a * (u : F)⁻¹) = s'
  simp only at h
  rw [map_mul, ← h, mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, mul_one]

lemma degree_2 (y : C.X) (W : ValuationSubring C.field) (hW : W.toSubring = localRing y)
    (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω) (hρ : Function.Surjective ρ)
    (h_step_hyp_29670 : ∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) :
    C.hom.residueDegree y = finrank F Ω := by
  have hb := bij_prop_lem_50 C y W hW
  have det_exists_lem_30 : RingHom.ker ρ = maximalIdeal W := by
    have := RingHom.ker_isMaximal_of_surjective ρ hρ
    exact IsLocalRing.eq_maximalIdeal this
  let g : C.X.presheaf.stalk y →+* Ω := ρ.comp (toW C y W hW)
  have : IsLocalHom g := ⟨fun a ha => by
    have h1 : toW C y W hW a ∉ RingHom.ker ρ := by
      rw [RingHom.mem_ker]; exact ha.ne_zero
    rw [det_exists_lem_30, mem_maximalIdeal, mem_nonunits_iff, not_not] at h1
    exact (isUnit_map_iff (RingEquiv.ofBijective _ hb) a).1 h1⟩
  let ψ : C.X.residueField y →+* Ω := IsLocalRing.ResidueField.lift g
  have hψ : Function.Bijective ψ := by
    refine ⟨ψ.injective, fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hρ w
    obtain ⟨a, rfl⟩ := hb.2 v
    exact ⟨IsLocalRing.residue _ a, rfl⟩
  let pt := C.hom.base y
  let h_step_hyp_48996 : F →+* (Spec (.of F)).residueField pt :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (Spec (.of F)).presheaf.germ ⊤ pt trivial ≫
      (Spec (.of F)).residue pt).hom
  have h_step_hyp_61480 : Function.Bijective h_step_hyp_48996 := by
    refine ⟨h_step_hyp_48996.injective, fun z => ?_⟩
    obtain ⟨s, rfl⟩ := (Spec (.of F)).residue_surjective pt z
    obtain ⟨a, ha⟩ := surj_eq_of_prime_lem pt s
    exact ⟨a, by rw [← ha]; rfl⟩
  have hc : (algebraMap F Ω).comp (RingEquiv.ofBijective h_step_hyp_48996 h_step_hyp_61480).symm.toRingHom =
      (RingEquiv.ofBijective ψ hψ).toRingHom.comp (C.hom.residueFieldMap y).hom := by
    ext b
    obtain ⟨a, rfl⟩ := h_step_hyp_61480.2 b
    have e1 : (RingEquiv.ofBijective h_step_hyp_48996 h_step_hyp_61480).symm (h_step_hyp_48996 a) = a :=
      (RingEquiv.ofBijective h_step_hyp_48996 h_step_hyp_61480).symm_apply_apply a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e1]
    have e2 := congrArg (fun h => h.hom ((Spec (.of F)).presheaf.germ ⊤ pt trivial
      ((Scheme.ΓSpecIso (.of F)).inv a))) (Scheme.residue_residueFieldMap (f := C.hom) y)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2
    rw [RingEquiv.ofBijective_apply,
      show (C.hom.residueFieldMap y).hom (h_step_hyp_48996 a) = _ from e2]
    refine (h_step_hyp_29670 a (toW C y W hW (C.hom.stalkMap y ((Spec (.of F)).presheaf.germ ⊤ pt trivial
      ((Scheme.ΓSpecIso (.of F)).inv a)))) ?_).symm
    show algebraMap (C.X.presheaf.stalk y) C.field (C.hom.stalkMap y _) = _
    have : Nonempty (C.hom ⁻¹ᵁ ⊤) := ⟨⟨y, trivial⟩⟩
    erw [Scheme.Hom.germ_stalkMap_apply, Scheme.algebraMap_germ_eq_germToFunctionField]
    rfl
  rw [Scheme.Hom.residueDegree]
  let _ : Algebra ((Spec (.of F)).residueField pt) (C.X.residueField y) :=
    (C.hom.residueFieldMap y).hom.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective h_step_hyp_48996 h_step_hyp_61480).symm
    (RingEquiv.ofBijective ψ hψ) hc

end SchemesCurvesNs942

theorem SchemesCurvesNs942 : IsWittSubspaceEqPred110 := by
  intro hB F _ C y W hW
  refine ⟨SchemesCurvesNs942.val_iff_lem_182 C y W hW, SchemesCurvesNs942.closed_iff_lem C hB y W hW, ?_⟩
  intro Ω _ _ ρ hρ h_step_hyp_29670
  exact SchemesCurvesNs942.degree_2 C y W hW Ω ρ hρ h_step_hyp_29670

end Arithmetic2.SmoothCurve
