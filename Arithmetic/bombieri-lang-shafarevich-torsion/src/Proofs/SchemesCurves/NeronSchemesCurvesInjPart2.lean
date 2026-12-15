module
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEqPart4
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEqPart3
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEq
public import Proofs.SchemesCurves.SchemesCurvesNs94SchemesCurvesEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.Neron

namespace SchemesCurvesNs94

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SchemesCurvesNs618 A R)

theorem schemes_curves_prop_of_inj_lem_6 [IsDomain R] (h_step_hyp_21180 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    schemesCurvesDef_404 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', h_abs_hyp_126, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ h_step_hyp_21180
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.generic (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at h_abs_hyp_126
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.generic.continuous).trans h_abs_hyp_126

theorem schemes_curves_eq_lem_3514 {z : 𝒩.left} (h : schemesCurvesDef_404 𝒩 ⤳ z) :
    𝒩.localRing z = Set.range (schemesCurvesDef_208 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, coeff_ne_zero_of_val_lem, s, rfl⟩
    exact ⟨_, schemes_curves_eq_lem_2128 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, schemes_curves_eq_lem_2128 𝒩 h U hz s⟩

theorem schemes_curves_mem_lem_314 (hI : InjStruct14) (hF : SchemesCurvesNs190) (hS : SchemesCurvesStruct146) (hC : SchemesCurvesStruct24) :
    SchemesCurvesNs94 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := schemes_curves_prop_of_inj_lem_6 𝒩 (IsFractionRing.injective R L) z
  let φ := (schemesCurvesDef_208 𝒩 h).hom
  have hc (r : R) : φ ((schemeDef_226 𝒩 z).hom r) = algebraMap L A.SchemesCurvesStruct8 (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have h_mem_hyp_2236 (c : 𝓞 L) :
      φ ((schemeDef_226 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.SchemesCurvesStruct8 c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.SchemesCurvesStruct8 :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, h_mem_hyp_2236 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := schemesCurvesDef_2 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, h_mem_hyp_3848⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (h_mem_hyp_2236 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [schemes_curves_eq_lem_3514 𝒩 h]
    rfl

end SchemesCurvesNs94

public theorem schemes_curves_eq_lem_3956 : SchemesCurvesNs94 :=
  SchemesCurvesNs94.schemes_curves_mem_lem_314 SchemesCurvesNs94.schemes_curves_eq_lem_1020 SchemesCurvesNs94.schemes_curves_eq_lem_3214
    SchemesCurvesNs94.schemes_curves_eq_lem_422 SchemesCurvesNs94.schemes_curves_eq_lem_146

end Arithmetic2.AbelianHeights.Neron
