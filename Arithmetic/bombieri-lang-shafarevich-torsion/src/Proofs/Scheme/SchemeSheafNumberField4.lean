module
public import Proofs.Scheme.SchemeSheafAlgHom
public import Proofs.Scheme.SchemeLocalizationRingHom
public import Proofs.Scheme.SchemeSheaf
public import Proofs.Scheme.SchemeLocalization

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886

namespace AuxNs778

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L} (𝒩 : AuxNs4412 A R)

theorem of_alg_hom_lem_45 [IsDomain R] (h_step_18731 : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    auxDef_6253 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', h_step_41215, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ h_step_18731
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.aux_sym_7162 (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at h_step_41215
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.aux_sym_7162.continuous).trans h_step_41215

theorem aux_eq_lem_14378 {z : 𝒩.left} (h : auxDef_6253 𝒩 ⤳ z) :
    𝒩.aux_sym_5398 z = Set.range (auxDef_3155 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, aux_sym_8036, s, rfl⟩
    exact ⟨_, aux_lem_17270 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, aux_lem_17270 𝒩 h U hz s⟩

theorem aux_lem_24034 (hI : auxDef_2436) (hF : AuxNs1423) (hS : auxDef_7366) (hC : algHomDef_24) :
    AuxNs778 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := of_alg_hom_lem_45 𝒩 (IsFractionRing.injective R L) z
  let φ := (auxDef_3155 𝒩 h).hom
  have hc (r : R) : φ ((schemeDef_225 𝒩 z).hom r) = algebraMap L A.auxDef_212 (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have h_step_29086 (c : 𝓞 L) :
      φ ((schemeDef_225 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.auxDef_212 c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.auxDef_212 :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, h_step_29086 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := auxDef_16 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, h_step_49295⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (h_step_29086 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [aux_eq_lem_14378 𝒩 h]
    rfl

end AuxNs778

public theorem aux_lem_32367 : AuxNs778 :=
  AuxNs778.aux_lem_24034 AuxNs778.aux_lem_8428 AuxNs778.aux_lem_26258
    AuxNs778.aux_lem_3641 AuxNs778.aux_lem_1443

end aux_sym_5167.aux_sym_6953.AuxNs4886
