module
public import Proofs.General.AuxDefs20
public import Proofs.Scheme.SchemeSheafNumberField4
public import Proofs.Submodule.SubmoduleIdealLocalRing4
public import Proofs.NumberField.NumberFieldValuationIdeal2
public import Proofs.Polynomial.PolySubmoduleLinearMap

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4104

namespace AuxNs1019

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing AuxNs4886 AuxNs4886.AuxNs778

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L} (𝒩 : AuxNs4412 A R)

theorem scheme_lem_65 (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (schemeDef_225 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [schemeDef_225]

theorem comap_eq_lem_16 (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (schemeDef_225 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [scheme_lem_65]
  rfl

end AuxNs1019

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing AuxNs4886 AuxNs4886.AuxNs778
  AuxNs1019

public theorem aux_lem_15539 : auxDef_1185 := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := of_alg_hom_lem_45 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (auxDef_3155 𝒩 h).hom
  have hinj : Function.Injective φ := aux_lem_8428 K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((schemeDef_225 𝒩 z).hom r) = algebraMap (𝓞 K) A.auxDef_212 r := by
    rw [aux_lem_1443 K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.auxDef_212 := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have aux_sym_8786 (r : 𝓞 K) : e ((schemeDef_225 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := auxDef_16 𝒩 z
  obtain ⟨hE, h_step_49295⟩ := aux_lem_3641 K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) aux_sym_8786
  haveI h_step_24352 : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI h_step_30401 : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (schemeDef_225 𝒩 z).hom = w.asIdeal := by
    have := comap_eq_lem_16 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have h_step_18087 (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← aux_sym_8786, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have aux_sym_8036 : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr h_step_18087)
  have h_step_53468 : Function.Injective (algebraMap (𝓞 K) A.auxDef_212) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.auxDef_212]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, h_step_5868, h_step_9001⟩ := AuxNs3081.aux_lem_1930 AuxNs3081.aux_lem_14993 (𝓞 K) A.auxDef_212 O
    w.asIdeal h_step_53468 w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) h_step_30401 h_step_24352 aux_sym_8036
  have h_step_1237 : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have h_step_38512 : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [comap_eq_lem_16, hz, ← h_step_5868, Ideal.comap_comap]
      congr 1
      exact RingHom.ext aux_sym_8786
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz h_step_38512).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst h_step_1237
  have h_step_25878 : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ h_step_25878
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.auxDef_212 := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := aux_lem_26258 K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have aux_sym_1515 (x : A.auxDef_212) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.auxDef_212) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.auxDef_212 c ∈ O ∨ algebraMap K A.auxDef_212 c⁻¹ ∈ O
        rw [map_inv₀]
        exact aux_sym_1515 _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine AuxNs3081.aux_lem_32455 K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.auxDef_212 (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.auxDef_212 x ∈ O := hx
      refine h_step_18087 r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.auxDef_212 r * algebraMap K A.auxDef_212 x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨aux_sym_1515, h_step_24352, h_step_30401⟩, hV⟩
  rw [aux_eq_lem_14378 𝒩 h]
  rfl

end aux_sym_5167.aux_sym_6953.AuxNs4104
