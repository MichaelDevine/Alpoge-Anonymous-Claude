module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.SchemesCurves.NeronSchemesCurvesInjPart2
public import Proofs.MatrixLinear.MatrixLinearNs1212PolynomialRingsIdeal
public import Proofs.AbelianHeights.MatrixLinearNs1212IdealMem256
public import Proofs.MatrixLinear.MatrixLinearNs1212MatrixLinearEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408

namespace SchemesCurvesNs126

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron Neron.SchemesCurvesNs94

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SchemesCurvesNs618 A R)

theorem schemes_curves_eq_lem_2372 (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (schemeDef_226 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [schemeDef_226]

theorem ideal_eq_of_prime_lem_18 (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (schemeDef_226 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [schemes_curves_eq_lem_2372]
  rfl

end SchemesCurvesNs126

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Neron Neron.SchemesCurvesNs94
  SchemesCurvesNs126

public theorem schemes_curves_eq_lem_1928 : IsCoreArithmeticEqPred224 := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := schemes_curves_prop_of_inj_lem_6 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (schemesCurvesDef_208 𝒩 h).hom
  have hinj : Function.Injective φ := schemes_curves_eq_lem_1020 K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((schemeDef_226 𝒩 z).hom r) = algebraMap (𝓞 K) A.SchemesCurvesStruct8 r := by
    rw [schemes_curves_eq_lem_146 K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.SchemesCurvesStruct8 := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have matrix_linear_mem_lem_2216 (r : 𝓞 K) : e ((schemeDef_226 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := schemesCurvesDef_2 𝒩 z
  obtain ⟨hE, h_mem_hyp_3848⟩ := schemes_curves_eq_lem_422 K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) matrix_linear_mem_lem_2216
  haveI h_finite_hyp_90 : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI h_step_hyp_34482 : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (schemeDef_226 𝒩 z).hom = w.asIdeal := by
    have := ideal_eq_of_prime_lem_18 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have h_ideal_mem_hyp_32 (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← matrix_linear_mem_lem_2216, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have coeff_ne_zero_of_val_lem : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr h_ideal_mem_hyp_32)
  have h_inj_hyp_332 : Function.Injective (algebraMap (𝓞 K) A.SchemesCurvesStruct8) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.SchemesCurvesStruct8]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, h_eq_hyp_998, h_step_hyp_10226⟩ := MatrixLinearNs1212.matrix_linear_eq_lem_770 MatrixLinearNs1212.matrix_linear_eq_lem_6344 (𝓞 K) A.SchemesCurvesStruct8 O
    w.asIdeal h_inj_hyp_332 w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) h_step_hyp_34482 h_finite_hyp_90 coeff_ne_zero_of_val_lem
  have h_step_hyp_1450 : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have h_eq_hyp_6708 : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [ideal_eq_of_prime_lem_18, hz, ← h_eq_hyp_998, Ideal.comap_comap]
      congr 1
      exact RingHom.ext matrix_linear_mem_lem_2216
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz h_eq_hyp_6708).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst h_step_hyp_1450
  have h_ideal_le_hyp_8 : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ h_ideal_le_hyp_8
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.SchemesCurvesStruct8 := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := schemes_curves_eq_lem_3214 K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have zmodDef_48 (x : A.SchemesCurvesStruct8) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.SchemesCurvesStruct8) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.SchemesCurvesStruct8 c ∈ O ∨ algebraMap K A.SchemesCurvesStruct8 c⁻¹ ∈ O
        rw [map_inv₀]
        exact zmodDef_48 _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine MatrixLinearNs1212.ideal_mem_lem_256 K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.SchemesCurvesStruct8 (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.SchemesCurvesStruct8 x ∈ O := hx
      refine h_ideal_mem_hyp_32 r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.SchemesCurvesStruct8 r * algebraMap K A.SchemesCurvesStruct8 x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨zmodDef_48, h_finite_hyp_90, h_step_hyp_34482⟩, hV⟩
  rw [schemes_curves_eq_lem_3514 𝒩 h]
  rfl

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
