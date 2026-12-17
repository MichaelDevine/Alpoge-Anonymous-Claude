import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix53

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs1934

namespace AuxNs2359

theorem localization_eq_of_ring_hom_submonoid_lem {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : AuxStruct13 K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def auxDef_9137 : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem iff_of_mvpoly_lem_21 (r : MvPolynomial ι z.A) : auxDef_9137 z q r = 0 ↔ r ∈ q := by
  simp [auxDef_9137, Ideal.Quotient.eq_zero_iff_mem]

theorem aux_lem_125 (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injective_of_mvpoly_finset_lem {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((auxDef_9137 z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (iff_of_mvpoly_lem_21 z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((auxDef_9137 z q).comp C))

def auxDef_548 : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem aux_eq_lem_6489 (a : z.A) : auxDef_548 z q hC a = auxDef_9137 z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval_eq_of_mvpoly_lem_9 (r : MvPolynomial ι z.A) :
    eval₂ ((auxDef_548 z q hC).comp z.A.subtype) (fun i => auxDef_9137 z q (X i)) r = auxDef_9137 z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [aux_eq_lem_6489]) fun i => by simp) r

end Field

abbrev mvpolyIdealRingHomDef_19 : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (mvpolyIdealRingHomDef_19 z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem aux_lem_23846 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) (s : (mvpolyIdealRingHomDef_19 z x).primeCompl) :
    IsUnit (auxDef_9137 z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((iff_of_mvpoly_lem_21 z q _).mp h))

variable (x) in
theorem eval_lem_19 (s : (mvpolyIdealRingHomDef_19 z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def mvpolyLocalizationRingHomDef_11 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) : Localization.AtPrime (mvpolyIdealRingHomDef_19 z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (aux_lem_23846 z hq)

variable (x) in
def localizationRingHomDef_2 : Localization.AtPrime (mvpolyIdealRingHomDef_19 z x) →+* F :=
  IsLocalization.lift (eval_lem_19 z x)

theorem ring_hom_le_lem_4 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) : RingHom.ker (mvpolyLocalizationRingHomDef_11 z hq) ≤
    RingHom.ker (localizationRingHomDef_2 z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mvpolyIdealRingHomDef_19 z x).primeCompl l
  rw [RingHom.mem_ker, mvpolyLocalizationRingHomDef_11, localization_eq_of_ring_hom_submonoid_lem, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((iff_of_mvpoly_lem_21 z q a).mp h))
    · exact absurd h (aux_lem_23846 z hq s).ne_zero
  rw [RingHom.mem_ker, localizationRingHomDef_2, localization_eq_of_ring_hom_submonoid_lem, ha, zero_div]

def aux_sym_8918 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) : AuxStruct13 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (mvpolyLocalizationRingHomDef_11 z hq).range
  φ := (Ideal.Quotient.lift _ (localizationRingHomDef_2 z x) fun _ h =>
      RingHom.mem_ker.mp (ring_hom_le_lem_4 z hq h)).comp
    (RingHom.quotientKerEquivRange (mvpolyLocalizationRingHomDef_11 z hq)).symm.toRingHom

theorem mem_of_localization_lem (hq : q ≤ mvpolyIdealRingHomDef_19 z x) (l : Localization.AtPrime (mvpolyIdealRingHomDef_19 z x)) :
    mvpolyLocalizationRingHomDef_11 z hq l ∈ (aux_sym_8918 z hq).A :=
  ⟨l, rfl⟩

theorem eq_of_localization_lem_2 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) (l : Localization.AtPrime (mvpolyIdealRingHomDef_19 z x)) :
    (aux_sym_8918 z hq).val (mvpolyLocalizationRingHomDef_11 z hq l) = localizationRingHomDef_2 z x l := by
  simp only [AuxStruct13.val, mem_of_localization_lem z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (mvpolyLocalizationRingHomDef_11 z hq)).symm
      ⟨mvpolyLocalizationRingHomDef_11 z hq l, mem_of_localization_lem z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localizationRingHomDef_2 z x)
      (fun _ h => RingHom.mem_ker.mp (ring_hom_le_lem_4 z hq h))
    ((RingHom.quotientKerEquivRange (mvpolyLocalizationRingHomDef_11 z hq)).symm ⟨mvpolyLocalizationRingHomDef_11 z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem aux_lem_15718 (hq : q ≤ mvpolyIdealRingHomDef_19 z x) : AuxNs245 (aux_sym_8918 z hq) := by
  rintro _ ⟨l, rfl⟩ aux_sym_6589
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (mvpolyIdealRingHomDef_19 z x).primeCompl l
  rw [eq_of_localization_lem_2, localizationRingHomDef_2, localization_eq_of_ring_hom_submonoid_lem, div_ne_zero_iff] at aux_sym_6589
  have ha : a ∈ (mvpolyIdealRingHomDef_19 z x).primeCompl := fun h => aux_sym_6589.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [mvpolyLocalizationRingHomDef_11, localization_eq_of_ring_hom_submonoid_lem, inv_div]

end AuxNs2359

open AuxNs2359 in
theorem aux_lem_25291 : AuxNs2359 := by
  intro K F ι _ _ _ _ _ z T x q hq hK h_step_38416 hT
  have := hq
  have := aux_lem_125 z hK
  have hC := injective_of_mvpoly_finset_lem hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (auxDef_548 z q hC).toAlgebra
  have aux_sym_398 : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => auxDef_9137 z q (X i)) r = auxDef_9137 z q r := eval_eq_of_mvpoly_lem_9 z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (auxDef_548 z q hC).toAlgebra,
    fun i => auxDef_9137 z q (X i), aux_sym_8918 z h_step_38416, aux_lem_15718 z h_step_38416, fun f hf => ?_,
        fun i => ?_,
    fun r hr => by rw [aux_sym_398, iff_of_mvpoly_lem_21]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = mvpolyLocalizationRingHomDef_11 z h_step_38416
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (mvpolyIdealRingHomDef_19 z x)) (C ⟨f, hf⟩)) := by
      rw [mvpolyLocalizationRingHomDef_11, IsLocalization.lift_eq]
      exact aux_eq_lem_6489 z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨mem_of_localization_lem z h_step_38416 _, ?_⟩
    rw [eq_of_localization_lem_2, localizationRingHomDef_2, IsLocalization.lift_eq]
    simp [AuxStruct13.val, hf]
  · have e : auxDef_9137 z q (X i) = mvpolyLocalizationRingHomDef_11 z h_step_38416
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (mvpolyIdealRingHomDef_19 z x)) (X i)) := by
      rw [mvpolyLocalizationRingHomDef_11, IsLocalization.lift_eq]
    change auxDef_9137 z q (X i) ∈ (aux_sym_8918 z h_step_38416).A ∧ (aux_sym_8918 z h_step_38416).val (auxDef_9137 z q (X i)) = x i
    rw [e]
    refine ⟨mem_of_localization_lem z h_step_38416 _, ?_⟩
    rw [eq_of_localization_lem_2, localizationRingHomDef_2, IsLocalization.lift_eq]
    simp
  · have aux_sym_8097 : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, aux_eq_lem_6489,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((iff_of_mvpoly_lem_21 z q _).mp ?_)
    rw [← hp, ← aux_sym_398, show (fun t : T => auxDef_9137 z q (X (t : ι))) =
        (fun i => auxDef_9137 z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, auxDef_9137 z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => auxDef_9137 z q (X i)) := by
      intro r
      rw [← aux_sym_398]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
