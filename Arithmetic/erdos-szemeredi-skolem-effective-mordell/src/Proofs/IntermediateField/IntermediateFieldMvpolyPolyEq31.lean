module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section aux_sym_956
variable (E : AuxNs1828)

def toAuxStruct27 : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem aeval_eq_of_mvpoly_lem_223 (a : (MvPolynomial E.τ ℚ)) : (toAuxStruct27 E a : E.K) = aeval E.y a := by
  change (gen E.y).val (toAuxStruct27 E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [toAuxStruct27]

theorem aux_injective_lem_228 : Function.Injective (toAuxStruct27 E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← aeval_eq_of_mvpoly_lem_223, ← aeval_eq_of_mvpoly_lem_223, h])

def mvpolyLocalizationRingHomDef_9 : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (toAuxStruct27 E).toRingHom) (aux_injective_lem_228 E)

theorem mvpoly_localization_eq_lem_8 (a : (MvPolynomial E.τ ℚ)) :
    mvpolyLocalizationRingHomDef_9 E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = toAuxStruct27 E a :=
  IsFractionRing.lift_algebraMap _ _

theorem aux_surjective_lem_16 : Function.Surjective (mvpolyLocalizationRingHomDef_9 E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (mvpolyLocalizationRingHomDef_9 E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [mvpoly_localization_eq_lem_8, aeval_eq_of_mvpoly_lem_223])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def mvpolyLocalizationRingHomDef_2 : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (mvpolyLocalizationRingHomDef_9 E) ⟨(mvpolyLocalizationRingHomDef_9 E).injective, aux_surjective_lem_16 E⟩

theorem eq_of_mvpoly_localization_lem_2 (q : FractionRing (MvPolynomial E.τ ℚ)) : mvpolyLocalizationRingHomDef_2 E q = mvpolyLocalizationRingHomDef_9 E q := rfl

theorem mvpoly_aeval_iff_of_intermediate_field_lem (hTR : mvpolyTraceLocalizationDef) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (subalgebraDef_35 E.y) (Set.range z))
    (h_step_45742 : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (subalgebraDef_35 E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ subalgebraDef_35 E.y, intermediateFieldTraceDef E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have h_step_43160 : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v aux_sym_6589 => by
    obtain ⟨a, ha, rfl⟩ := (sum_iff_of_submodule_lem hO).mp aux_sym_6589
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, aux_mem_lem_795 (ha k)⟩ : gen E.y)) (h_step_45742 k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (toAuxStruct27 E).toRingHom).toAlgebra
  let h_step_43354 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (mvpolyLocalizationRingHomDef_2 E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (toAuxStruct27 E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (mvpolyLocalizationRingHomDef_9 E (algebraMap _ _ a))
    rw [mvpoly_localization_eq_lem_8]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (mvpolyLocalizationRingHomDef_2 E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (mvpolyLocalizationRingHomDef_2 E ((mvpolyLocalizationRingHomDef_2 E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have h_step_41106 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have h_step_485 : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have aux_sym_2955 : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((toAuxStruct27 E a : gen E.y) : E.K) * v = _
    rw [aeval_eq_of_mvpoly_lem_223]
  let h_step_40655 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((toAuxStruct27 E a : gen E.y) : E.K) ∈ O
        rw [aeval_eq_of_mvpoly_lem_223]
        exact mem_of_submodule_lem_18 hO (aeval_mem_of_mvpoly_lem_33 a) }
  have hFG : h_step_40655.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, h_step_45742 l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v aux_sym_6589
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at aux_sym_6589
      obtain ⟨l, rfl⟩ := aux_sym_6589
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v aux_sym_6589
      change (v : E.K) ∈ O at aux_sym_6589
      obtain ⟨a, ha, hva⟩ := (sum_iff_of_submodule_lem hO).mp aux_sym_6589
      choose c hc using fun k => aeval_lem_21 (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, h_step_45742 k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [aux_sym_2955, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h_step_36190 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ h_step_40655 := fun v aux_sym_6589 => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [aux_sym_2955, h_step_41106]
    refine hint v v.2 ?_
    obtain ⟨p, aux_sym_6094, hpe⟩ := aux_sym_6589
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] subalgebraDef_35 E.y := (aeval E.y).codRestrict (subalgebraDef_35 E.y) aeval_mem_of_mvpoly_lem_33
    refine ⟨p.map φ.toRingHom, aux_sym_6094.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (subalgebraDef_35 E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((toAuxStruct27 E a : gen E.y) : E.K)
        rw [aeval_eq_of_mvpoly_lem_223]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) h_step_40655 (map (algebraMap ℤ ℚ) D) hFG h_step_485 h_step_36190 ⟨x, h_step_43160 x hx⟩ (show _ ∈ h_step_40655 from hx)
  have hL : (⟨x, h_step_43160 x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ mvpolySubalgebraDef h_step_40655 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, aux_sym_2955, h_step_41106]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, h_step_43160 u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, aux_sym_2955, h_step_41106]
      exact hxu
  have aux_sym_5060 : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((mvpolyLocalizationRingHomDef_2 E q : gen E.y) : E.K) = ((mvpolyLocalizationRingHomDef_2 E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (mvpolyLocalizationRingHomDef_2 E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((mvpolyLocalizationRingHomDef_2 E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [eq_of_mvpoly_localization_lem_2, mvpoly_localization_eq_lem_8, aeval_eq_of_mvpoly_lem_223]
  have h_step_28198 : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ subalgebraDef_35 E.y, intermediateFieldTraceDef E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have aux_sym_6778 : ((mvpolyLocalizationRingHomDef_2 E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = intermediateFieldTraceDef E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (mvpolyLocalizationRingHomDef_2 E) rfl, intermediate_field_trace_eq_lem]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, aeval_mem_of_mvpoly_lem_33 c, ?_⟩
      have h := (aux_sym_5060 _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, aux_sym_6778, halg] at h
      rw [hpd, h_step_41106] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := aeval_lem_21 hc
      refine ⟨c', (aux_sym_5060 _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, aux_sym_6778, halg]
      rw [hpd, h_step_41106]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (h_step_28198 _ i).mp (h ⟨w, h_step_43160 w hw⟩ hw i)
  · intro h v aux_sym_6589 i
    exact (h_step_28198 _ i).mpr (h v aux_sym_6589 i)

end aux_sym_956

end aux_sym_5167.AuxNs2876.Order
