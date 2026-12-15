module
public import Proofs.ArtinGalois.OrderRingPolynomialRingsMem

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm

section SchemeSetting
variable (E : ArtinGaloisNs758)

def toGeneralPosition : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem inj_eq_of_mvpoly_poly_lem_2 (a : (MvPolynomial E.τ ℚ)) : (toGeneralPosition E a : E.K) = aeval E.y a := by
  change (gen E.y).val (toGeneralPosition E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [toGeneralPosition]

theorem mvpoly_poly_inj_eq_lem_16 : Function.Injective (toGeneralPosition E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← inj_eq_of_mvpoly_poly_lem_2, ← inj_eq_of_mvpoly_poly_lem_2, h])

def mvpolyPolyDef_1208 : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (toGeneralPosition E).toRingHom) (mvpoly_poly_inj_eq_lem_16 E)

theorem mvpoly_poly_eq_lem_2426 (a : (MvPolynomial E.τ ℚ)) :
    mvpolyPolyDef_1208 E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = toGeneralPosition E a :=
  IsFractionRing.lift_algebraMap _ _

theorem surj_eq_lem_16 : Function.Surjective (mvpolyPolyDef_1208 E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (mvpolyPolyDef_1208 E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [mvpoly_poly_eq_lem_2426, inj_eq_of_mvpoly_poly_lem_2])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def mvpolyPolyBijDef : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (mvpolyPolyDef_1208 E) ⟨(mvpolyPolyDef_1208 E).injective, surj_eq_lem_16 E⟩

theorem mvpoly_poly_submodule_ne_zero_lem_8 (q : FractionRing (MvPolynomial E.τ ℚ)) : mvpolyPolyBijDef E q = mvpolyPolyDef_1208 E q := rfl

theorem artin_galois_exists_of_mvpoly_poly_lem (hTR : IsMvpolyPolyDerivIffPred6) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (matrixLinearDef_1596 E.y) (Set.range z))
    (h_mem_hyp_3538 : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (matrixLinearDef_1596 E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ matrixLinearDef_1596 E.y, artinGaloisDef_1578 E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have h_step_hyp_48764 : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨a, ha, rfl⟩ := (sum_mem_of_submodule_lem_12 hO).mp core_arithmetic_eq_lem_15176
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, submodule_mem_lem_128 (ha k)⟩ : gen E.y)) (h_mem_hyp_3538 k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (toGeneralPosition E).toRingHom).toAlgebra
  let h_step_hyp_48996 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (mvpolyPolyBijDef E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (toGeneralPosition E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (mvpolyPolyDef_1208 E (algebraMap _ _ a))
    rw [mvpoly_poly_eq_lem_2426]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (mvpolyPolyBijDef E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (mvpolyPolyBijDef E ((mvpolyPolyBijDef E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have h_step_hyp_46538 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have h_step_hyp_608 : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have supp_deg_mem_lem : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((toGeneralPosition E a : gen E.y) : E.K) * v = _
    rw [inj_eq_of_mvpoly_poly_lem_2]
  let h_step_hyp_46056 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((toGeneralPosition E a : gen E.y) : E.K) ∈ O
        rw [inj_eq_of_mvpoly_poly_lem_2]
        exact artin_galois_mem_of_submodule_lem hO (polynomial_rings_mem_of_mvpoly_poly_lem_128 a) }
  have hFG : h_step_hyp_46056.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, h_mem_hyp_3538 l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v core_arithmetic_eq_lem_15176
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at core_arithmetic_eq_lem_15176
      obtain ⟨l, rfl⟩ := core_arithmetic_eq_lem_15176
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v core_arithmetic_eq_lem_15176
      change (v : E.K) ∈ O at core_arithmetic_eq_lem_15176
      obtain ⟨a, ha, hva⟩ := (sum_mem_of_submodule_lem_12 hO).mp core_arithmetic_eq_lem_15176
      choose c hc using fun k => mvpoly_poly_eq_of_matrix_lem_10 (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, h_mem_hyp_3538 k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [supp_deg_mem_lem, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h_mem_hyp_2788 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ h_step_hyp_46056 := fun v core_arithmetic_eq_lem_15176 => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [supp_deg_mem_lem, h_step_hyp_46538]
    refine hint v v.2 ?_
    obtain ⟨p, matrix_linear_eq_lem_7668, hpe⟩ := core_arithmetic_eq_lem_15176
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] matrixLinearDef_1596 E.y := (aeval E.y).codRestrict (matrixLinearDef_1596 E.y) polynomial_rings_mem_of_mvpoly_poly_lem_128
    refine ⟨p.map φ.toRingHom, matrix_linear_eq_lem_7668.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (matrixLinearDef_1596 E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((toGeneralPosition E a : gen E.y) : E.K)
        rw [inj_eq_of_mvpoly_poly_lem_2]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) h_step_hyp_46056 (map (algebraMap ℤ ℚ) D) hFG h_step_hyp_608 h_mem_hyp_2788 ⟨x, h_step_hyp_48764 x hx⟩ (show _ ∈ h_step_hyp_46056 from hx)
  have hL : (⟨x, h_step_hyp_48764 x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ IsAbsMvpolyPolyExistsPred h_step_hyp_46056 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, supp_deg_mem_lem, h_step_hyp_46538]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, h_step_hyp_48764 u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, supp_deg_mem_lem, h_step_hyp_46538]
      exact hxu
  have mvpoly_poly_coeff_eq_lem_106 : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((mvpolyPolyBijDef E q : gen E.y) : E.K) = ((mvpolyPolyBijDef E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (mvpolyPolyBijDef E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((mvpolyPolyBijDef E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [mvpoly_poly_submodule_ne_zero_lem_8, mvpoly_poly_eq_lem_2426, inj_eq_of_mvpoly_poly_lem_2]
  have h_diff_on_diff_eventually_hyp : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ matrixLinearDef_1596 E.y, artinGaloisDef_1578 E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have matrix_linear_mem_lem_1702 : ((mvpolyPolyBijDef E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = artinGaloisDef_1578 E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (mvpolyPolyBijDef E) rfl, artin_galois_eq_lem_4898]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, polynomial_rings_mem_of_mvpoly_poly_lem_128 c, ?_⟩
      have h := (mvpoly_poly_coeff_eq_lem_106 _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, matrix_linear_mem_lem_1702, halg] at h
      rw [hpd, h_step_hyp_46538] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := mvpoly_poly_eq_of_matrix_lem_10 hc
      refine ⟨c', (mvpoly_poly_coeff_eq_lem_106 _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, matrix_linear_mem_lem_1702, halg]
      rw [hpd, h_step_hyp_46538]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (h_diff_on_diff_eventually_hyp _ i).mp (h ⟨w, h_step_hyp_48764 w hw⟩ hw i)
  · intro h v core_arithmetic_eq_lem_15176 i
    exact (h_diff_on_diff_eventually_hyp _ i).mpr (h v core_arithmetic_eq_lem_15176 i)

end SchemeSetting

end Arithmetic2.ArtinGaloisNs1256.Order
