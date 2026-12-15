import Mathlib
import Proofs.PolynomialRings.ArtinGaloisNs3042PolynomialRingsDvd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial PolynomialRingsNs
noncomputable section

open Classical in
def polynomialRingsDef_424 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def IsPolynomialRingsPropPred34 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (V : ValuationSubring ArtinGaloisStruct462) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (IsFinrankSubmoduleAbsLePred V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : ArtinGaloisStruct462, a ∈ V → algebraMap ArtinGaloisStruct462 Ω a ∈ W ∧ φ (polynomialRingsDef_424 W (algebraMap ArtinGaloisStruct462 Ω a)) = algebraMap (IsFinrankSubmoduleAbsLePred V) Ω' (mvpolyPolyDef_982 V a)

def PolynomialRingsNs1756 (S : WittSubspaceNs1120 ArtinGaloisStruct462) {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (V : ValuationSubring ArtinGaloisStruct462) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι ArtinGaloisStruct462, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ mvpolyPolyIdealDef_78 V P ∈ IsMvpolyPolyIdealMemPred8 S V)

theorem polynomial_rings_eq_lem_3936 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    polynomialRingsDef_424 W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [polynomialRingsDef_424, h]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_28 {σ Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (V : ValuationSubring ArtinGaloisStruct462) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (IsFinrankSubmoduleAbsLePred V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : IsPolynomialRingsPropPred34 V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ ArtinGaloisStruct462) (hP : ∀ m, P.coeff m ∈ V) :
    φ (polynomialRingsDef_424 W (aeval u P)) = aeval (fun i => φ (polynomialRingsDef_424 W (u i))) (mvpolyPolyIdealDef_78 V P) := by
  classical
  have hc : ∀ m, algebraMap ArtinGaloisStruct462 Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap ArtinGaloisStruct462 Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : polynomialRingsDef_424 W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact polynomial_rings_eq_lem_3936 W x.2
  rw [hres, mvpolyPolyIdealDef_78, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← polynomial_rings_eq_lem_3936 W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [polynomial_rings_eq_lem_3936 W (hu i)]

theorem coeff_eq_of_mvpoly_poly_lem_358 {σ : Type} (V : ValuationSubring ArtinGaloisStruct462) (P : MvPolynomial σ ArtinGaloisStruct462)
    (m : σ →₀ ℕ) : (mvpolyPolyIdealDef_78 V P).coeff m = mvpolyPolyDef_982 V (P.coeff m) := by
  classical
  simp only [mvpolyPolyIdealDef_78, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [mvpolyPolyDef_982, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem mvpoly_poly_coeff_mem_lem_74 {σ : Type} (V : ValuationSubring ArtinGaloisStruct462) (Q : MvPolynomial σ (IsFinrankSubmoduleAbsLePred V)) :
    ∃ P : MvPolynomial σ ArtinGaloisStruct462, (∀ m, P.coeff m ∈ V) ∧ mvpolyPolyIdealDef_78 V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [coeff_eq_of_mvpoly_poly_lem_358, coeff_map, ← hP₀, coeff_map]
    simp only [mvpolyPolyDef_982, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem polynomial_rings_eq_lem_3030 (S : WittSubspaceNs1120 ArtinGaloisStruct462) {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (V : ValuationSubring ArtinGaloisStruct462) (h : MvpolyPolyMvpolyStruct8 S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (IsFinrankSubmoduleAbsLePred V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : IsPolynomialRingsPropPred34 V W φ) (u : S.ι → Ω) (hu : PolynomialRingsNs1756 S V W u) : (matrixLinearDef_1630 S V h).GeneralPosition (fun i => φ (polynomialRingsDef_424 W (u i))) := by
  obtain ⟨h_mem_hyp_3224, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (polynomialRingsDef_424 W (u i))) Q = 0 ↔ Q ∈ IsMvpolyPolyIdealMemPred8 S V := by
    intro Q
    obtain ⟨P, h_step_hyp_10226, rfl⟩ := mvpoly_poly_coeff_mem_lem_74 V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (h_step_hyp_10226 m)).1) h_mem_hyp_3224
    rw [← hiff P h_step_hyp_10226, ← polynomial_rings_eq_of_mvpoly_poly_lem_28 V W φ hφ u h_mem_hyp_3224 P h_step_hyp_10226, map_eq_zero_iff φ φ.injective]
    simp only [polynomialRingsDef_424, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q

