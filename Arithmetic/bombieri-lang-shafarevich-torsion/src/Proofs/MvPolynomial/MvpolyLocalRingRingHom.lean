import Mathlib
import Proofs.MvPolynomial.Mvpoly22

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs
noncomputable section

open Classical in
def localRingDef_4 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def localRingRingHomAlgHomDef_2 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (aux_sym_8642 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : aux_sym_7787, a ∈ V → algebraMap aux_sym_7787 Ω a ∈ W ∧ φ (localRingDef_4 W (algebraMap aux_sym_7787 Ω a)) = algebraMap (aux_sym_8642 V) Ω' (localRingDef_8 V a)

def AuxNs5237 (S : aux_sym_10109 aux_sym_7787) {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι aux_sym_7787, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ mvpolyCoeffSumDef_10 V P ∈ aux_sym_10481 S V)

theorem local_ring_eq_lem_11 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    localRingDef_4 W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [localRingDef_4, h]

theorem aeval_eq_of_mvpoly_local_ring_lem {σ Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (aux_sym_8642 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : localRingRingHomAlgHomDef_2 V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ aux_sym_7787) (hP : ∀ m, P.coeff m ∈ V) :
    φ (localRingDef_4 W (aeval u P)) = aeval (fun i => φ (localRingDef_4 W (u i))) (mvpolyCoeffSumDef_10 V P) := by
  classical
  have hc : ∀ m, algebraMap aux_sym_7787 Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap aux_sym_7787 Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : localRingDef_4 W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact local_ring_eq_lem_11 W x.2
  rw [hres, mvpolyCoeffSumDef_10, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← local_ring_eq_lem_11 W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [local_ring_eq_lem_11 W (hu i)]

theorem coeff_eq_of_mvpoly_lem_72 {σ : Type} (V : ValuationSubring aux_sym_7787) (P : MvPolynomial σ aux_sym_7787)
    (m : σ →₀ ℕ) : (mvpolyCoeffSumDef_10 V P).coeff m = localRingDef_8 V (P.coeff m) := by
  classical
  simp only [mvpolyCoeffSumDef_10, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [localRingDef_8, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem mvpoly_coeff_eq_lem_60 {σ : Type} (V : ValuationSubring aux_sym_7787) (Q : MvPolynomial σ (aux_sym_8642 V)) :
    ∃ P : MvPolynomial σ aux_sym_7787, (∀ m, P.coeff m ∈ V) ∧ mvpolyCoeffSumDef_10 V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [coeff_eq_of_mvpoly_lem_72, coeff_map, ← hP₀, coeff_map]
    simp only [localRingDef_8, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem of_local_ring_ring_hom_lem_5 (S : aux_sym_10109 aux_sym_7787) {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (V : ValuationSubring aux_sym_7787) (h : MvpolyPolyAlgHomStruct S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (aux_sym_8642 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : localRingRingHomAlgHomDef_2 V W φ) (u : S.ι → Ω) (hu : AuxNs5237 S V W u) : (auxDef_14261 S V h).AuxStruct27 (fun i => φ (localRingDef_4 W (u i))) := by
  obtain ⟨h_step_41661, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (localRingDef_4 W (u i))) Q = 0 ↔ Q ∈ aux_sym_10481 S V := by
    intro Q
    obtain ⟨P, h_step_9001, rfl⟩ := mvpoly_coeff_eq_lem_60 V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (h_step_9001 m)).1) h_step_41661
    rw [← hiff P h_step_9001, ← aeval_eq_of_mvpoly_local_ring_lem V W φ hφ u h_step_41661 P h_step_9001, map_eq_zero_iff φ φ.injective]
    simp only [localRingDef_4, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q

