import Proofs.General.AuxModule69
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Valuation.ExtendToLocalization

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291 IntermediateField Polynomial
open scoped NNReal

namespace IntermediateFieldValuationNs9

variable {k : Type} [Field k]

theorem le_of_poly_lem_106 (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (c : k) {ρ : ℝ} (hρ : 0 < ρ)
    (p : k[X]) : 0 ≤ aux_sym_3533 (aux_decl_53 β) p c ρ := by
  obtain ⟨j, hj⟩ := (hP k β c ρ hρ).aux_sym_6565 p
  rw [hj]
  exact mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hρ.le _)

def valuationPolyNnrealDef_5 (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation k[X] ℝ≥0 where
  toFun p := (aux_sym_3533 (aux_decl_53 β) p c ρ).toNNReal
  map_zero' := by
    show (aux_sym_3533 (aux_decl_53 β) 0 c ρ).toNNReal = 0
    rw [((hP k β c ρ hρ).zero 0).2 rfl, Real.toNNReal_zero]
  map_one' := by
    show (aux_sym_3533 (aux_decl_53 β) 1 c ρ).toNNReal = 1
    have h := (hP k β c ρ hρ).const 1
    rw [map_one, map_one, NNReal.coe_one] at h
    rw [h, Real.toNNReal_one]
  map_mul' p q := by
    show (aux_sym_3533 (aux_decl_53 β) (p * q) c ρ).toNNReal =
      (aux_sym_3533 (aux_decl_53 β) p c ρ).toNNReal * (aux_sym_3533 (aux_decl_53 β) q c ρ).toNNReal
    rw [(hP k β c ρ hρ).mul p q, Real.toNNReal_mul (le_of_poly_lem_106 hP β c hρ p)]
  map_add_le_max' p q := by
    show (aux_sym_3533 (aux_decl_53 β) (p + q) c ρ).toNNReal ≤
      max (aux_sym_3533 (aux_decl_53 β) p c ρ).toNNReal (aux_sym_3533 (aux_decl_53 β) q c ρ).toNNReal
    exact (Real.toNNReal_le_toNNReal ((hP k β c ρ hρ).add p q)).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le

theorem eq_of_valuation_poly_lem_3 (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ)
    (p : k[X]) : (valuationPolyNnrealDef_5 hP β c ρ hρ p : ℝ) = aux_sym_3533 (aux_decl_53 β) p c ρ :=
  Real.coe_toNNReal _ (le_of_poly_lem_106 hP β c hρ p)

theorem poly_le_of_valuation_nnreal_lem (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    nonZeroDivisors k[X] ≤ (valuationPolyNnrealDef_5 hP β c ρ hρ).supp.primeCompl := by
  intro p hp
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  change p ∉ (valuationPolyNnrealDef_5 hP β c ρ hρ).supp
  rw [Valuation.mem_supp_iff]
  intro h0
  apply hp
  apply ((hP k β c ρ hρ).zero p).1
  rw [← eq_of_valuation_poly_lem_3 hP β c ρ hρ, h0, NNReal.coe_zero]

def valuationNnrealDef_10 (hP : valuationNnrealDef_22) (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) (hρ : 0 < ρ) :
    Valuation (RatFunc k) ℝ≥0 :=
  (valuationPolyNnrealDef_5 hP β c ρ hρ).extendToLocalization (poly_le_of_valuation_nnreal_lem hP β c ρ hρ) (RatFunc k)

theorem aux_lem_3393 (hE : AuxNs6813.valuationAlgHomNnrealDef_20) (hP : valuationNnrealDef_22) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (hρ : 0 < ρ) (hx : Transcendental k x)
    (halg : Algebra.IsAlgebraic k⟮x⟯ K) : ∃ w, AuxNs444 β x c ρ w := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let v : Valuation k⟮x⟯ ℝ≥0 := (valuationNnrealDef_10 hP β c ρ hρ).comap e.symm.toRingEquiv.toRingHom
  obtain ⟨w, hw⟩ := hE k⟮x⟯ K v
  refine ⟨w, fun p => ?_⟩
  have h1 : aeval x p = algebraMap k⟮x⟯ K (aeval (AdjoinSimple.gen k x) p) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [h1, hw, ← eq_of_valuation_poly_lem_3 hP β c ρ hρ]
  congr 1
  simp [v, e, valuationNnrealDef_10, Valuation.comap_apply]

theorem aux_lt_lem_1339 (β : Valuation k ℝ≥0) {e : k} (he : e ≠ 0) : (0 : ℝ) < β e := by
  have h : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  exact_mod_cast pos_iff_ne_zero.2 h

theorem alg_hom_of_valuation_nnreal_lem (hP : valuationNnrealDef_22) {K : Type} [Field K] [Algebra k K]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hD : AuxNs444 β x c (β e) w) :
    AuxNs4021 β w ((x - algebraMap k K c) / algebraMap k K e) := by
  have L := hP k β c (β e) (aux_lt_lem_1339 β he)
  have h_step_18296 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := by
    intro a
    have h := hD (C a)
    rw [aeval_C, L.const] at h
    exact_mod_cast h
  intro c'
  refine ⟨hc c', ?_⟩
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have h2 : (x - algebraMap k K c) / algebraMap k K e - algebraMap k K c' =
      aeval x (X - C (c + e * c')) / algebraMap k K e := by
    rw [map_sub, aeval_X, aeval_C, map_add, map_mul]
    field_simp
    ring
  rw [h2, map_div₀, hc e]
  have h3 := hD (X - C (c + e * c'))
  rw [L.lin, show c - (c + e * c') = -(e * c') by ring, Valuation.map_neg, map_mul] at h3
  have h5 : w (aeval x (X - C (c + e * c'))) = β e * max 1 (β c') := by
    apply NNReal.coe_injective
    rw [h3]
    push_cast
    rw [mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one]
  rw [h5, mul_div_cancel_left₀ _ h_step_18296]

theorem of_valuation_alg_hom_lem_10 (hP : valuationNnrealDef_22) {K : Type} [Field K] [Algebra k K] [IsAlgClosed k]
    (β : Valuation k ℝ≥0) (x : K) (c e : k) (he : e ≠ 0) (w : Valuation K ℝ≥0)
    (hG : AuxNs4021 β w ((x - algebraMap k K c) / algebraMap k K e)) : AuxNs444 β x c (β e) w := by
  have L := hP k β c (β e) (aux_lt_lem_1339 β he)
  have h_step_18296 : β e ≠ 0 := (Valuation.ne_zero_iff β).2 he
  have hK : algebraMap k K e ≠ 0 := (_root_.map_ne_zero _).2 he
  have hc : ∀ a, w (algebraMap k K a) = β a := fun a => (hG a).1
  have hC : ∀ a, (w (aeval x (C a)) : ℝ) = aux_sym_3533 (aux_decl_53 β) (C a) c (β e) := by
    intro a
    rw [aeval_C, hc, L.const]
  have hM : ∀ p q, (w (aeval x p) : ℝ) = aux_sym_3533 (aux_decl_53 β) p c (β e) →
      (w (aeval x q) : ℝ) = aux_sym_3533 (aux_decl_53 β) q c (β e) →
      (w (aeval x (p * q)) : ℝ) = aux_sym_3533 (aux_decl_53 β) (p * q) c (β e) := by
    intro p q hp hq
    rw [map_mul, map_mul, NNReal.coe_mul, hp, hq, L.mul]
  have hL : ∀ r, (w (aeval x (X - C r)) : ℝ) = aux_sym_3533 (aux_decl_53 β) (X - C r) c (β e) := by
    intro r
    have h2 : aeval x (X - C r) = algebraMap k K e *
        ((x - algebraMap k K c) / algebraMap k K e - algebraMap k K ((r - c) / e)) := by
      rw [map_sub, aeval_X, aeval_C, map_div₀, map_sub]
      field_simp
      ring
    rw [h2, map_mul, (hG _).2, hc, L.lin, map_div₀, Valuation.map_sub_swap β c r,
      NNReal.coe_mul, NNReal.coe_max, NNReal.coe_one, NNReal.coe_div,
      mul_max_of_nonneg _ _ (NNReal.coe_nonneg _), mul_one,
      mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 h_step_18296)]
  intro p
  have aux_sym_8200 : ∀ s : Multiset k, (w (aeval x (s.map fun a => X - C a).prod) : ℝ) =
      aux_sym_3533 (aux_decl_53 β) (s.map fun a => X - C a).prod c (β e) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1]
      exact hC 1
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hM _ _ (hL a) ih
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))]
  exact hM _ _ (hC _) (aux_sym_8200 _)

end IntermediateFieldValuationNs9

open IntermediateFieldValuationNs9 in
theorem aux_lem_8615 : auxDef_11468 := by
  intro hE hP k K _ _ _ β x c
  refine ⟨fun ρ hρ hx halg => aux_lem_3393 hE hP β x c ρ hρ hx halg, fun _ e he w => ?_⟩
  exact ⟨alg_hom_of_valuation_nnreal_lem hP β x c e he w, of_valuation_alg_hom_lem_10 hP β x c e he w⟩

end aux_sym_5167.AuxNs6225.Val
