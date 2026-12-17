module

public import Proofs.Valuation.ValuationPolyTrace
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1922
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem aux_lem_25203 (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem lt_of_local_ring_lem_2 {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← aux_lem_25203] at hx
  exact (aux_iff_lem_1298 ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem aux_le_lem_7804 {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem coeff_prod_eq_of_finset_lem_2 {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem prod_lem_109 {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem coeff_prod_le_lem_4 {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [prod_lem_109 S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem coeff_prod_lt_of_finset_lem {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [prod_lem_109 S a ha, prod_lem_109 S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply lt_of_local_ring_lem_2
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (aux_sym_5890 w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← aux_lem_25203, ← aux_lem_25203]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem eval_prod_lt_of_finset_lem {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (aux_sym_2439 : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) aux_sym_2439, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => aux_le_lem_7804 hy1 (ha q))).trans_lt h0

private theorem eval_prod_eq_of_finset_lem {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (aux_sym_2439 : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (aux_sym_8036 : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ aux_sym_2439]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (aux_le_lem_7804 hy1 (ha q))
      (not_lt.1 (aux_sym_8036 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have aux_sym_5108 : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, aux_sym_2439⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => aux_le_lem_7804 hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ aux_sym_5108), main]
theorem aux_lem_14107 {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ aux_sym_10690 E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ aux_sym_10690 E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ aux_decl_758 E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : auxDef_8294 E w → N := fun q => algHomDef_79 E w q y
  have aux_sym_2568 : ∀ q, w (F q) ≤ 1 := fun q => ((aux_mem_lem_1240 q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ aux_sym_10690 E w, ι (F q) = F q := fun q => eq_of_alg_hom_lem_44 hy (aux_mem_lem_1240 q)
  let one : auxDef_8294 E w := QuotientGroup.mk (⟨1, (aux_decl_758 E w).one_mem⟩ : aux_decl_758 E w)
  have aux_sym_3753 : F one = y := (subgroup_eq_of_alg_hom_lem (aux_decl_758 E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (auxDef_8294 E w) := ⟨one⟩
  let r : auxDef_8294 E w → aux_sym_5890 w := fun q => reduce w (F q)
  have h_step_42453 : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    aux_iff_lem_982 (aux_sym_2568 p) (aux_sym_2568 q)
  let aux_sym_10991 : auxDef_8294 E w → auxDef_8294 E w := fun q => Function.invFun r (r q)
  have aux_sym_9291 : ∀ q, r (aux_sym_10991 q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (auxDef_8294 E w) := Finset.univ.image aux_sym_10991
  have h_step_41464 : ∀ q, aux_sym_10991 q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, aux_sym_10991 q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (aux_sym_10991 p)) = Function.invFun r (r p)
    rw [aux_sym_9291]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have aux_sym_2439 : aux_sym_10991 one ∈ S := h_step_41464 one
  have h0 : w (y - F (aux_sym_10991 one)) < 1 := by
    have h := (h_step_42453 _ _).1 (aux_sym_9291 one)
    rwa [aux_sym_3753, ← neg_sub, Valuation.map_neg] at h
  have aux_sym_8036 : ∀ q ∈ S, q ≠ aux_sym_10991 one → ¬ w (y - F q) < 1 := by
    intro q hq h_step_4304 h
    refine h_step_4304 (hinj q hq _ aux_sym_2439 ?_)
    rw [aux_sym_9291, h_step_42453, aux_sym_3753, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨coeff_prod_le_lem_4 S F aux_sym_2568 i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, eval_prod_lt_of_finset_lem aux_sym_2568 hy1 aux_sym_2439 h0, eval_prod_eq_of_finset_lem aux_sym_2568 hy1 aux_sym_2439 h0 aux_sym_8036⟩
  · rw [coeff_prod_eq_of_finset_lem_2]
    simp only [fun q => hFI q ι hι]
  · let ρ' : aux_decl_758 E w := ⟨ρ, hρ⟩
    have h_step_45866 : ∀ q, ρ (F q) = F (ρ' • q) := fun q => eq_of_alg_hom_lem_60 hρ q hy
    let t : auxDef_8294 E w → auxDef_8294 E w := fun q => aux_sym_10991 (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (aux_sym_10991 (ρ' • p)) = r (aux_sym_10991 (ρ' • q)) at h1
      rw [aux_sym_9291, aux_sym_9291, h_step_42453, ← h_step_45866, ← h_step_45866, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((h_step_42453 p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => h_step_41464 _)
        (Finset.card_image_of_injOn ht).ge
    have h_step_3546 : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [coeff_prod_eq_of_finset_lem_2, ← h_step_3546]
    simp only [h_step_45866]
    exact coeff_prod_lt_of_finset_lem S _ _ (fun q => aux_sym_2568 _) (fun q => aux_sym_2568 _)
      (fun q _ => (aux_sym_9291 (ρ' • q)).symm) i

end aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1922
