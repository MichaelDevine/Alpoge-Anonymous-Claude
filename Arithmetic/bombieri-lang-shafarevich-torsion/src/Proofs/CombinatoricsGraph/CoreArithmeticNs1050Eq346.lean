module

public import Proofs.CoreArithmetic.CoreArithmeticNs1050CoreArithmeticNs2216
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
open Polynomial
open scoped NNReal

variable {E N : Type*} [Field E] [Field N] [Algebra E N] [FiniteDimensional E N]
  {w : Valuation N ℝ≥0}

private theorem val_eq_lem_346 (x : w.valuationSubring) :
    reduce w (x : N) = IsLocalRing.residue _ x := by
  unfold reduce
  split_ifs with h
  · rfl
  · exact absurd ((w.mem_valuationSubring_iff _).1 x.2) h

private theorem combinatorics_graph_lt_of_val_lem_2 {x : w.valuationSubring}
    (hx : IsLocalRing.residue _ x = 0) : w (x : N) < 1 := by
  rw [← val_eq_lem_346] at hx
  exact (mvpoly_poly_val_iff_lem_4 ((w.mem_valuationSubring_iff _).1 x.2)).1 hx

private theorem coeff_prod_le_lem_12 {x z : N} (hx : w x ≤ 1) (hz : w z ≤ 1) : w (x - z) ≤ 1 :=
  (w.map_sub x z).trans (max_le hx hz)

private theorem coeff_prod_mem_lem_6 {ι F : Type*} [FunLike F N N] [RingHomClass F N N] (φ : F)
    (S : Finset ι) (a : ι → N) (n : ℕ) :
    φ ((∏ q ∈ S, (X - C (a q))).coeff n) = (∏ q ∈ S, (X - C (φ (a q)))).coeff n := by
  change (φ : N →+* N) _ = _
  rw [← coeff_map, Polynomial.map_prod]
  simp

private theorem val_prod_mem_lem {ι : Type*} (S : Finset ι) (a : ι → N) (ha : ∀ q, w (a q) ≤ 1) :
    ∏ q ∈ S, (X - C (a q)) = (∏ q ∈ S, (X - C (⟨a q, (w.mem_valuationSubring_iff _).2 (ha q)⟩ :
      w.valuationSubring))).map w.valuationSubring.subtype := by
  simp [Polynomial.map_prod]

private theorem coeff_prod_le_lem_18 {ι : Type*} (S : Finset ι) (a : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (n : ℕ) : w ((∏ q ∈ S, (X - C (a q))).coeff n) ≤ 1 := by
  rw [val_prod_mem_lem S a ha, coeff_map]
  exact (w.mem_valuationSubring_iff _).1 (Subtype.property _)

private theorem coeff_prod_lt_lem {ι : Type*} (S : Finset ι) (a b : ι → N)
    (ha : ∀ q, w (a q) ≤ 1) (hb : ∀ q, w (b q) ≤ 1)
    (hab : ∀ q ∈ S, reduce w (a q) = reduce w (b q)) (n : ℕ) :
    w ((∏ q ∈ S, (X - C (a q))).coeff n - (∏ q ∈ S, (X - C (b q))).coeff n) < 1 := by
  rw [val_prod_mem_lem S a ha, val_prod_mem_lem S b hb, coeff_map, coeff_map, ← map_sub,
    ValuationSubring.coe_subtype]
  apply combinatorics_graph_lt_of_val_lem_2
  rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P : (CoreArithmeticNs2216 w)[X] => P.coeff n) (Finset.prod_congr rfl fun q hq => ?_)
  simp only [Polynomial.map_sub, map_X, map_C]
  rw [← val_eq_lem_346, ← val_eq_lem_346]
  exact congrArg (fun c => X - C c) (hab q hq)

private theorem prod_lt_lem_30 {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (polynomial_rings_eq_lem_1442 : q0 ∈ S) (h0 : w (y - a q0) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).eval y) < 1 := by
  classical
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.mul_prod_erase S (fun q => y - a q) polynomial_rings_eq_lem_1442, map_mul, map_prod]
  exact (mul_le_of_le_one_right zero_le
    (Finset.prod_le_one fun q _ => coeff_prod_le_lem_12 hy1 (ha q))).trans_lt h0

private theorem deriv_prod_mem_lem_12 {ι : Type*} {S : Finset ι} {a : ι → N} {y : N}
    (ha : ∀ q, w (a q) ≤ 1) (hy1 : w y ≤ 1) {q0 : ι} (polynomial_rings_eq_lem_1442 : q0 ∈ S) (h0 : w (y - a q0) < 1)
    (coeff_ne_zero_of_val_lem : ∀ q ∈ S, q ≠ q0 → ¬ w (y - a q) < 1) :
    w ((∏ q ∈ S, (X - C (a q))).derivative.eval y) = 1 := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.add_sum_erase S _ polynomial_rings_eq_lem_1442]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  have main : w (∏ q ∈ S.erase q0, (y - a q)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun q hq => ?_
    exact le_antisymm (coeff_prod_le_lem_12 hy1 (ha q))
      (not_lt.1 (coeff_ne_zero_of_val_lem q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)))
  have IsCombinatoricsGraphLtPred14 : w (∑ q ∈ S.erase q0, ∏ b ∈ S.erase q, (y - a b)) < 1 := by
    refine w.map_sum_lt one_ne_zero fun q hq => ?_
    rw [← Finset.mul_prod_erase (S.erase q) (fun b => y - a b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hq).symm, polynomial_rings_eq_lem_1442⟩), map_mul, map_prod]
    exact (mul_le_of_le_one_right zero_le
      (Finset.prod_le_one fun b _ => coeff_prod_le_lem_12 hy1 (ha b))).trans_lt h0
  rw [w.map_add_eq_of_lt_left (main ▸ IsCombinatoricsGraphLtPred14), main]
theorem poly_deriv_ne_zero_lem_8 {y : N} (hy1 : w y ≤ 1) (hy : ∀ ι ∈ val_lt_lem_298 E w, ι y = y) :
    ∃ P : N[X], (∀ i, w (P.coeff i) ≤ 1 ∧ (∀ ι ∈ val_lt_lem_298 E w, ι (P.coeff i) = P.coeff i) ∧
      ∀ ρ ∈ sum_eq_lem_1494 E w, w (ρ (P.coeff i) - P.coeff i) < 1) ∧
      w (P.eval y) < 1 ∧ w (P.derivative.eval y) = 1 := by
  classical
  let F : coreArithmeticDef_1748 E w → N := fun q => coreArithmeticDef_888 E w q y
  have val_fld_1424 : ∀ q, w (F q) ≤ 1 := fun q => ((core_arithmetic_mem_lem_606 q) y).trans_le hy1
  have hFI : ∀ q, ∀ ι ∈ val_lt_lem_298 E w, ι (F q) = F q := fun q => core_arithmetic_mem_lem_238 hy (core_arithmetic_mem_lem_606 q)
  let one : coreArithmeticDef_1748 E w := QuotientGroup.mk (⟨1, (sum_eq_lem_1494 E w).one_mem⟩ : sum_eq_lem_1494 E w)
  have matrix_linear_le_lem_796 : F one = y := (core_arithmetic_eq_lem_21048 (sum_eq_lem_1494 E w).one_mem hy).trans (AlgEquiv.one_apply y)
  have : Nonempty (coreArithmeticDef_1748 E w) := ⟨one⟩
  let r : coreArithmeticDef_1748 E w → CoreArithmeticNs2216 w := fun q => reduce w (F q)
  have h_step_hyp_47996 : ∀ p q, r p = r q ↔ w (F p - F q) < 1 := fun p q =>
    core_arithmetic_iff_lem_520 (val_fld_1424 p) (val_fld_1424 q)
  let IsCoreArithmeticExistsPred526 : coreArithmeticDef_1748 E w → coreArithmeticDef_1748 E w := fun q => Function.invFun r (r q)
  have prop_fld_1984 : ∀ q, r (IsCoreArithmeticExistsPred526 q) = r q := fun q => Function.invFun_eq ⟨q, rfl⟩
  let S : Finset (coreArithmeticDef_1748 E w) := Finset.univ.image IsCoreArithmeticExistsPred526
  have h_mem_hyp_3200 : ∀ q, IsCoreArithmeticExistsPred526 q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : ∀ q ∈ S, IsCoreArithmeticExistsPred526 q = q := by
    intro q hq
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    change Function.invFun r (r (IsCoreArithmeticExistsPred526 p)) = Function.invFun r (r p)
    rw [prop_fld_1984]
  have hinj : ∀ p ∈ S, ∀ q ∈ S, r p = r q → p = q := by
    intro p hp q hq h
    rw [← hS p hp, ← hS q hq]
    change Function.invFun r (r p) = Function.invFun r (r q)
    rw [h]
  have polynomial_rings_eq_lem_1442 : IsCoreArithmeticExistsPred526 one ∈ S := h_mem_hyp_3200 one
  have h0 : w (y - F (IsCoreArithmeticExistsPred526 one)) < 1 := by
    have h := (h_step_hyp_47996 _ _).1 (prop_fld_1984 one)
    rwa [matrix_linear_le_lem_796, ← neg_sub, Valuation.map_neg] at h
  have coeff_ne_zero_of_val_lem : ∀ q ∈ S, q ≠ IsCoreArithmeticExistsPred526 one → ¬ w (y - F q) < 1 := by
    intro q hq h_ne_zero_hyp_142 h
    refine h_ne_zero_hyp_142 (hinj q hq _ polynomial_rings_eq_lem_1442 ?_)
    rw [prop_fld_1984, h_step_hyp_47996, matrix_linear_le_lem_796, ← neg_sub, Valuation.map_neg]
    exact h
  refine ⟨∏ q ∈ S, (X - C (F q)), fun i => ⟨coeff_prod_le_lem_18 S F val_fld_1424 i, fun ι hι => ?_,
    fun ρ hρ => ?_⟩, prod_lt_lem_30 val_fld_1424 hy1 polynomial_rings_eq_lem_1442 h0, deriv_prod_mem_lem_12 val_fld_1424 hy1 polynomial_rings_eq_lem_1442 h0 coeff_ne_zero_of_val_lem⟩
  · rw [coeff_prod_mem_lem_6]
    simp only [fun q => hFI q ι hι]
  · let ρ' : sum_eq_lem_1494 E w := ⟨ρ, hρ⟩
    have h_step_hyp_51804 : ∀ q, ρ (F q) = F (ρ' • q) := fun q => core_arithmetic_eq_lem_5358 hρ q hy
    let t : coreArithmeticDef_1748 E w → coreArithmeticDef_1748 E w := fun q => IsCoreArithmeticExistsPred526 (ρ' • q)
    have ht : Set.InjOn t S := by
      intro p hp q hq h
      have h1 := congrArg r h
      change r (IsCoreArithmeticExistsPred526 (ρ' • p)) = r (IsCoreArithmeticExistsPred526 (ρ' • q)) at h1
      rw [prop_fld_1984, prop_fld_1984, h_step_hyp_47996, ← h_step_hyp_51804, ← h_step_hyp_51804, ← map_sub, hρ] at h1
      exact hinj p hp q hq ((h_step_hyp_47996 p q).2 h1)
    have himage : S.image t = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun q _ => h_mem_hyp_3200 _)
        (Finset.card_image_of_injOn ht).ge
    have h_step_hyp_4030 : ∏ q ∈ S, (X - C (F (t q))) = ∏ q ∈ S, (X - C (F q)) := by
      rw [← Finset.prod_image (f := fun q => X - C (F q)) ht, himage]
    rw [coeff_prod_mem_lem_6, ← h_step_hyp_4030]
    simp only [h_step_hyp_51804]
    exact coeff_prod_lt_lem S _ _ (fun q => val_fld_1424 _) (fun q => val_fld_1424 _)
      (fun q _ => (prop_fld_1984 (ρ' • q)).symm) i

end Arithmetic2.AbelianHeights.RelativeForm.CoreArithmeticNs1050
