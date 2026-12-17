module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceDefs
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : AuxNs3029 κ k}
  {t : AuxNs1363 κ N k} {x y : K}

omit [Fintype κ] in
private theorem AuxNs3029.aux_lem_7182 (L : AuxNs3029 κ k) (x : K) :
    L.aux_sym_271 x = algebraMap k K L.fld_1836 * (aeval x L.π - algebraMap k K L.b) := by
  rw [AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem AuxNs3029.AuxNs1637.aeval_eq_lem_148 (hL : L.AuxNs1637 n m) (x : K) :
    aeval x L.π = aeval (L.aux_sym_271 x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, AuxNs3029.aux_lem_7182, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem AuxNs3029.AuxNs1637.aux_eq_lem_16309 (hL : L.AuxNs1637 n m) (x : K) : k⟮L.aux_sym_271 x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [AuxNs3029.aux_lem_7182]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.aeval_eq_lem_148, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem AuxNs3029.AuxNs1637.aux_lem_1284 (hL : L.AuxNs1637 n m) (hm : 0 < m) (h : AuxNs2547 x y L.G) :
    Transcendental k (L.aux_sym_271 x) := by
  have H := h.aeval_lem_62 hm hL.fld_672
  rw [hL.aeval_eq_lem_148 x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem AuxNs3029.AuxNs1637.finrank_eq_lem_55 (hL : L.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m)
    (h : AuxNs2547 x y L.G) : finrank k⟮L.aux_sym_271 x⟯ K = n * m := by
  rw [hL.aux_eq_lem_16309 x]
  exact h.finrank_aeval_eq_lem_2 hL.fld_362 hn hm hL.fld_672

private theorem trace_alg_hom_eq_of_intermediate_field_lem {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem AuxNs3029.aux_iff_lem_1945 (h : AuxNs2547 x y L.G) (hD : aeval (L.aux_sym_271 x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : AuxNs5820 e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.aux_sym_4650) * L.num c ^ j *
      C (L.D.comp L.aux_sym_4650) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.aux_sym_271 x) (L.aux_sym_42 x y c) χ = 0 := by
  have h_step_40667 : aeval x L.aux_sym_4650 = L.aux_sym_271 x := rfl
  rw [← h.aux_iff_lem_739]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, h_step_40667]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.aux_sym_271 x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.aux_sym_271 x) L.D ^ (L.wt c * (e - j))) = aeval (L.aux_sym_271 x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.aux_sym_271 x) (χ.coeff j) * L.aux_sym_42 x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_48618 : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel h_step_48618]
  have h_step_17915 : aeval (L.aux_sym_271 x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [AuxNs3029.aux_sym_42, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem AuxNs3029.aeval_sum_eq_lem_12 (x y : K) (γ : κ → Fin N) :
    ∏ c, L.aux_sym_42 x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.aux_sym_271 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [AuxNs3029.aux_sym_42, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem AuxNs3029.trace_alg_hom_lem_2 (hL : L.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m)
    (h : AuxNs2547 x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.aux_sym_271 x⟯ K (Algebra.trace k⟮L.aux_sym_271 x⟯ K (∏ c, L.aux_sym_42 x y c ^ (γ c : ℕ))) =
      (aeval (L.aux_sym_271 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.aux_sym_271 x) ((polyDef_28 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.aux_sym_271 x⟯ K (aeval (AdjoinSimple.gen k (L.aux_sym_271 x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.aux_sym_271 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.aeval_sum_eq_lem_12, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [trace_alg_hom_eq_of_intermediate_field_lem (hL.aux_eq_lem_16309 x), h.trace_alg_hom_of_poly_lem hL.fld_362 hn hm hL.fld_672, aeval_comp,
    ← hL.aeval_eq_lem_148]

private theorem AuxNs3029.trace_aeval_iff_of_poly_lem (hL : L.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m) (h : AuxNs2547 x y L.G)
    (hD : aeval (L.aux_sym_271 x) L.D ≠ 0) (hT : Transcendental k (L.aux_sym_271 x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (polyDef_28 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.aux_sym_271 x⟯ K (∏ c, L.aux_sym_42 x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.aux_sym_271 x)) τ := by
  rw [← (algebraMap k⟮L.aux_sym_271 x⟯ K).injective.eq_iff, L.trace_alg_hom_lem_2 hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem AuxNs1363.aux_iff_lem_2034 (hL : L.AuxNs1637 n m) (hn : 0 < n) (hm : 0 < m) (h : AuxNs2547 x y L.G)
    (hD : L.D ≠ 0) :
    t.AuxNs545 L n m ↔ (∀ c, AuxNs5820 (n * m) (t.χ c)) ∧ t.AuxNs1608 (L.aux_sym_271 x) (L.aux_sym_42 x y) := by
  have hT := hL.aux_lem_1284 hm h
  have h_step_14152 : aeval (L.aux_sym_271 x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.aux_iff_lem_1945 h h_step_14152 (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.trace_aeval_iff_of_poly_lem hL hn hm h h_step_14152 hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨h_step_16576, hh⟩
    exact ⟨h_step_16576, fun c => (L.aux_iff_lem_1945 h h_step_14152 (h_step_16576 c) c).2 (hh.eqn c),
      fun γ => (L.trace_aeval_iff_of_poly_lem hL hn hm h h_step_14152 hT (t.τ γ) γ).2 (hh.trace γ)⟩

end aux_sym_5167.aux_sym_3096
