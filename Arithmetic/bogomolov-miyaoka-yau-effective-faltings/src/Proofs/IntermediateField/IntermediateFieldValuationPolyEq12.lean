module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly25

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

variable {x : L}

theorem poly_aeval_eq_lem_4 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.algHomComapDef_15[X], R.valuationDef (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := alg_hom_coeff_le_of_poly_lem (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.valuationDef, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.valuationDef (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.valuationDef (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact aux_iff_lem_1694.mp hW
  have hcoeff : ∀ p : k[X], R.valuationDef (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.algHomComapDef_15 := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (aux_iff_lem_1694.mpr (((alg_hom_coeff_le_of_poly_lem (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := alg_hom_eq_of_coeff_lem_3 (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := alg_hom_eq_of_coeff_lem_3 (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem aux_lem_28227 (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.aux_sym_269 c ∈ aux_sym_1352⟮R.aux_sym_269 x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := poly_aeval_eq_lem_4 hx hc hW
    have hxW : x ∈ R.W := aux_iff_lem_1694.mpr (aux_eq_lem_1877 hx).le
    rw [(aux_eq_lem_11679 (aux_lem_21921 hxW a).1 hb).2, (aux_lem_21921 hxW a).2, (aux_lem_21921 hxW b).2]
    have hmem : ∀ p : aux_sym_1352[X], aeval (R.aux_sym_269 x) p ∈ aux_sym_1352⟮R.aux_sym_269 x⟯ := fun p =>
      algebra_adjoin_le_adjoin aux_sym_1352 _ (aeval_mem_adjoin_singleton aux_sym_1352 _)
    exact div_mem (hmem _) (hmem _)
  · rw [aux_eq_zero_lem_384 hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem AuxNs564.sum_le_lem_411 (h : R.AuxNs564 x y) (c : ι → k⟮x⟯) (j : ι) :
    R.valuationDef (c j : L) ≤ R.valuationDef (∑ j, c j • y j) := by
  refine alg_hom_sum_le_of_finset_lem_2 (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.aux_sym_269 (d i : L) ∈ aux_sym_1352⟮R.aux_sym_269 x⟯ := fun i =>
    aux_lem_28227 h.fld_2138.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem AuxNs564.sum_iff_lem_15 (h : R.AuxNs564 x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact aux_iff_lem_1694.mpr ((h.sum_le_lem_411 c j).trans (aux_iff_lem_1694.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem AuxNs564.sum_lem_116 [aux_sym_6047 k L] (h : R.AuxNs564 x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.submodule_eq_lem_31]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.sum_iff_lem_15 c).mp (hc ▸ hf), hc.symm⟩

theorem AuxNs564.coeff_lem_48 [aux_sym_6047 k L] (h : R.AuxNs564 x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.sum_lem_116 hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h_step_27826 : ∀ g ∈ N, g ∈ R.W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact h.mem j
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a g _ hg =>
      rw [Algebra.smul_def]
      exact mul_mem (ValuationSubring.mem_comap.mp a.2) hg
  have hint : IsIntegral O f := by
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range y)) f fun g hg => ?_
    · intro hb
      have h1 := hN 1 R.W.one_mem
      rw [hb, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact hN _ (mul_mem hf (h_step_27826 g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end AuxNs353

end aux_sym_5167.aux_sym_3096
