module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

variable {x : L}

theorem artin_galois_eq_lem_1542 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.matrixLinearDef_1540[X], R.artinGaloisDef_2 (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := coeff_exists_lem_12 (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.artinGaloisDef_2, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.artinGaloisDef_2 (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.artinGaloisDef_2 (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact val_iff_lem_396.mp hW
  have hcoeff : ∀ p : k[X], R.artinGaloisDef_2 (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.matrixLinearDef_1540 := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (val_iff_lem_396.mpr (((coeff_exists_lem_12 (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := mvpoly_poly_eq_lem_2190 (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := mvpoly_poly_eq_lem_2190 (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem polynomial_rings_prop_lem_1712 (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.combinatoricsGraphDef_30 c ∈ coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := artin_galois_eq_lem_1542 hx hc hW
    have hxW : x ∈ R.W := val_iff_lem_396.mpr (artin_galois_eq_lem_1108 hx).le
    rw [(artin_galois_mem_lem_960 (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW a).1 hb).2, (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW a).2, (polynomial_rings_prop_of_mvpoly_poly_lem_744 hxW b).2]
    have hmem : ∀ p : coreArithmeticDef_352[X], aeval (R.combinatoricsGraphDef_30 x) p ∈ coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ := fun p =>
      algebra_adjoin_le_adjoin coreArithmeticDef_352 _ (aeval_mem_adjoin_singleton coreArithmeticDef_352 _)
    exact div_mem (hmem _) (hmem _)
  · rw [artin_galois_eq_zero_lem_152 hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem IsFrame.sum_le_lem_1396 (h : R.IsFrame x y) (c : ι → k⟮x⟯) (j : ι) :
    R.artinGaloisDef_2 (c j : L) ≤ R.artinGaloisDef_2 (∑ j, c j • y j) := by
  refine sum_le_lem_1332 (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.combinatoricsGraphDef_30 (d i : L) ∈ coreArithmeticDef_352⟮R.combinatoricsGraphDef_30 x⟯ := fun i =>
    polynomial_rings_prop_lem_1712 h.val_fld_4866.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem IsFrame.sum_iff_lem_46 (h : R.IsFrame x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact val_iff_lem_396.mpr ((h.sum_le_lem_1396 c j).trans (val_iff_lem_396.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem IsFrame.sum_eq_lem_1220 [CoreArithmeticNs2252 k L] (h : R.IsFrame x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.submodule_eq_lem_234]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.sum_iff_lem_46 c).mp (hc ▸ hf), hc.symm⟩

theorem IsFrame.coeff_mem_lem_166 [CoreArithmeticNs2252 k L] (h : R.IsFrame x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.sum_eq_lem_1220 hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h_eq_hyp_4796 : ∀ g ∈ N, g ∈ R.W := by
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
    · exact hN _ (mul_mem hf (h_eq_hyp_4796 g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end MatrixLinearNs112

end Arithmetic2.CurveReduction
