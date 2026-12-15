import Proofs.CoreArithmetic.Local2SumExists112

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

theorem ArtinGaloisNs1546 : IsWittSubspaceEqPred1406 := by
  intro G h_eq_hyp_8192 h_le_hyp_5712 polynomial_rings_le_lem_1622 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.matrix_linear_eq_lem_3368 β) ∈ A := (M.schemes_curves_iff_lem_180 hC β).mpr (M.artin_galois_iff_lem_772 β ▸ (hM.par _).1)
  have IsAbelianHeightsLePred24 : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.core_arithmetic_mem_lem_1034 hC hV β
  obtain ⟨core_arithmetic_le_of_exp_norm_lem, val⟩ := polynomial_rings_le_lem_1622 L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.artin_galois_exists_lem_4 (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.matrix_linear_eq_lem_3368 β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have polynomial_rings_eq_lem_7108 := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (hf.1 x h) (hg.1 x h)
    have polynomialRingsDef_562 := x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, core_arithmetic_eq_lem_15176, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := IsAbelianHeightsLePred24 _ (le x h v core_arithmetic_eq_lem_15176)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := h_le_hyp_5712 L Ω F t hB X b S M hM β _ (A.sub_mem core_arithmetic_eq_lem_15176 c1)
      obtain ⟨p, hp, q, hq, e2⟩ := sum_exists_lem_112 hC hM β n hc A hx hy IsAbelianHeightsLePred24
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have matrix_linear_eq_lem_9940 := congrArg x.val e1
      rw [x.artin_galois_mem_lem_14 hC (core_arithmetic_eq_lem_15176.1 x h) (c1.1 x h), polynomialRingsDef_562, sub_self, polynomial_rings_eq_lem_7108 _ (A.add_mem (IsAbelianHeightsLePred24 r hr) s1) _ hu.core_arithmetic_iff_lem_306,
        va _ (IsAbelianHeightsLePred24 r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), polynomial_rings_eq_lem_7108 _ hx _ hp, polynomial_rings_eq_lem_7108 _ hy _ hq, polynomialRingsDef_562,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at matrix_linear_eq_lem_9940
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v core_arithmetic_eq_lem_15176)), _,
        A.add_mem h1 (A.mul_mem (IsAbelianHeightsLePred24 d d1) (A.mul_mem hp hu.core_arithmetic_iff_lem_306)), _,
        A.add_mem h2 (A.mul_mem (IsAbelianHeightsLePred24 d d1) (A.mul_mem hq hu.core_arithmetic_iff_lem_306)), d * r, u, hu.core_arithmetic_iff_lem_306, ?_, ?_⟩
      · rw [map_mul, pow_succ, matrix_linear_eq_lem_9940.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.convexMeasureDef_14
  · obtain ⟨x, h⟩ := core_arithmetic_le_of_exp_norm_lem
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((h_eq_hyp_8192 L Ω F t hB X b S M hM β).1 x h).1.1
      ((h_eq_hyp_8192 L Ω F t hB X b S M hM _).1 x (M.core_arithmetic_iff_lem_572.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (IsAbelianHeightsLePred24 (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (h_eq_hyp_8192 L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.core_arithmetic_iff_lem_156.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
