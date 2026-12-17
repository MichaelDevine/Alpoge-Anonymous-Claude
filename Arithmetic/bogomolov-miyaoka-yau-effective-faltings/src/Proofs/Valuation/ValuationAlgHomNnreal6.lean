import Proofs.Valuation.ValuationAlgHomSubringMem

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem AuxNs3475 : auxDef_12652 := by
  intro G h_step_46992 h_step_20551 aux_sym_9141 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.aux_sym_2786 β) ∈ A := (M.aux_lem_23645 hC β).mpr (M.aux_lem_29337 β ▸ (hM.par _).1)
  have aux_sym_2745 : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β
  obtain ⟨aux_sym_6565, val⟩ := aux_sym_9141 L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.alg_hom_le_lem (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.aux_sym_2786 β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.aux_sym_2786 β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have aux_sym_10539 := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hf.1 x h) (hg.1 x h)
    have aux_sym_5049 := x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, aux_sym_6589, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := aux_sym_2745 _ (le x h v aux_sym_6589)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := h_step_20551 L Ω F t hB X b S M hM β _ (A.sub_mem aux_sym_6589 c1)
      obtain ⟨p, hp, q, hq, e2⟩ := finset_sum_mem_of_valuation_lem hC hM β n hc A hx hy aux_sym_2745
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have aux_sym_7858 := congrArg x.val e1
      rw [x.aux_lem_432 hC (aux_sym_6589.1 x h) (c1.1 x h), aux_sym_5049, sub_self, aux_sym_10539 _ (A.add_mem (aux_sym_2745 r hr) s1) _ hu.aux_lem_8092,
        va _ (aux_sym_2745 r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), aux_sym_10539 _ hx _ hp, aux_sym_10539 _ hy _ hq, aux_sym_5049,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at aux_sym_7858
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v aux_sym_6589)), _,
        A.add_mem h1 (A.mul_mem (aux_sym_2745 d d1) (A.mul_mem hp hu.aux_lem_8092)), _,
        A.add_mem h2 (A.mul_mem (aux_sym_2745 d d1) (A.mul_mem hq hu.aux_lem_8092)), d * r, u, hu.aux_lem_8092, ?_, ?_⟩
      · rw [map_mul, pow_succ, aux_sym_7858.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.aux_decl_114
  · obtain ⟨x, h⟩ := aux_sym_6565
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((h_step_46992 L Ω F t hB X b S M hM β).1 x h).1.1
      ((h_step_46992 L Ω F t hB X b S M hM _).1 x (M.aux_sym_5876.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (aux_sym_2745 (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (h_step_46992 L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.aux_iff_lem_272.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
