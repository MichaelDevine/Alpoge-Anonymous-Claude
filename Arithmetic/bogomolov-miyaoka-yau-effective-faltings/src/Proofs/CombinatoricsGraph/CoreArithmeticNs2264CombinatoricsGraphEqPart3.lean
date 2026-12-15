import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_5442 : IsMatrixLinearEqPred842 := by
  intro hM hC hT hE L Ω F _ _ _ _ _ _ t hb hg C b S M hm h_step_hyp_22738 _ N' e u ζ γ G hq ht h_step_hyp_26672 hlen hc
  have hV := hm.toCoreArithmeticNs1792
  have mv : ∀ k : ℕ, b.ConvexMeasureNs1152 (γ ^ k : Ω ≃ₐ[C.N.1] Ω) b := fun k => by
    induction k with
    | zero => exact fun a => rfl
    | succ k ih => exact fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← ht.core_arithmetic_exists_lem_1016, ← ih]
  have h_eq_hyp_3362 : ∀ (k : ℕ) β, (G.π ^ k) (S.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 ((G.π ^ k) β) := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, G.matrix_linear_eq_lem_3368, Equiv.Perm.mul_apply]
  have hn : ∀ β ∈ S.convexMeasureDef_14, ∃ c, c ≠ 0 ∧ M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c ∧ M.mvpolyPolySuppDef β = matrixLinearDef_900 (b.1 c) ∧
      0 < ⌊M.mvpolyPolySuppDef β / matrixLinearDef_900 (b.1 u)⌋₊ ∧ M.mvpolyPolySuppDef β = ⌊M.mvpolyPolySuppDef β / matrixLinearDef_900 (b.1 u)⌋₊ * matrixLinearDef_900 (b.1 u) := fun β hβ => by
    obtain ⟨c, h1, h2⟩ := hc β hβ
    have h3 := ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1
    have h4 := (hM.coord L Ω F t hb C.X b S M hm.pre (S.matrix_linear_eq_lem_3368 β)).2.2.1
    have h5 : M.mvpolyPolySuppDef β = matrixLinearDef_900 (b.1 c) := by rw [← hV.ext (S.matrix_linear_eq_lem_3368 β).1, ← h2, map_mul, h4, mul_one, ComplexAnalyticNs64.mvpolyPolySuppDef]
    obtain ⟨n, h⟩ := ht.int c h1
    rw [← h5] at h
    have core_arithmetic_eq_lem_23628 : (0 : ℝ) < n := pos_of_mul_pos_left (h ▸ h3) ht.size.1.le
    lift n to ℕ using by exact_mod_cast core_arithmetic_eq_lem_23628.le
    have h7 : ⌊M.mvpolyPolySuppDef β / matrixLinearDef_900 (b.1 u)⌋₊ = n := by rw [h, mul_div_cancel_right₀ _ ht.size.1.ne']; simp
    refine ⟨c, ?_, h2, h5, by rw [h7]; exact_mod_cast core_arithmetic_eq_lem_23628, by rw [h7]; exact_mod_cast h⟩
    rintro rfl
    simp [h5, matrixLinearDef_900] at h3
  refine ⟨⟨fun β => ⌊M.mvpolyPolySuppDef β / matrixLinearDef_900 (b.1 u)⌋₊, ⟨ht.pos, ht.prim, h_step_hyp_22738, hC L Ω F t hb hg C.X b S M hm, ?_,
    fun β hβ => ⟨(hn β hβ).choose_spec.2.2.2.1, by rw [hlen]⟩, fun β hβ k φ φ' h1 h2 h3 => ?_⟩, fun β hβ => ?_⟩,
    fun h0 h1 => ⟨S, M, hm, h0, fun γ' h2 i f hf => ?_⟩⟩
  · ext y i
    have h1 := hq _ (mv e) ht.pow
    have h2 : (G.σ ^ e) i = i := hV.inj (Valuation.ext fun f => ((h1 _ f).1).symm.trans ((h_step_hyp_26672 e).v i f))
    obtain ⟨f, hf, hy⟩ := hV.prop_fld_1048 i (y i)
    rw [(h_step_hyp_26672 e).red i i f y h2 hf hy.symm, AlgEquiv.one_apply, ← hy]
    exact (hV.zmod_iff_lem_40 ((h1 i f).1.trans_le hf) hf).2 ((h1 i f).2 hf)
  · obtain ⟨c, c0, c1, c2, -, matrix_linear_eq_lem_12938⟩ := hn β hβ
    exact hE L Ω F t hb hg C.X b S M hm _ G k (h_step_hyp_26672 k) β hβ φ φ' c _ h1 (by rw [h_eq_hyp_3362, h1]) h2 h3 c1
      ((hT L Ω t hb C.N N' b).2 e u ζ γ ht k _ c c0 (c2.symm.trans matrix_linear_eq_lem_12938))
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 h_step_hyp_22738 β h1).2 hβ).2).1
    have he : (e : ℝ) ≠ 0 := by exact_mod_cast ht.pos.ne'
    rw [coeffAbsSumDef, ← ht.size.2, ← mul_assoc, div_mul_cancel₀ _ he, Nat.cast_add, add_mul,
      ← (hn β h1).choose_spec.2.2.2.2, ← (hn _ h2).choose_spec.2.2.2.2, ComplexAnalyticNs64.log_card_sum_le_lem]
  · obtain ⟨j, hj⟩ := ht.gen γ' h2
    have hσ : G.σ = 1 := Equiv.ext fun i => by
      have := G.map (Pi.single i 1) i
      rw [h1, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
      by_contra h
      rw [Pi.single_eq_of_ne (show G.I.π i ≠ i from h)] at this
      exact zero_ne_one this
    have hσ' : (G.σ ^ j) i = i := by rw [hσ, one_pow]; rfl
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hq ((γ ^ j)⁻¹ * γ') (fun a => by
      rw [h2 a, mv j (((γ ^ j)⁻¹ * γ') a), ← AlgEquiv.mul_apply, mul_inv_cancel_left]) (fun a ha => by
      rw [AlgEquiv.mul_apply, hj a ha, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]) i f
    have e1 : C.ρ γ' f = C.ρ (γ ^ j) (C.ρ ((γ ^ j)⁻¹ * γ') f) := by
      change _ = (C.ρ (γ ^ j) * C.ρ ((γ ^ j)⁻¹ * γ')) f
      rw [← map_mul, mul_inv_cancel_left]
    generalize C.ρ ((γ ^ j)⁻¹ * γ') f = g at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 e1
    have hg1 := witt_subspace_eq_lem_336.trans_le hf
    have r1 := (h_step_hyp_26672 j).v i g
    have r2 := (h_step_hyp_26672 j).red i i g (fun i => M.red i g) hσ' hg1 rfl
    rw [hσ'] at r1
    rw [h1, one_pow, AlgEquiv.one_apply] at r2
    rw [e1]
    exact (hV.zmod_iff_lem_40 (r1.trans_le hg1) hf).1 (r2.symm.trans ((hV.zmod_iff_lem_40 hg1 hf).2 (core_arithmetic_exists_lem_182 hf)))

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
