import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset IntermediateField
open scoped NNReal Classical

namespace IntermediateFieldValuationNs5

theorem aux_le_lem_5596 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : aux_sym_6360 y ≤ aux_sym_6360 x) : x ≤ y := by
  simp only [aux_sym_6360, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end IntermediateFieldValuationNs5

theorem aux_lem_22063 : auxDef_13385 := by
  intro hC hA hK L Ω _ _ _ t hb N b d aux_sym_1538 h_step_40507 w hw h_step_45958
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr aux_sym_1538) fun c => ⟨0, by rw [h_step_40507 c, map_zero]⟩).1
  obtain ⟨h_step_25907, π, -, -, h_step_29668, -, h_step_27302⟩ := (hA.mean L Ω t hb).aux_sym_7738 N
  have hu : 0 < b.aux_sym_303 N := ((hA.mean L Ω t hb).aux_sym_4795 N b).1
  have h_step_10498 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, h_step_40507, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, h_step_10498⟩, D, Subtype.ext aux_sym_1538⟩
  have h_step_38058 : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have h_step_26621 : P.aux_sym_61 w' = 1 := by
    have h1 := h_step_29668 b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, h_step_45958] at h1
    have h2 : ((P.aux_sym_61 w' : ℝ) - 1) * b.aux_sym_303 N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨h_step_18151, hKP⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P h_step_26621
  have h_step_27754 : d w ≠ 0 := fun h => h_step_18151 (Subtype.ext (by rw [h_step_38058]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨h_step_27754, ?_, ?_⟩
  · have h1 := h_step_29668 b (X.D w')
    have h2 := h_step_27302 X rfl b
    rw [hP] at h1 h2
    rw [h_step_38058] at h1
    rw [h1, aux_decl_273, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.aux_sym_210] at h_step_26621
        exact absurd h_step_26621 (by norm_num)
      · rw [h, hC.fld_124 L N.1 P c0 h0] at h_step_26621
        exact absurd h_step_26621 (by norm_num)
    obtain ⟨aux_sym_6867, h_step_10580⟩ := hC.aux_sym_4124 L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.fld_949 L N.1 aux_sym_6867 X.D w' h_step_10580) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have h_step_51377 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have aux_sym_1561 : P.aux_decl_218 0 c' := by
      have h1 := h_step_29668 b c'
      rw [hP] at h1
      have h2 : aux_sym_6360 1 ≤ aux_sym_6360 (b.1 c) := aux_sym_6850 (hpos c hc0) hc1
      rw [aux_sym_1385] at h2
      change aux_sym_6360 (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.aux_sym_61 c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : aux_sym_6867 c' ∈ P.R := by
      have := (hC.fld_264 L N.1 P w' (aux_sym_6867.restrictScalars ℤ) 0 h_step_26621 fun c0 => by
        change aux_sym_6867 (algebraMap L N.1 c0) = _
        rw [aux_sym_6867.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.aux_sym_1768 L N.1 P c').2 aux_sym_1561)
      change aux_sym_6867 w' ∈ P.R
      rw [h_step_10580]; exact P.R.one_mem
    by_cases hz : aux_sym_6867 c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← h_step_38058 c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have h_step_34679 := (hC.aux_sym_1768 L N.1 P (aux_sym_6867 c')).1 hmem
    rw [P.aux_iff_lem_967 hz] at h_step_34679
    have h_step_51268 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero h_step_18151 hz
    have hdc : d c ≠ 0 := fun h => h_step_51268 (Subtype.ext (by rw [h_step_38058]; exact h))
    apply IntermediateFieldValuationNs5.aux_le_lem_5596 (hpos _ hdc) (hpos _ h_step_27754)
    have h1 := h_step_29668 b (X.D c')
    have h2 := h_step_29668 b (X.D w')
    rw [hP] at h1 h2
    rw [h_step_38058] at h1 h2
    rw [h1, h2, hX, hC.aux_sym_7194 L N.1 P _ _ h_step_18151 hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.aux_sym_61 (aux_sym_6867 c') : ℝ) := by exact_mod_cast h_step_34679
    nlinarith

end aux_sym_5167.AuxNs6291.AuxNs3879
