module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

open Classical in
theorem AuxNs4300.aux_ne_zero_lem_693 {t : L} (ht : R.AuxNs4300 t) (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288)
    {P : aux_sym_360 k L} {Q : aux_sym_360 aux_sym_1352 aux_sym_1288} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.aux_sym_269 t) ≤ 1) :
    ∃ a ∈ valuationSubalgebraDef k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.aux_sym_269 a ≠ 0 ∧
      Q.aux_sym_61 (R.aux_sym_269 a) = if R.aux_sym_7087 t P Q then 1 else 0 := by
  have h_step_26790 : t ∈ R.W := ht.mem
  have h_step_29658 : t ∈ valuationSubalgebraDef k t := aux_iff_lem_1147.2 fun _ h => h
  by_cases aux_sym_6589 : P.ev t ∈ R.algHomComapDef_15
  · obtain ⟨Q', hQ'⟩ := ht.aux_lem_14106 hg hP aux_sym_6589
    have aux_sym_989 : R.aux_sym_269 t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := finset_ne_zero_lem_5 ht.transcendental hQ'.fld_1151
    obtain ⟨b, h_step_14723, h_step_8747, h_step_9004, h_step_23559⟩ := hm m₀ le_rfl {Q}
    have h_step_23806 : b ∈ valuationSubalgebraDef aux_sym_1352 (R.aux_sym_269 t) := ((aux_iff_lem_1857 aux_sym_989 m₀).1 h_step_14723).1
    obtain ⟨f, h_step_32159, h_step_44254, hfb⟩ := ht.aux_eq_lem_4499 hg h_step_23806
    have hPf : P.1 f ≤ 1 := aux_iff_lem_1147.1 h_step_32159 P hP
    have aux_sym_398 : P.ev f ∈ R.algHomComapDef_15 := ht.aux_sym_911 h_step_32159 h_step_44254 hP aux_sym_6589
    have h_step_37944 : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 aux_sym_398
    have h_step_44006 : Q'.1 b < 1 := (Q'.aux_lem_281 h_step_8747).1 (by rw [h_step_9004]; exact one_pos)
    have hres : R.aux_sym_269 (f - algebraMap k L (P.ev f)) = b := by
      rw [aux_eq_lem_7224 h_step_44254 h_step_37944, alg_hom_eq_lem_411, ← hQ'.fld_1178 f h_step_32159 h_step_44254, hfb,
        (Q'.aux_iff_lem_914 h_step_44006.le).2 h_step_44006, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem h_step_32159 (Subalgebra.algebraMap_mem _ _), sub_mem h_step_44254 h_step_37944,
      P.aux_lem_12156 hPf, by rw [hres]; exact h_step_8747, ?_⟩
    rw [hres]
    by_cases h_step_2166 : Q = Q'
    · subst h_step_2166
      rw [ite_eq_left hQ', h_step_9004]
    · have hn : ¬R.aux_sym_7087 t P Q := fun h => h_step_2166 (ht.aux_eq_lem_10420 hg h hQ')
      rw [ite_eq_right hn, h_step_23559 Q (Finset.mem_singleton_self _) h_step_2166, Finsupp.smul_apply,
        aux_iff_lem_815.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => aux_sym_6589 (e ▸ zero_mem _)
    have h_step_37944 : algebraMap k L (P.ev t) ∉ R.W := fun h => aux_sym_6589 (ValuationSubring.mem_comap.2 h)
    have h_step_8484 : R.valuationDef (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.valuationDef.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => h_step_37944 (aux_iff_lem_1694.2 h))
    have h_step_21908 : algebraMap k L (P.ev t)⁻¹ ∈ R.W := aux_iff_lem_1694.2 h_step_8484.le
    have h_step_33571 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem h_step_21908 h_step_26790
    have aux_sym_8200 : R.aux_sym_269 (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [aux_iff_lem_54 h_step_33571, map_mul]
      exact mul_lt_one_of_lt_of_le h_step_8484 (aux_iff_lem_1694.1 h_step_26790)
    have hres : R.aux_sym_269 (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [aux_eq_lem_7224 (one_mem _) h_step_33571, aux_sym_8200, aux_eq_lem_7411, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) h_step_29658),
      sub_mem (one_mem _) h_step_33571, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.aux_lem_12156 hP
    · rw [ite_eq_right fun h => aux_sym_6589 h.aux_sym_911, hres]
      simp [aux_sym_360.aux_sym_61]

theorem AuxNs168.aux_le_lem_2477 (h : R.AuxNs168) : ∃ sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288, ∀ Q : aux_sym_360 aux_sym_1352 aux_sym_1288, ∃ t : L,
    R.AuxNs4300 t ∧ Q.1 (R.aux_sym_269 t) ≤ 1 ∧ ∀ P, R.aux_sym_7087 t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.fld_1539
  have hg := h.aux_sym_9579
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, aux_eq_zero_lem_1071]; exact isAlgebraic_zero)
  have h_step_49652 : R.aux_sym_269 x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have h_step_6325 : ∀ P : aux_sym_360 k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.aux_sym_3137 h1 h2, mul_inv_cancel₀ hx0]
    exact P.aux_sym_4299 (by simp)
  have key : ∀ P : aux_sym_360 k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.algHomComapDef_15) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.algHomComapDef_15 := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have aux_sym_398 : P.ev x ∉ R.algHomComapDef_15 := fun h2 => hP ⟨h1, h2⟩
      have aux_sym_8036 : P.ev x ≠ 0 := fun e => aux_sym_398 (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => aux_sym_8036 ((P.aux_iff_lem_914 h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (h_step_6325 P h1 hxi)]
      exact (R.algHomComapDef_15.mem_or_inv_mem _).resolve_left aux_sym_398
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.aux_iff_lem_914 hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : aux_sym_360 k L, ∃ Q : aux_sym_360 aux_sym_1352 aux_sym_1288, (P.1 x ≤ 1 ∧ P.ev x ∈ R.algHomComapDef_15 → R.aux_sym_7087 x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.algHomComapDef_15) → R.aux_sym_7087 x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.algHomComapDef_15
    · obtain ⟨Q, hQ⟩ := hx.aux_lem_14106 hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.aux_decl_130.aux_lem_14106 hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp aux_sym_2720 using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.aux_sym_269 x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.aux_eq_lem_10420 hg ((aux_sym_2720 P).1 ⟨hPQ.le_one, hPQ.aux_sym_911⟩) hPQ⟩
  · have hQi : Q.1 (R.aux_sym_269 x⁻¹) < 1 := by
      rw [aux_eq_lem_14107]
      exact (Q.1.one_lt_val_iff h_step_49652).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.aux_decl_130, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.algHomComapDef_15) := by
      rintro ⟨h1, h2⟩
      have hmul := h_step_6325 P h1 hPQ.le_one
      have h0 : R.auxDef_8635 (P.ev x⁻¹) = 0 := by
        rw [← hPQ.fld_1178 x⁻¹ (aux_iff_lem_1147.2 fun _ h => h) hx.aux_decl_130.mem]
        exact (Q.aux_iff_lem_914 hQi.le).2 hQi
      have e := congrArg R.aux_sym_10811
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.aux_sym_911⟩ : R.algHomComapDef_15) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← aux_eq_lem_3715, ← aux_eq_lem_3715] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.aux_sym_911⟩ : R.algHomComapDef_15) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.aux_decl_130.aux_eq_lem_10420 hg ((aux_sym_2720 P).2 hn) hPQ

end AuxNs353

end aux_sym_5167.aux_sym_3096
