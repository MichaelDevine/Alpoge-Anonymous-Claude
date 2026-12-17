import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_19864 : auxDef_3443 := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', aux_sym_6544, aux_sym_6589, ho, l1, aux_sym_1247⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨aux_sym_8180, x1, aux_sym_9368⟩ := h'.par β'
  obtain ⟨c0, h_step_10996, h_step_55453, hxy⟩ := aux_sym_9368 aux_sym_6544
  obtain ⟨c, rfl⟩ := hB.aux_lem_159 c0 two_pos
  have hc : c ≠ 0 := fun h => h_step_10996 (by simp [h])
  have aux_sym_3044 : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.aux_sym_2786 β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.aux_sym_2786 β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at h_step_55453
  have len : M'.aux_sym_272 β' = 2 * aux_sym_6360 (b.1 c) := by rw [AuxStruct121.aux_sym_272, v2, aux_lem_27474, Nat.cast_two]
  have mid : M'.aux_sym_7899 b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr aux_sym_3044) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [AuxStruct121.gen, if_pos aux_sym_6544]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ aux_sym_1247⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.aux_sym_3533 L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.fld_2024 L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.aux_eq_lem_16600, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, aux_sym_1252, -⟩ := W.fld_2117 L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs4937 b.1 M → ∀ i, M.aux_sym_4658 X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.aux_sym_4658 X n i q) (Finset.mem_univ i)).trans
      ((W.aux_sym_5384 L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 aux_sym_1252
  have aux_sym_7411 : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.AuxStruct4 β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.aux_sym_3971 _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [aux_sym_1252 h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨aux_sym_7411, fun h0 => ?_⟩
  rw [aux_sym_6589] at v1
  rw [ho] at x1
  have aux_sym_1323 : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.aux_iff_lem_2068 (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.aux_iff_lem_2068 v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.fld_124 _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.fld_2277 L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [AuxStruct121.aux_sym_8801, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [aux_sym_6589, e, map_mul, aux_sym_1323, g2, one_mul]
  have a2 := (K.aux_sym_766 L Ω F t hB X b S' M' h' β' aux_sym_6544 _ aux_sym_7411.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ aux_sym_7411).1.resolve_left ((h'.toAuxStruct159.aux_iff_lem_2068 a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have aux_sym_6438 : β'.2.aux_sym_61 (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) := by
    have u := (hV.aux_iff_lem_2068 g1.le).mp g1
    rw [ho, e, hV.aux_sym_6601 _ _ _ aux_sym_1323.le g2.le, hV.aux_eq_lem_1979 g1, hC.aux_sym_7194 _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.aux_sym_7194 _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.aux_eq_lem_11419 hC.aux_sym_7194 u, β.2.aux_eq_lem_11419 hC.aux_sym_7194 s1,
      hV.aux_eq_lem_15086 v1.le d1, β.2.aux_eq_lem_10546 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 v1.le).mp v1) ((hV.aux_iff_lem_2068 d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.fld_1197 _ _ _ _ _ x1, x1, AuxStruct121.aux_sym_8801]
    ring
  rw [aux_sym_6438] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end aux_sym_5167.AuxNs6291.AuxNs2339
