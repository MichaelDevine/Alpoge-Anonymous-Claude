import Proofs.Norm.NormMod6
import Proofs.Norm.NormListExists2
import Proofs.Norm.AlgHomNormEq2

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_lem_1268 : AuxNs2194 := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩, k₂, x₂, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩
  haveI := hR.aux_sym_8914
  obtain ⟨C, hx, hz, -⟩ := hR.aux_decl_285 h2
  have two : ((2 : aux_sym_3833 K (a 1)) : F) = 2 := map_ofNat (aux_sym_3833 K (a 1)).subtype 2
  have aux_sym_638 : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧
      aux_sym_6 g = ‖c‖ ∧ aux_sym_6 (g ^ n) = aux_sym_6 (2 : aux_sym_3833 K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c ∧ aux_sym_6 g = ‖c‖ :=
      ⟨aux_sym_5653 c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), of_norm_lem_8 _ _, rfl, norm_eq_lem_38 _ _⟩
    refine ⟨g, a1, a2, a3, aux_eq_lem_6371 ?_⟩
    rw [← aux_eq_lem_7830 (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.aux_sym_6544]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : aux_sym_3833 K (a 1), aux_sym_10149 g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨aux_sym_5653 c (this.trans (max_le h.le le_rfl)), of_norm_lem_8 _ _, rfl⟩
  obtain ⟨ω, h_step_52041, hω⟩ := (aux_sym_10149.aux_sym_121 2 : aux_sym_10149 (2 : aux_sym_3833 K (a 1))).aux_sym_196 (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have aux_sym_4323 : aux_sym_10149 w := hw ▸ h_step_52041.pow 2
  have aux_sym_1230 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have aux_sym_6643 : w ≠ 0 := by rintro rfl; exact C.aux_sym_2390 (by simpa using aux_sym_1230.symm)
  have h_step_20968 : max (aux_sym_326 (7 / 4)) 0 = aux_sym_6 (w ^ 14) := by
    rw [max_eq_left (aux_lt_lem_1122 _).le, hw, ← pow_mul, aux_lem_21375,
      aux_lem_22754 (aux_sym_3290 _) (by rw [← aux_lem_21375, hω, C.aux_sym_6544]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : aux_sym_3833 K (a 1)}, aux_sym_10149 g → aux_sym_6 (g ^ 4) = aux_sym_6 (2 : aux_sym_3833 K (a 1)) → ∃ p, aux_sym_10149 p ∧ g = w ^ 2 * p ∧ aux_sym_6 p = 1 :=
    fun {g} cg h => by
      have e : aux_sym_6 (g ^ 4) = aux_sym_6 ((w ^ 2) ^ 4) := h.trans (congrArg aux_sym_6 (by linear_combination -aux_sym_1230))
      have e' := aux_le_lem_3800 four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (aux_sym_4323.pow 2).aux_sym_148 (aux_le_lem_3800 four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (aux_lem_8509 _) (le_of_not_gt fun b => e'.not_gt ((aux_sym_4323.pow 2).aux_sym_117 (pow_ne_zero 2 aux_sym_6643) b))⟩
  obtain ⟨μ, aux_sym_1713, h_step_20912, h_step_53767, aux_sym_9427⟩ := aux_sym_638 v 8 (by norm_num) v1
  replace aux_sym_9427 := aux_sym_9427.trans (congrArg aux_sym_6 aux_sym_1230.symm)
  have aux_sym_5558 : aux_sym_6 μ = aux_sym_6 w := le_antisymm (aux_le_lem_3800 (by norm_num) aux_sym_9427.le) (aux_le_lem_3800 (by norm_num) aux_sym_9427.ge)
  have p0 : 0 < aux_sym_6 μ := (aux_sym_10510 aux_sym_6643).trans_eq aux_sym_5558.symm
  have hμ : aux_sym_6 μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← aux_lem_21375, aux_sym_9427, aux_sym_1230, C.aux_sym_6544]; norm_num)
  rw [← h_step_53767, ← h_step_20912, aux_sym_2891, ← hz] at v2
  rw [← h_step_53767, ← h_step_20912, auxDef_11174, ← hx] at v3
  replace v2 : aux_sym_6 (C.z - 1 - μ * (1 + aux_decl_268 K (a 1))) < aux_sym_6 μ := v2.aux_sym_344 h2 p0
  replace v3 : aux_sym_6 (C.x - aux_decl_268 K (a 1) - μ * (1 + aux_decl_268 K (a 1))) < aux_sym_6 μ := v3.aux_sym_344 h2 p0
  have m1 : aux_sym_6 (C.z - 1) ≤ aux_sym_6 μ := (congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 v2.le (aux_le_lem_6500 μ (1 + aux_decl_268 K (a 1))))
  have aux_sym_1112 : aux_sym_6 (C.x - aux_decl_268 K (a 1)) ≤ aux_sym_6 μ := (congrArg aux_sym_6 (by ring)).trans_le (aux_lem_11114 v3.le (aux_le_lem_6500 μ (1 + aux_decl_268 K (a 1))))
  obtain ⟨b, hb, -⟩ := aux_sym_1713.aux_sym_148 m1
  obtain ⟨b', hb', -⟩ := aux_sym_1713.aux_sym_148 aux_sym_1112
  obtain ⟨K₁, c1, e1⟩ := un k₁ aux_sym_1323
  obtain ⟨K₂, aux_sym_10146, e2⟩ := un k₂ aux_sym_9620
  obtain ⟨X₁, aux_sym_10046, aux_sym_7858, -, aux_sym_10939⟩ := aux_sym_638 x₁ 4 (by norm_num) aux_sym_1492
  obtain ⟨X₂, aux_sym_4544, aux_sym_755, -, u4⟩ := aux_sym_638 x₂ 4 (by norm_num) aux_sym_4065
  obtain ⟨p, cp, rfl, aux_sym_10535⟩ := fr aux_sym_10046 aux_sym_10939
  obtain ⟨q, aux_sym_8218, rfl, aux_sym_8639⟩ := fr aux_sym_4544 u4
  rw [← hx, ← hz, ← e1, ← aux_sym_7858] at aux_sym_4257
  rw [← hx, ← hz, ← e2, ← aux_sym_755] at aux_sym_3922
  replace aux_sym_4257 : aux_sym_6 (C.x ^ 2 + K₁ * aux_decl_268 K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ aux_sym_6 (w ^ 14) := (aux_sym_4257.aux_sym_3087 h2).trans_eq h_step_20968
  replace aux_sym_3922 : aux_sym_6 (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * aux_decl_268 K (a 1))) ≤ aux_sym_6 (w ^ 14) := (aux_sym_3922.aux_sym_3087 h2).trans_eq h_step_20968
  obtain ⟨r, hr, -⟩ := (aux_sym_4323.pow 14).aux_sym_148 aux_sym_4257
  obtain ⟨s, hs, -⟩ := (aux_sym_4323.pow 14).aux_sym_148 aux_sym_3922
  obtain ⟨aux_sym_7014, aux_sym_619, al, f1, f2, d1, d2, d3, aux_sym_5663, aux_sym_6133, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421⟩ := C.aux_sym_6069 (a := b) (b := b') (s := s) aux_sym_1713
    (by linear_combination hb) (by linear_combination hb')
    (aux_sym_1713.aux_sym_9148 ((congrArg aux_sym_6 (by linear_combination -hb)).trans_lt v2))
    (aux_sym_1713.aux_sym_9148 ((congrArg aux_sym_6 (by linear_combination -hb')).trans_lt v3)) aux_sym_4323 aux_sym_1230 aux_sym_5558 cp aux_sym_8218 c1 aux_sym_10146 aux_sym_10535 aux_sym_8639 hr
    (by linear_combination hs)
  obtain ⟨aux_sym_2778, y2, -, -, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_lem_6149 C d1 d2 d3 aux_sym_5663 aux_sym_6133 g1 g2 aux_sym_8244 (aux_sym_1112.trans_lt hμ) (m1.trans_lt hμ) aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421
  refine aux_lem_19707 a hR.1.one aux_sym_2778 y2 al (congrArg Subtype.val aux_sym_7167) (congrArg Subtype.val aux_sym_4350)
    ((congrArg Subtype.val aux_sym_8244).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val aux_sym_725
  · rw [← hx, ← hz]; exact congrArg Subtype.val aux_sym_5151

end aux_sym_5167.AuxNs1900
