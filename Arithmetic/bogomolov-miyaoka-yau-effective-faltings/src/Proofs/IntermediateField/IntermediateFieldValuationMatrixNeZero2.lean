import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_9516

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_ne_zero_lem_83 (b : aux_sym_3292 L t) : ∃ u : Ω, u ≠ 0 ∧ aux_sym_6360 (b.1 u) = 1 := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · have ht : b.1 t ≠ 0 := by
      intro h1
      rw [h1] at h
      simp [aux_sym_6360] at h
    refine ⟨t⁻¹, inv_ne_zero ((Valuation.ne_zero_iff _).mp ht), ?_⟩
    · have e := aux_eq_lem_2543 (b.1 t) (-1)
      rw [← map_zpow₀, zpow_neg_one, h] at e
      rw [e]
      norm_num
  · refine ⟨t - algebraMap L Ω c, fun h0 => ?_, hc⟩
    rw [h0, map_zero] at hc
    simp [aux_sym_6360] at hc

theorem aux_eq_lem_9099 (hm : GaloisFinrankAlgHomStruct L t) (b : aux_sym_3292 L t) (c : Ω) : ∃ q : ℚ, aux_sym_6360 (b.1 c) = q := by
  obtain ⟨u, -, hu1⟩ := aux_ne_zero_lem_83 b
  obtain ⟨N, -, hN, -⟩ := hm.level ⟨⊥, inferInstance⟩ {c, u}
  obtain ⟨-, -, hint⟩ := hm.aux_sym_4795 N b
  obtain ⟨m, hm'⟩ := hint u (hN u (by simp))
  obtain ⟨n, hn⟩ := hint c (hN c (by simp))
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hm'
    rw [hu1] at hm'
    norm_num at hm'
  refine ⟨n / m, ?_⟩
  push_cast
  rw [hn, eq_div_iff hm0]
  calc (n : ℝ) * b.aux_sym_303 N * m = n * (m * b.aux_sym_303 N) := by ring
    _ = n := by rw [← hm', hu1, mul_one]

theorem aux_lem_18656 (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * q := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

end aux_sym_9516

theorem aux_sym_9516 : auxDef_3124 := by
  intro k hMul hV hG L Ω F _ _ _ _ _ _ t h X b S M hM
  have h_step_28319 : S.AuxNs4271 := k.connect L Ω F b.1 (k.aux_lem_516 h b) X S M (k.aux_sym_21 h X hM)
  have aux_sym_8282 := k.loc.coord L Ω F t h X b S M hM
  have hlen : ∀ β ∈ S.aux_decl_114, ∃ q : ℚ, 0 < q ∧ M.aux_sym_272 β = q := by
    intro β hβ
    obtain ⟨c, hc⟩ := ((k.aux_decl_222 h hM).fld_1013 (S.aux_sym_2786 β).1).2 (M.par β)
    obtain ⟨q, hq⟩ := aux_sym_9516.aux_eq_lem_9099 (k.aux_sym_5298 h) b c
    have hl : M.aux_sym_272 β = q := by rw [← hq, ← hc]; rfl
    refine ⟨q, ?_, hl⟩
    have := ((aux_sym_8282 β).2.2.2 hβ).1
    rw [hl] at this
    exact_mod_cast this
  choose! lq hlq using hlen
  set w : S.aux_sym_10325 → ℚ := fun β => 1 / lq β with hw
  have hw' : ∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β := by
    intro β hβ
    have hβ' : S.aux_sym_2786 β ∈ S.aux_decl_114 := S.aux_sym_1375.mpr hβ
    refine ⟨one_div_pos.mpr (hlq β hβ).1, ?_⟩
    have e : (lq (S.aux_sym_2786 β) : ℝ) = lq β := by
      rw [← (hlq _ hβ').2, ← (hlq _ hβ).2]
      exact ((aux_sym_8282 β).2.2.2 hβ).2
    have e' : lq (S.aux_sym_2786 β) = lq β := by exact_mod_cast e
    simp only [hw, e']
  have aux_sym_9800 : ∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ AuxStruct59 M G ∧
      aux_sym_2075 M G = 0 ∧ ∀ i, auxDef_3817 M G i = n * e i := by
    intro e he
    have aux_sym_7719 : ∑ i, (e i : ℚ) = 0 := by exact_mod_cast he
    obtain ⟨hh, h_step_28323⟩ := hG L S w (fun i => (e i : ℚ)) h_step_28319 hw' aux_sym_7719
    set r : S.aux_sym_10325 → ℚ := fun β => (hh (S.aux_sym_2786 β).1 - hh β.1) * w β with hr
    set n : ℕ := (∏ i, (hh i).den) * ∏ β ∈ S.aux_decl_114, (r β).den with hn
    have aux_sym_1930 : 0 < n := Nat.mul_pos (Finset.prod_pos fun i _ => (hh i).den_pos)
      (Finset.prod_pos fun β _ => (r β).den_pos)
    have hH : ∀ i, ∃ z : ℤ, (z : ℚ) = n * hh i := fun i =>
      aux_sym_9516.aux_lem_18656 _ (Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)
    choose H hH using hH
    have hK : ∀ β, ∃ z : ℤ, β ∈ S.aux_decl_114 → (z : ℚ) = n * r β := by
      intro β
      by_cases hβ : β ∈ S.aux_decl_114
      · obtain ⟨z, hz⟩ := aux_sym_9516.aux_lem_18656 (r β) (n := n)
          (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun β => (r β).den) hβ) _)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h' => absurd h' hβ⟩
    choose aux_sym_3214 hK using hK
    obtain ⟨u, hu0, hu1⟩ := aux_sym_9516.aux_ne_zero_lem_83 b
    have hs : ∀ i, aux_sym_6360 (b.1 (u ^ H i)) = H i := by
      intro i
      rw [map_zpow₀, aux_eq_lem_2543, hu1, mul_one]
    have aux_sym_8119 : ∀ β ∈ S.aux_decl_114, aux_sym_6360 (b.1 (u ^ H (S.aux_sym_2786 β).1)) - aux_sym_6360 (b.1 (u ^ H β.1)) =
        aux_sym_3214 β * M.aux_sym_272 β := by
      intro β hβ
      rw [hs, hs, (hlq β hβ).2]
      have h_step_17229 : lq β ≠ 0 := (hlq β hβ).1.ne'
      have key : ((H (S.aux_sym_2786 β).1 : ℚ) - H β.1) = (aux_sym_3214 β : ℚ) * lq β := by
        rw [hH, hH, hK β hβ]
        simp only [hr, hw]
        field_simp
      have := congrArg (fun q : ℚ => (q : ℝ)) key
      push_cast at this
      exact this
    obtain ⟨h_step_22899, h_step_2059, aux_sym_2965⟩ := hV L Ω F t h X b S M hM (fun i => u ^ H i) aux_sym_3214
      (fun β => (u ^ H β.1) • if β ∈ S.aux_decl_114 then M.par β ^ aux_sym_3214 β else 1)
      (fun i => zpow_ne_zero _ hu0) aux_sym_8119 (fun β => rfl)
    · refine ⟨n, _, aux_sym_1930, h_step_22899, h_step_2059, fun i => ?_⟩
      rw [(aux_sym_2965 i).2]
      have key : ((-∑ β ∈ S.aux_decl_114 with β.1 = i, aux_sym_3214 β : ℤ) : ℚ) =
          ((n * e i : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_congr rfl (fun β hβ => hK β (Finset.mem_filter.1 hβ).1), ← h_step_28323 i,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun β hβ => ?_
        simp only [hr]
        ring
      exact_mod_cast key
  refine ⟨aux_sym_9800, fun e c he aux_sym_8036 => ?_⟩
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i, e i ≠ 0 := by
    by_contra hc
    exact aux_sym_8036 (funext fun i => not_not.mp fun h' => hc ⟨i, h'⟩)
  have hpos : 0 < e i0 := lt_of_le_of_ne (he i0) (Ne.symm aux_sym_8999)
  set f : S.ι → ℤ := fun i => 1 - if i = i0 then (Fintype.card S.ι : ℤ) else 0 with hf
  have aux_sym_6822 : ∑ i, f i = 0 := by
    simp [hf, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  obtain ⟨n1, aux_sym_10825, hn1, aux_sym_4939, aux_sym_1538, hv1⟩ := aux_sym_9800 f aux_sym_6822
  have hm := ((hMul L Ω F t h X b S M hM).2 aux_sym_10825 aux_sym_4939).1 (c.toNat : ℤ)
  refine ⟨(c - c.toNat * (n1 * (1 - Fintype.card S.ι))).toNat, aux_sym_10825 ^ (c.toNat : ℤ), hm.1, ?_,
    fun n hn i => ?_⟩
  · rw [hm.2.1, aux_sym_1538, smul_zero]
  · rw [(hm.2.2 i).2.1, hv1 i]
    have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    have hc1 : (0 : ℤ) ≤ c.toNat := Int.natCast_nonneg _
    have h_step_14462 : (1 : ℤ) ≤ n1 := by exact_mod_cast hn1
    have aux_sym_5070 := he i
    have aux_sym_1930 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    by_cases hi : i = i0
    · have hfi : f i = 1 - Fintype.card S.ι := by simp [hf, hi]
      rw [hfi]
      have hn' : c - c.toNat * (n1 * (1 - Fintype.card S.ι)) ≤ (n : ℤ) :=
        le_trans (Int.self_le_toNat _) (by exact_mod_cast hn)
      have hp : 0 < e i := hi ▸ hpos
      have h1 : (n : ℤ) * 1 ≤ n * e i := mul_le_mul_of_nonneg_left (by omega) aux_sym_1930
      linarith
    · have hfi : f i = 1 := by simp [hf, hi]
      rw [hfi]
      have h1 : (0 : ℤ) ≤ n * e i := mul_nonneg aux_sym_1930 aux_sym_5070
      have h2 : (c.toNat : ℤ) * 1 ≤ c.toNat * n1 := mul_le_mul_of_nonneg_left h_step_14462 hc1
      linarith

end aux_sym_5167.AuxNs6225.AuxNs36
