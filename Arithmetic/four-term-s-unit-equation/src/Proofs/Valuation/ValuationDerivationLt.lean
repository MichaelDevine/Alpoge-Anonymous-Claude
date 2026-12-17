import Proofs.Valuation.ValuationDerivationLe

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem aux_lt_lem_347 [CharZero F] {c : Fin 4 → F} (aux_sym_8036 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_step_27897 : ∀ i j, i ≠ j → aux_sym_68 D c i j ≠ 0) (hR : aux_sym_4461.aux_sym_644 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_step_13601 : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (aux_sym_68 D c 0 1) < v (c i) * finsetDef_442 D v c) ∧
      v (c i) * v (aux_sym_68 D c 2 3) < v (c j) * finsetDef_442 D v c := by
  set E := finsetDef_442 D v c with h_step_41183
  set N := aux_sym_4 v c with h_step_50861
  have aux_sym_6589 : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (aux_sym_8036 k)
  have hle := aux_sym_4695 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 0)) (hle 0))
  have aux_sym_6804 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (h_step_27897 0 1 (by decide))))
    (aux_le_lem_10495 D v c 0 1))
  have h_step_7108 : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := aux_eq_lem_14625 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (aux_sym_68 D c 0 1) < v (c i) * E) ∧ v (c i) * v (aux_sym_68 D c 2 3) < v (c j) * E ∧
      v (aux_sym_68 D c 0 1) < E ∧ v (aux_sym_68 D c 2 3) < E := by
    unfold aux_sym_4461.aux_sym_644 at hR
    split_ifs at hR with hem
    · have h_step_51421 : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ aux_sym_6804).1 (by simpa [aux_sym_4461.aux_sym] using hem)
      have h_step_38127 : max (v (c 2)) (v (c 3)) = N := by
        rw [h_step_7108] at h_step_51421 ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at h_step_51421; exact absurd h_step_51421 (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) h_step_51421) zero_le (by norm_num)
      obtain ⟨p2, aux_sym_838⟩ := aux_eq_lem_1076 v hN h_step_38127 hbe
      have hp := hR.1
      simp only [aux_sym_4461.aux_sym_2030, aux_sym_4461.aux_sym, aux_sym_2, ← h_step_41183, ← h_step_50861] at hp
      have hp' : v (aux_sym_68 D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos aux_sym_6804 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have h_step_10881 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have h_step_31063 : v (aux_sym_68 D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ aux_sym_6804).2 h_step_51421.le))
      have h23 : N ^ 7 * v (aux_sym_68 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (aux_eq_lem_11890 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (aux_le_lem_10495 D v c _ _)
      have h_step_21241 : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_51421 zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, h_step_31063, ?_⟩
      · rw [hmi]
        calc v (c l) * v (aux_sym_68 D c 0 1) ≤ N * v (aux_sym_68 D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := aux_lt_lem_132 hN hp'
          _ = _ := h_step_10881
      · rw [hmi, h_step_13601, h_step_38127]
        apply aux_lt_lem_1285 (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (aux_sym_68 D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (aux_sym_68 D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := aux_le_lem_5526 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := h_step_21241
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply aux_lt_lem_1285 (a := N ^ 7)
        calc N ^ 7 * v (aux_sym_68 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_51421 zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have h_step_35356 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ aux_sym_6804).1 (not_lt.1 (by simpa [aux_sym_4461.aux_sym] using hem)))
      have hA := aux_eq_lem_14347 v c
      have h_step_2920 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [aux_sym_4461.aux_sym, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [aux_sym_648] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [aux_sym_4461.aux_sym_5, aux_sym_4461.aux_sym_246] at hnb
        exact (div_lt_one₀ (pow_pos aux_sym_6804 8)).1 hnb
      obtain ⟨p0, p1⟩ := aux_eq_lem_1076 v hN h_step_35356 hbe
      obtain ⟨p2, aux_sym_838⟩ := aux_eq_lem_1076 v hN h_step_2920 (by rw [e2]; exact hbe)
      simp only [aux_sym_6, aux_sym_2, ← h_step_41183, ← h_step_50861] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos aux_sym_6804 2)).1 hnn
      have h_step_35336 : v (aux_sym_68 D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have h_step_7347 : v (aux_sym_68 D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, h_step_35356]
      have hcj : v (c j) = N := by rw [h_step_13601, h_step_2920]
      have aux_sym_3246 : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, h_step_35336, h_step_7347⟩
      · rw [aux_sym_3246 l, hci]; exact aux_lt_lem_132 hN h_step_35336
      · rw [hci, hcj]; exact aux_lt_lem_132 hN h_step_7347
  exact ⟨U.1, U.2.1⟩

theorem aux_eq_lem_5075 (b : Fin 4 → F) (k l : Fin 4) :
    aux_sym_68 D (aux_sym_648 b) k l = aux_sym_68 D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem aux_eq_lem_16019 (b : Fin 4 → F) : finsetDef_442 D v (aux_sym_648 b) = finsetDef_442 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := aux_eq_lem_2391 D v (aux_sym_648 b)
    rw [← h, aux_eq_lem_5075]; exact aux_le_lem_10495 D v b _ _
  · obtain ⟨k, l, h⟩ := aux_eq_lem_2391 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := aux_le_lem_10495 D v (aux_sym_648 b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [aux_eq_lem_5075, e, e] at this

theorem aux_eq_zero_lem_1170 [CharZero F] {b : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D b) (side : Bool)
    (hR : aux_sym_4461.aux_sym_644 D v δ (aux_sym_4461.aux_sym_389 side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (aux_sym_68 D b i j) = finsetDef_442 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (aux_sym_68 D b 0 1) < max (v (b 0)) (v (b 1)) * finsetDef_442 D v b ∧
    max (v (b 0)) (v (b 1)) * v (aux_sym_68 D b 2 3) < max (v (b 2)) (v (b 3)) * finsetDef_442 D v b := by
  obtain ⟨e, aux_sym_8036, -, h_step_27897⟩ := s
  have aux_sym_8751 : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have aux_sym_1440 : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, aux_sym_8999, h_step_9154⟩ := aux_sym_8751
  obtain ⟨aux_sym_3336, hj0, h_step_6927⟩ := aux_sym_1440
  cases side
  · have hs : aux_sym_4461.aux_sym_389 false b = b := by simp [aux_sym_4461.aux_sym_389]
    rw [hs] at hR
    obtain ⟨aux_sym_4540, aux_sym_9513⟩ := aux_lt_lem_347 D v δ aux_sym_8036 e h_step_27897 hR aux_sym_8999 hj0 h_step_9154 h_step_6927
    refine ⟨fun i j hi hj hmi h_step_13601 => aux_eq_lem_11095 D v δ aux_sym_8036 e h_step_27897 hR hi hj hmi h_step_13601, ?_, ?_⟩
    · have := aux_sym_4540 aux_sym_3336; rwa [h_step_6927, h_step_9154] at this
    · rwa [h_step_9154, h_step_6927] at aux_sym_9513
  · have hs : aux_sym_4461.aux_sym_389 true b = aux_sym_648 b := by simp [aux_sym_4461.aux_sym_389]
    rw [hs] at hR
    have hne' : ∀ i, aux_sym_648 b i ≠ 0 := fun i => by fin_cases i <;> simp [aux_sym_648, aux_sym_8036]
    have e' : aux_sym_648 b 0 ^ 8 + aux_sym_648 b 3 ^ 8 = aux_sym_648 b 1 ^ 8 + aux_sym_648 b 2 ^ 8 := by
      simp [aux_sym_648]; linear_combination -e
    have h_step_29654 : ∀ i j, i ≠ j → aux_sym_68 D (aux_sym_648 b) i j ≠ 0 := fun i j hij => by
      rw [aux_eq_lem_5075]; apply h_step_27897
      fin_cases i <;> fin_cases j <;> simp_all
    have h_step_37854 : aux_sym_648 b 0 = b 2 := rfl
    have hA1 : aux_sym_648 b 1 = b 3 := rfl
    have hA2 : aux_sym_648 b 2 = b 0 := rfl
    have aux_sym_5044 : aux_sym_648 b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (aux_sym_68 D b i j) = finsetDef_442 D v b := by
      intro i j hi hj hmi h_step_13601
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → aux_sym_648 b i' = b j → aux_sym_648 b j' = b i →
          aux_sym_68 D (aux_sym_648 b) i' j' = -aux_sym_68 D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [aux_sym_68, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := aux_eq_lem_11095 D v δ hne' e' h_step_29654 hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [h_step_37854, hA1] using h_step_13601) (by simpa [hA2, aux_sym_5044] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, aux_eq_lem_16019] at h; exact h)
        | (have h := aux_eq_lem_11095 D v δ hne' e' h_step_29654 hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [h_step_37854, hA1] using h_step_13601) (by simpa [hA2, aux_sym_5044] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, aux_eq_lem_16019] at h; exact h)
        | (have h := aux_eq_lem_11095 D v δ hne' e' h_step_29654 hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [h_step_37854, hA1] using h_step_13601) (by simpa [hA2, aux_sym_5044] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, aux_eq_lem_16019] at h; exact h)
        | (have h := aux_eq_lem_11095 D v δ hne' e' h_step_29654 hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [h_step_37854, hA1] using h_step_13601) (by simpa [hA2, aux_sym_5044] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, aux_eq_lem_16019] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have h_step_20067 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (aux_sym_648 b i') = max (v (aux_sym_648 b 0)) (v (aux_sym_648 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_step_37854, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_step_37854, hA1] using h.symm⟩
      have h_step_20822 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (aux_sym_648 b j') = max (v (aux_sym_648 b 2)) (v (aux_sym_648 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, aux_sym_5044] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, aux_sym_5044] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_step_20067
      obtain ⟨j', hj', h2⟩ := h_step_20822
      have aux_sym_9513 := (aux_lt_lem_347 D v δ hne' e' h_step_29654 hR hi' hj' h1 h2).2
      rw [h1, h2, aux_eq_lem_16019, aux_eq_lem_5075] at aux_sym_9513
      simpa [h_step_37854, hA1, hA2, aux_sym_5044] using aux_sym_9513
    · have h_step_20067 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (aux_sym_648 b i') = max (v (aux_sym_648 b 0)) (v (aux_sym_648 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [h_step_37854, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [h_step_37854, hA1] using h.symm⟩
      have h_step_20822 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (aux_sym_648 b j') = max (v (aux_sym_648 b 2)) (v (aux_sym_648 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, aux_sym_5044] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, aux_sym_5044] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := h_step_20067
      obtain ⟨j', hj', h2⟩ := h_step_20822
      have aux_sym_4540 := (aux_lt_lem_347 D v δ hne' e' h_step_29654 hR hi' hj' h1 h2).1 j'
      rw [h1, h2, aux_eq_lem_16019, aux_eq_lem_5075] at aux_sym_4540
      simpa [h_step_37854, hA1, hA2, aux_sym_5044] using aux_sym_4540

end
end aux_sym_5167.AuxNs1900
