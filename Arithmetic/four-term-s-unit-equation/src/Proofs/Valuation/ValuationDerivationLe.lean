import Proofs.Valuation.ValuationDerivationFinsetEq4

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_le_lem_9157 {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem aux_lt_lem_132 {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem aux_le_lem_5526 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem aux_eq_lem_14625 (c : Fin 4 → F) : aux_sym_4 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := aux_eq_lem_4931 v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (aux_sym_4695 v c 0) (aux_sym_4695 v c 1)) (max_le (aux_sym_4695 v c 2) (aux_sym_4695 v c 3))

theorem aux_le_lem_9936 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem aux_le_lem_1414 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact aux_le_lem_9936 v h hx

theorem aux_lt_lem_1285 {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (aux_le_lem_5526 h'))

theorem aux_eq_lem_11095 [CharZero F] {c : Fin 4 → F} (aux_sym_8036 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h_step_27897 : ∀ i j, i ≠ j → aux_sym_68 D c i j ≠ 0) (hR : aux_sym_4461.aux_sym_644 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (h_step_13601 : v (c j) = max (v (c 2)) (v (c 3))) :
    v (aux_sym_68 D c i j) = finsetDef_442 D v c := by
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
  obtain ⟨aux_sym_4540, aux_sym_9513, h_step_35336, h_step_7347⟩ := U
  have aux_sym_4735 : ∀ k l, v (aux_sym_68 D c k l) ≤ E := fun k l => aux_le_lem_10495 D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [h_step_13601]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (aux_sym_68 D c k l) = E → v (aux_sym_68 D c i l) = E := by
    intro k l hk aux_sym_8910
    by_cases hki' : k = i
    · rw [← hki']; exact aux_sym_8910
    have hp : v (aux_sym_68 D c k i) = v (aux_sym_68 D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact aux_eq_lem_12672 D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * aux_sym_68 D c i l + c l * aux_sym_68 D c k i) := by
      rw [← aux_eq_lem_13274 D c k l i, map_mul, aux_sym_8910]
    have h2 : v (c l * aux_sym_68 D c k i) < v (c i) * E := by rw [map_mul, hp]; exact aux_sym_4540 l
    have h3 := aux_le_lem_9936 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (aux_sym_68 D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (aux_sym_4735 _ _) (aux_le_lem_9157 (aux_sym_6589 i) h4)
  have aux_sym_7370 : ∀ l, (l = 2 ∨ l = 3) → v (aux_sym_68 D c i l) = E → v (aux_sym_68 D c i j) = E := by
    intro l hl aux_sym_5033
    by_cases h_step_23383 : l = j
    · rw [← h_step_23383]; exact aux_sym_5033
    have hp : v (aux_sym_68 D c j l) = v (aux_sym_68 D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl h_step_23383
      · exact aux_eq_lem_12672 D v c 3 2
      · rfl
      · exact absurd rfl h_step_23383
    have h1 : v (c j) * E ≤ v (c i * aux_sym_68 D c j l + c l * aux_sym_68 D c i j) := by
      rw [← aux_eq_lem_13274 D c i l j, map_mul, aux_sym_5033]
    have h2 : v (c i * aux_sym_68 D c j l) < v (c j) * E := by rw [map_mul, hp]; exact aux_sym_9513
    have h3 := aux_le_lem_1414 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (aux_sym_68 D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (aux_sym_4735 _ _) (aux_le_lem_9157 (aux_sym_6589 j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (aux_sym_68 D c k l) = E → v (aux_sym_68 D c i j) = E :=
    fun k l hk hl h => aux_sym_7370 l hl (S1 k l hk h)
  have hdiag : ∀ k, v (aux_sym_68 D c k k) = 0 := fun k => by simp [aux_sym_68]
  obtain ⟨k, l, aux_sym_8910⟩ := aux_eq_lem_2391 D v c
  have h_step_54209 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have h_step_2231 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases h_step_54209 with rfl | rfl | rfl | rfl <;> rcases h_step_2231 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (aux_sym_8910.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) aux_sym_8910
    | exact key _ _ (by decide) (by decide) ((aux_eq_lem_12672 D v c _ _).symm.trans aux_sym_8910)
    | exact absurd aux_sym_8910 (ne_of_lt h_step_35336)
    | exact absurd aux_sym_8910 (ne_of_lt h_step_7347)
    | exact absurd ((aux_eq_lem_12672 D v c _ _).symm.trans aux_sym_8910) (ne_of_lt h_step_35336)
    | exact absurd ((aux_eq_lem_12672 D v c _ _).symm.trans aux_sym_8910) (ne_of_lt h_step_7347)

end
end aux_sym_5167.AuxNs1900
