module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

theorem aux_lem_15273 : auxDef_2070 := by
  intro F _ _ w a b x y hE hx hy hd
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : (3 * x ^ 2 + a) / 2 ≠ 0 := div_ne_zero hd h2
  have h_step_49571 : ∀ u v : F, w (u - v) ≤ w u + w v := fun u v => by
    simpa [sub_eq_add_neg] using w.add_le u (-v)
  refine ⟨fun μ hA hB hC => ?_, fun hna aux_sym_10106 ha hb hx1 hΔ => ?_⟩
  · have hμ : 0 ≤ μ := (w.nonneg _).trans hA
    have e1 : 3 * x = (3 * x ^ 2 + a) / 2 / y * (3 * x * y / ((3 * x ^ 2 + a) / 2)) := by
      field_simp
    have e2 : 3 * y = 3 * x * (y / x) := by field_simp
    have aux_sym_7858 : 3 * a = 2 * (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) - (3 * x) ^ 2 := by
      field_simp
      ring
    have aux_sym_755 : 27 * b = 3 * (3 * y) ^ 2 - (3 * x) ^ 3 - 3 * (3 * a) * (3 * x) := by
      linear_combination -27 * hE
    have aux_sym_3055 : w (3 * x) ≤ μ ^ 2 := by
      rw [e1, map_mul, show μ ^ 2 = μ * μ by ring]
      exact mul_le_mul hB hC (w.nonneg _) hμ
    have aux_sym_10634 : w (3 * y) ≤ μ ^ 3 := by
      rw [e2, map_mul, show μ ^ 3 = μ ^ 2 * μ by ring]
      exact mul_le_mul aux_sym_3055 hA (w.nonneg _) (by positivity)
    have aux_sym_8391 : w (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y)) ≤ μ ^ 4 := by
      rw [map_mul, map_mul, show μ ^ 4 = μ ^ 2 * μ * μ by ring]
      exact mul_le_mul (mul_le_mul aux_sym_3055 hA (w.nonneg _) (by positivity)) hB (w.nonneg _) (by positivity)
    have h_step_51389 : w ((3 * x) ^ 2) ≤ μ ^ 4 := by
      rw [map_pow, show μ ^ 4 = (μ ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) aux_sym_3055 2
    have h_step_18588 : w ((3 * x) ^ 3) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 2) ^ 3 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) aux_sym_3055 3
    have h_step_155 : w ((3 * y) ^ 2) ≤ μ ^ 6 := by
      rw [map_pow, show μ ^ 6 = (μ ^ 3) ^ 2 by ring]
      exact pow_le_pow_left₀ (w.nonneg _) aux_sym_10634 2
    have h_step_33827 : w (2 : F) ≤ 2 := by
      have := w.add_le (1 : F) 1
      rw [one_add_one_eq_two, map_one] at this
      linarith
    have h_step_35893 : w (3 : F) ≤ 3 := by
      have := w.add_le (2 : F) 1
      rw [show (2 : F) + 1 = 3 by norm_num, map_one] at this
      linarith
    have aux_sym_4203 : w (3 * a) ≤ 3 * μ ^ 4 := by
      rw [aux_sym_7858]
      refine (h_step_49571 _ _).trans ?_
      rw [map_mul]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
    have h_step_38656 : 0 ≤ μ ^ 4 := by positivity
    have h_step_55639 : 0 ≤ μ ^ 2 := by positivity
    refine ⟨⟨by push_cast; linarith, fun _ => aux_sym_3055⟩, ⟨by push_cast; exact aux_sym_4203, fun hna => ?_⟩, ⟨?_, fun hna => ?_⟩⟩
    · have aux_sym_2416 : w (2 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
      rw [aux_sym_7858, sub_eq_add_neg]
      refine (hna _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
      · rwa [map_neg_eq_map]
    · have aux_sym_9222 : w (3 * (3 * a) * (3 * x)) ≤ 3 * (3 * μ ^ 4) * μ ^ 2 := by
        rw [map_mul, map_mul]
        exact mul_le_mul (mul_le_mul h_step_35893 aux_sym_4203 (w.nonneg _) (by norm_num)) aux_sym_3055 (w.nonneg _) (by positivity)
      have t1 : w (3 * (3 * y) ^ 2) ≤ 3 * μ ^ 6 := by
        rw [map_mul]
        exact mul_le_mul h_step_35893 h_step_155 (w.nonneg _) (by norm_num)
      rw [aux_sym_755]
      push_cast
      have s1 := h_step_49571 (3 * (3 * y) ^ 2 - (3 * x) ^ 3) (3 * (3 * a) * (3 * x))
      have s2 := h_step_49571 (3 * (3 * y) ^ 2) ((3 * x) ^ 3)
      linarith
    · have aux_sym_9490 : w (3 : F) ≤ 1 := by
        exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 3)
      have h_step_4140 : w (3 * a) ≤ μ ^ 4 := by
        rw [aux_sym_7858, sub_eq_add_neg]
        have aux_sym_2416 : w (2 : F) ≤ 1 := by
          exact_mod_cast hna.apply_natCast_le_one (by simp) (by simp) (n := 2)
        refine (hna _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          nlinarith [w.nonneg (2 : F), w.nonneg (3 * x * (y / x) * ((3 * x ^ 2 + a) / 2 / y))]
        · rwa [map_neg_eq_map]
      have hneg : ∀ u v : F, w (u - v) ≤ max (w u) (w v) := fun u v => by
        rw [sub_eq_add_neg, ← map_neg_eq_map w v]
        exact hna _ _
      rw [aux_sym_755]
      refine (hneg _ _).trans (max_le ((hneg _ _).trans (max_le ?_ h_step_18588)) ?_)
      · rw [map_mul]
        nlinarith [w.nonneg (3 : F), w.nonneg ((3 * y) ^ 2)]
      · rw [map_mul, map_mul, show μ ^ 6 = μ ^ 4 * μ ^ 2 by ring]
        rw [mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (w.nonneg _) (w.nonneg _)) aux_sym_9490).trans
          (mul_le_mul h_step_4140 aux_sym_3055 (w.nonneg _) (by positivity))
  · have hn : ∀ n : ℕ, w (n : F) ≤ 1 := fun n => hna.apply_natCast_le_one (by simp) (by simp)
    have aux_sym_1264 : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u + v) ≤ 1 := fun u v hu aux_sym_6589 =>
      (hna u v).trans (max_le hu aux_sym_6589)
    have hsub : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u - v) ≤ 1 := fun u v hu aux_sym_6589 => by
      rw [sub_eq_add_neg]
      exact aux_sym_1264 _ _ hu (by rwa [map_neg_eq_map])
    have hmul : ∀ u v : F, w u ≤ 1 → w v ≤ 1 → w (u * v) ≤ 1 := fun u v hu aux_sym_6589 => by
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) hu).trans aux_sym_6589
    have aux_sym_5406 : ∀ (u : F) (k : ℕ), w u ≤ 1 → w (u ^ k) ≤ 1 := fun u k hu => by
      rw [map_pow]
      exact pow_le_one₀ (w.nonneg _) hu
    have aux_sym_1186 : w (3 : F) ≤ 1 := by exact_mod_cast hn 3
    have aux_sym_9071 : w (4 : F) ≤ 1 := by exact_mod_cast hn 4
    have aux_sym_6223 : w (6 : F) ≤ 1 := by exact_mod_cast hn 6
    have h_step_11793 : w (9 : F) ≤ 1 := by exact_mod_cast hn 9
    have h_step_22098 : w (18 : F) ≤ 1 := by exact_mod_cast hn 18
    have h_step_11616 : w (27 : F) ≤ 1 := by exact_mod_cast hn 27
    have aux_sym_2416 : w (2 : F) = 1 := by
      have h2' : w (2 : F) ≤ 1 := by exact_mod_cast hn 2
      have h23 : w (2 : F) * w 3 = 1 := by
        rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, aux_sym_10106]
      nlinarith [w.nonneg (2 : F), w.nonneg (3 : F)]
    have unit : ∀ u : F, w u < 1 → w (u + 1) = 1 := fun u hu => by
      have := IsNonarchimedean.add_eq_right_of_lt (f_neg := fun c => map_neg_eq_map w c)
        (h_lt := (show w u < w 1 by rwa [map_one])) (hna := hna)
      rwa [map_one] at this
    have hwy : w y ≤ 1 := by
      have h : w (y ^ 2) ≤ 1 := by
        rw [hE]
        exact aux_sym_1264 _ _ (aux_sym_1264 _ _ (aux_sym_5406 _ _ hx1) (hmul _ _ ha hx1)) hb
      rw [map_pow] at h
      nlinarith [w.nonneg y]
    have hwf : w (3 * x ^ 2 + a) ≤ 1 := aux_sym_1264 _ _ (hmul _ _ aux_sym_1186 (aux_sym_5406 _ _ hx1)) ha
    by_cases hy1 : w y = 1
    · refine Or.inl ⟨hy1, ?_⟩
      rcases hx1.lt_or_eq with hlt | heq
      · exact Or.inr (unit x hlt)
      · exact Or.inl heq
    · have hylt : w y < 1 := lt_of_le_of_ne hwy hy1
      have hf : w (3 * x ^ 2 + a) = 1 := by
        by_contra aux_sym_8036
        have hflt : w (3 * x ^ 2 + a) < 1 := lt_of_le_of_ne hwf aux_sym_8036
        have aux_sym_8526 : 4 * a ^ 3 + 27 * b ^ 2 =
            (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) * (3 * x ^ 2 + a) - (18 * a * x - 27 * b) * y ^ 2 := by
          linear_combination (18 * a * x - 27 * b) * hE
        have h_step_26348 : w (4 * a ^ 2 + 6 * a * x ^ 2 - 9 * b * x) ≤ 1 :=
          hsub _ _ (aux_sym_1264 _ _ (hmul _ _ aux_sym_9071 (aux_sym_5406 _ _ ha)) (hmul _ _ (hmul _ _ aux_sym_6223 ha) (aux_sym_5406 _ _ hx1)))
            (hmul _ _ (hmul _ _ h_step_11793 hb) hx1)
        have h_step_54230 : w (18 * a * x - 27 * b) ≤ 1 :=
          hsub _ _ (hmul _ _ (hmul _ _ h_step_22098 ha) hx1) (hmul _ _ h_step_11616 hb)
        have hy2 : w (y ^ 2) < 1 := by
          rw [map_pow]
          nlinarith [w.nonneg y]
        have hlt : w (4 * a ^ 3 + 27 * b ^ 2) < 1 := by
          rw [aux_sym_8526, sub_eq_add_neg]
          refine (hna _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_step_26348).trans_lt hflt
          · rw [map_neg_eq_map, map_mul]
            exact (mul_le_of_le_one_left (w.nonneg _) h_step_54230).trans_lt hy2
        linarith
      refine Or.inr ⟨?_, unit y hylt⟩
      rw [map_div₀, hf, aux_sym_2416, div_one]

end AuxNs3019.Integral
