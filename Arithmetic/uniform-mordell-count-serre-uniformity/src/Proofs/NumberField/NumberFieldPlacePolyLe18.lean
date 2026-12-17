module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255
private lemma le_of_place_lem_102 (w : FinitePlace ℚ) (z : ℤ) : w (z : ℚ) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun a b => FinitePlace.add_le w a b)

private lemma le_of_place_lem_75 (w : FinitePlace ℚ) {h_step_19028 h_step_24030 R : ℤ}
    (aux_sym_2075 : ∀ q : ℤ, q ∣ h_step_19028 → q ∣ h_step_24030 → q ∣ R) : w (R : ℚ) ≤ max (w (h_step_19028 : ℚ)) (w (h_step_24030 : ℚ)) := by
  obtain ⟨k, hk⟩ := aux_sym_2075 _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
  have hb : ((Int.gcd h_step_19028 h_step_24030 : ℤ) : ℚ) = h_step_19028 * h_step_19028.gcdA h_step_24030 + h_step_24030 * h_step_19028.gcdB h_step_24030 := by
    exact_mod_cast Int.gcd_eq_gcd_ab h_step_19028 h_step_24030
  calc w (R : ℚ) = w ((Int.gcd h_step_19028 h_step_24030 : ℤ) : ℚ) * w (k : ℚ) := by rw [hk, Int.cast_mul, map_mul]
    _ ≤ w ((Int.gcd h_step_19028 h_step_24030 : ℤ) : ℚ) * 1 :=
      mul_le_mul_of_nonneg_left (le_of_place_lem_102 w k) (apply_nonneg                 w _)
    _ = w ((h_step_19028 : ℚ) * h_step_19028.gcdA h_step_24030 + h_step_24030 * h_step_19028.gcdB h_step_24030) := by rw [mul_one, hb]
    _ ≤ max (w ((h_step_19028 : ℚ) * h_step_19028.gcdA h_step_24030)) (w ((h_step_24030 : ℚ) * h_step_19028.gcdB h_step_24030)) := FinitePlace.add_le w _ _
    _ ≤ max (w (h_step_19028 : ℚ)) (w (h_step_24030 : ℚ)) := by
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (apply_nonneg w _)           (le_of_place_lem_102 w _))
        (mul_le_of_le_one_right (apply_nonneg w _) (le_of_place_lem_102                 w _))

private lemma eq_of_place_lem_85 (w : FinitePlace ℚ) {a b : ℤ} (h : w ((a : ℚ) * b) = 1) :
    w (a : ℚ) = 1 ∧ w (b : ℚ) = 1 := by
  rw [map_mul] at h
  have ha := le_of_place_lem_102 w a
  have hb := le_of_place_lem_102 w b
  have ha0 := apply_nonneg w (a : ℚ)
  have aux_sym_989 := apply_nonneg w (b : ℚ)
  exact ⟨le_antisymm ha (by nlinarith), le_antisymm hb (by nlinarith)⟩

private lemma eq_of_place_lem_45 (w : FinitePlace ℚ) {a : ℤ} (h : w (a : ℚ) ≠ 1) : w ((a : ℚ) + 1) = 1 := by
  have hna : IsNonarchimedean (w : ℚ → ℝ) := fun u v => FinitePlace.add_le w u v
  have hlt : w (a : ℚ) < w 1 := by rw [map_one]; exact lt_of_le_of_ne (le_of_place_lem_102 w a) h
  rw [hna.add_eq_right_of_lt (map_neg_eq_map w) hlt, map_one]

private lemma of_place_lem_10 (w : FinitePlace ℚ) {x y h_step_19028 h_step_24030 c R : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_step_15736 : x * h_step_19028 + y * h_step_24030 = c) (aux_sym_2075 : ∀ q : ℤ, q ∣ h_step_19028 → q ∣ h_step_24030 → q ∣ R) :
    ∃ i : Fin 4, ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i ≠ 0 ∧
      (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      Real.log (w (R : ℚ)) ≤ Real.log (w (![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i)) := by
  suffices h : ∃ i : Fin 4, (w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] i : ℤ) : ℚ) = 1) ∧
      w (R : ℚ) ≤ w (![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i) by
    obtain ⟨i, hu, hle⟩ := h
    have h_step_38055 : 0 < w (R : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hR)
    exact ⟨i, FinitePlace.pos_iff.1 (h_step_38055.trans_le hle), hu, Real.log_le_log h_step_38055 hle⟩
  have hxw : 0 < w (x : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hx)
  have hyw : 0 < w (y : ℚ) := FinitePlace.pos_iff.2 (by exact_mod_cast hy)
  have hx1 := le_of_place_lem_102 w x
  have hy1 := le_of_place_lem_102 w y
  have hR1 := le_of_place_lem_102 w R
  by_cases hc : w (c : ℚ) = 1
  · have hsum : (c : ℚ) = x * h_step_19028 + y * h_step_24030 := by exact_mod_cast h_step_15736.symm
    have hle := FinitePlace.add_le w ((x : ℚ) * h_step_19028)   ((y : ℚ) * h_step_24030)
    rw [← hsum, hc] at hle
    have hX : w ((x : ℚ) * h_step_19028) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (le_of_place_lem_102                     w _))
    have hY : w ((y : ℚ) * h_step_24030) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hy1 (apply_nonneg  w _)).trans
        ((one_mul _).trans_le (le_of_place_lem_102                     w _))
    have aux_sym_3753 : w ((x : ℚ) * h_step_19028) = 1 ∨ w ((y : ℚ)  * h_step_24030) = 1 := by
      by_contra! h
      have := max_lt (lt_of_le_of_ne hX h.1) (lt_of_le_of_ne hY h.2)
      linarith
    rcases aux_sym_3753 with h | h
    · obtain ⟨hxu, h_step_34320⟩ := eq_of_place_lem_85                     w h
      by_cases h_step_241 : w (y : ℚ) = 1
      · refine ⟨1, fun _ => h_step_241, ?_⟩
        show w (R : ℚ) ≤ w (-(h_step_19028 : ℚ) / y)
        rw [neg_div, map_neg_eq_map, map_div₀, h_step_34320,    h_step_241, div_one]
        exact hR1
      · have hy' := eq_of_place_lem_45 w h_step_241
        refine ⟨3, fun _ => by simpa using hy', ?_⟩
        show w (R : ℚ) ≤ w (-(h_step_19028 : ℚ) / (y + 1))
        rw [neg_div, map_neg_eq_map, map_div₀, h_step_34320,    hy', div_one]
        exact hR1
    · obtain ⟨h_step_241, h_step_23270⟩ := eq_of_place_lem_85                 w h
      by_cases hxu : w (x : ℚ) = 1
      · refine ⟨0, fun _ => hxu, ?_⟩
        show w (R : ℚ) ≤ w ((h_step_24030 : ℚ) / x)
        rw [map_div₀, h_step_23270, hxu, div_one]
        exact hR1
      · have hx' := eq_of_place_lem_45 w hxu
        refine ⟨2, fun _ => by simpa using hx', ?_⟩
        show w (R : ℚ) ≤ w ((h_step_24030 : ℚ) / (x + 1))
        rw [map_div₀, h_step_23270, hx', div_one]
        exact hR1
  · have key := le_of_place_lem_75 w aux_sym_2075
    by_cases hxy : w (h_step_19028 : ℚ) ≤ w (h_step_24030 : ℚ)
    · refine ⟨0, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w ((h_step_24030 : ℚ) / x)
      rw [map_div₀]
      exact (key.trans (max_le hxy le_rfl)).trans (le_div_self (apply_nonneg w _) hxw hx1)
    · refine ⟨1, fun h => absurd h hc, ?_⟩
      show w (R : ℚ) ≤ w (-(h_step_19028 : ℚ) / y)
      rw [neg_div, map_neg_eq_map, map_div₀]
      exact (key.trans (max_le le_rfl (le_of_not_ge hxy))).trans (le_div_self (apply_nonneg w _) hyw hy1)

private lemma log_ne_zero_lem_4 {n : ℕ} (hn : 1 ≤ n) {x y h_step_19028 h_step_24030 : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h_step_31858 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)|) :
    ∃ i : Fin 4, ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i ≠ 0 ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B ≤
      Real.log |(((![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i : ℚ)) : ℝ)| := by
  have hxa : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  have hya : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy
  have h_step_42628 : |(x : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_left _ _
  have h_step_9341 : |(y : ℝ)| ≤ max |(x : ℝ)| |(y : ℝ)| := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := hxa.trans h_step_42628
  have aux_sym_7333 : (0 : ℝ) < max |(x : ℝ)| |(y : ℝ)| := zero_lt_one.trans_le hM1
  have h_step_41509 : (0 : ℝ) ≤ max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| := le_max_of_le_left (abs_nonneg _)
  have h_step_27561 : 0 < B * max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| := zero_lt_one.trans_le ((one_le_pow₀ hM1).trans h_step_31858)
  have hG : (0 : ℝ) < max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| := by
    rcases h_step_41509.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_step_27561; exact absurd h_step_27561 (lt_irrefl 0)
  have hB : 0 < B := by
    by_contra! h
    nlinarith
  have aux_sym_5417 : ((n : ℝ) - 1) * Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
      Real.log B + Real.log (max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)|) := by
    have h := Real.log_le_log (pow_pos aux_sym_7333 _) h_step_31858
    rw [Real.log_pow, Real.log_mul hB.ne' hG.ne', Nat.cast_sub hn, Nat.cast_one] at h
    exact h
  have main : ∀ t : ℝ, max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ t →
      ((n : ℝ) - 2) * Real.log (max |(x : ℝ)| |(y : ℝ)|) - Real.log B ≤ Real.log t := by
    intro t ht
    have h1 := Real.log_le_log (div_pos hG aux_sym_7333) ht
    rw [Real.log_div hG.ne' aux_sym_7333.ne'] at h1
    linarith
  by_cases h : |(h_step_19028 : ℝ)| ≤ |(h_step_24030 : ℝ)|
  · have hq : max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |(((h_step_24030 : ℚ) / x : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, max_eq_right h]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hxa) h_step_42628
    refine ⟨0, ?_, main _ hq⟩
    show (h_step_24030 : ℚ) / x ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG aux_sym_7333))
  · have hq : max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)| / max |(x : ℝ)| |(y : ℝ)| ≤ |((-(h_step_19028 : ℚ) / y : ℚ) : ℝ)| := by
      push_cast
      rw [abs_div, abs_neg, max_eq_left (le_of_not_ge h)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (zero_lt_one.trans_le hya) h_step_9341
    refine ⟨1, ?_, main _ hq⟩
    show -(h_step_19028 : ℚ) / y ≠ 0
    intro h0
    rw [h0, Rat.cast_zero, abs_zero] at hq
    exact absurd hq (not_le.2 (div_pos hG aux_sym_7333))

theorem place_log_ne_zero_lem {n : ℕ} (hn : 1 ≤ n) {x y h_step_19028 h_step_24030 c R : ℤ} {B : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hR : R ≠ 0) (h_step_15736 : x * h_step_19028 + y * h_step_24030 = c) (aux_sym_2075 : ∀ q : ℤ, q ∣ h_step_19028 → q ∣ h_step_24030 → q ∣ R)
    (h_step_31858 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ v, ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (a v) ≠ 0) ∧
      (∀ w, ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (b w) ≠ 0) ∧
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        aux_decl_767 (fun v => ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (a v))
          (fun w => ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (b w)) := by
  classical
  obtain ⟨i₀, h_step_2776, hi₀⟩ := log_ne_zero_lem_4 hn hx hy h_step_31858
  choose b hb using fun w : FinitePlace ℚ => of_place_lem_10 w hx hy hR h_step_15736 aux_sym_2075
  refine ⟨fun _ => i₀, b, fun _ => h_step_2776, fun w => (hb w).1, fun w hw => (hb w).2.1 hw, ?_⟩
  have h_step_32443 : (R : ℚ) ≠ 0 := by exact_mod_cast hR
  have h_step_33487 : ∑ᶠ w : FinitePlace ℚ, Real.log (w (R : ℚ)) = -Real.log |(R : ℝ)| := by
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 h_step_32443), FinitePlace.prod_eq_inv_abs_norm h_step_32443,
      Algebra.norm_self, MonoidHom.id_apply]
    push_cast
    rw [Real.log_inv]
  have hfin : -Real.log |(R : ℝ)| ≤ ∑ᶠ w : FinitePlace ℚ,
      Real.log (w (![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (b w))) := by
    rw [← h_step_33487]
    refine finsum_le_finsum ?_ ?_ fun w => (hb w).2.2
    · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h_step_32443) fun w hw => ?_
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      exact fun h => hw (by rw [h, Real.log_one])
    · have hS : ∀ i : Fin 4, (Function.support fun w : FinitePlace ℚ =>
          Real.log (w (![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i))).Finite := by
        intro i
        by_cases h0 : ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] i = 0
        · simp [h0]
        · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport h0) fun w hw => ?_
          simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
          exact fun h => hw (by rw [h, Real.log_one])
      exact (Set.finite_iUnion hS).subset fun w hw => Set.mem_iUnion.2 ⟨b w, hw⟩
  have h_step_5457 : (default : InfinitePlace ℚ).mult = 1 := by
    exact InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [aux_decl_767, Fintype.sum_unique, h_step_5457, Module.finrank_self, Nat.cast_one, one_mul, div_one,
    Rat.infinitePlace_apply]
  dsimp only
  rw [Rat.cast_abs]
  linarith

theorem place_log_le_lem_2 {n : ℕ} (hn : 1 ≤ n) {x y h_step_19028 h_step_24030 c R : ℤ} {B : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hR : R ≠ 0) (h_step_15736 : x * h_step_19028 + y * h_step_24030 = c) (aux_sym_2075 : ∀ q : ℤ, q ∣ h_step_19028 → q ∣ h_step_24030 → q ∣ R)
    (h_step_31858 : (max |x| |y| : ℝ) ^ (n - 1) ≤ B * max |(h_step_19028 : ℝ)| |(h_step_24030 : ℝ)|) :
    ∃ (a : InfinitePlace ℚ → Fin 4) (b : FinitePlace ℚ → Fin 4),
      (∀ w : FinitePlace ℚ, w (c : ℚ) = 1 → w ((![x, y, x + 1, y + 1] (b w) : ℤ) : ℚ) = 1) ∧
      ((n : ℝ) - 2) * Real.log (max |x| |y| : ℝ) - Real.log B - Real.log |(R : ℝ)| ≤
        aux_decl_767 (fun v => ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (a v))
          (fun w => ![(h_step_24030 : ℚ) / x, -h_step_19028 / y, h_step_24030 / (x + 1), -h_step_19028 / (y + 1)] (b w)) := by
  obtain ⟨a, b, -, -, h⟩ := place_log_ne_zero_lem hn hx hy hR h_step_15736 aux_sym_2075 h_step_31858
  exact ⟨a, b, h⟩
end AuxNs3019.Integral
