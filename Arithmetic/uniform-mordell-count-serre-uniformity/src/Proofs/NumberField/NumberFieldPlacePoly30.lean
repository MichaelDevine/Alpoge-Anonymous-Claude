module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

def auxDef_9349 {R : Type} [Field R] (a x y : R) : Fin 5 → R :=
  ![x, y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def aux_sym_7507 {R : Type} [Field R] (a x y : R) : Fin 5 → R :=
  ![1 / x, (3 * x ^ 2 + a) / (2 * y ^ 2), 6 * x / (3 * x ^ 2 + a), 1 / (x + 1), (3 * x ^ 2 + a) / (2 * y * (y + 1))]

variable {F : Type} [Field F] [NumberField F] {a b x y : F}

private lemma aux_le_lem_2681 (w : AbsoluteValue F ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, w (y / x) ≤ w (y * aux_sym_7507 a x y e) ∧
      w ((3 * x ^ 2 + a) / 2 / y) ≤ w (y * aux_sym_7507 a x y e) ∧
      w (3 * x * y / ((3 * x ^ 2 + a) / 2)) ≤ w (y * aux_sym_7507 a x y e) := by
  have h0 : y * aux_sym_7507 a x y 0 = y / x := by simp [aux_sym_7507, div_eq_mul_inv]
  have h1 : y * aux_sym_7507 a x y 1 = (3 * x ^ 2 + a) / 2 / y := by
    simp only [aux_sym_7507, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  have h2 : y * aux_sym_7507 a x y 2 = 3 * x * y / ((3 * x ^ 2 + a) / 2) := by
    simp only [aux_sym_7507, Matrix.cons_val]
    field_simp
    ring
  obtain ⟨e, he⟩ : ∃ e, w (y * aux_sym_7507 a x y e) = max (w (y / x))
      (max (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2)))) := by
    rcases max_choice (w (y / x)) (max (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2))))
      with h | h
    · exact ⟨0, by rw [h0, h]⟩
    · rcases max_choice (w ((3 * x ^ 2 + a) / 2 / y)) (w (3 * x * y / ((3 * x ^ 2 + a) / 2))) with h' | h'
      · exact ⟨1, by rw [h1, h, h']⟩
      · exact ⟨2, by rw [h2, h, h']⟩
  exact ⟨e, he ▸ le_max_left _ _, he ▸ (le_max_left _ _).trans (le_max_right _ _),
    he ▸ (le_max_right _ _).trans (le_max_right _ _)⟩

private lemma le_of_place_lem_53 (w : FinitePlace F) : w (3 : F) ≤ 1 := by
  have h2 : w (2 : F) ≤ 1 := by
    rw [show (2 : F) = 1 + 1 by norm_num]
    exact (w.add_le 1 1).trans (by simp)
  rw [show (3 : F) = 2 + 1 by norm_num]
  exact (w.add_le 2 1).trans (by simp [h2])

theorem le_of_place_lem_99 (hloc : auxDef_2070) (v : InfinitePlace F)
    (h_step_25907 : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, ∀ i, v (![x ^ 6, a ^ 3, b ^ 2] i) ≤ v (y * aux_sym_7507 a x y e) ^ 12 := by
  obtain ⟨e, h1, h2, h3⟩ := aux_le_lem_2681 v.1 hx hy hdy
  obtain ⟨⟨hX, -⟩, ⟨hA, -⟩, ⟨hB, -⟩⟩ := (hloc F v.1 a b x y h_step_25907 hx hy hdy).1 _ h1 h2 h3
  refine ⟨e, fun i => ?_⟩
  simp only [← InfinitePlace.coe_apply] at hX hA hB
  set μ := v (y * aux_sym_7507 a x y e)
  have hμ : 0 ≤ μ := apply_nonneg _ _
  have h_step_44104 : v (3 : F) = 3 := by simpa using v.map_natCast 3
  have h_step_19903 : v (27 : F) = 27 := by simpa using v.map_natCast 27
  rw [map_mul, h_step_44104] at hX hA
  rw [map_mul, h_step_19903] at hB
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hX hA hB
  have hx0 := apply_nonneg v x
  have ha0 := apply_nonneg v a
  have aux_sym_989 := apply_nonneg v b
  fin_cases i
  · have h : v x ≤ μ ^ 2 := by nlinarith
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ hx0 h 6
  · have h : v a ≤ μ ^ 4 := by nlinarith
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ ha0 h 3
  · have h : v b ≤ μ ^ 6 := by nlinarith [pow_nonneg hμ 6]
    simpa [map_pow, ← pow_mul] using pow_le_pow_left₀ aux_sym_989 h 2

theorem le_of_place_lem_51 (hloc : auxDef_2070) (w : FinitePlace F)
    (h_step_25907 : y ^ 2 = x ^ 3 + a * x + b) (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, ∀ i, w 3 ^ 6 * w (![x ^ 6, a ^ 3, b ^ 2] i) ≤ w (y * aux_sym_7507 a x y e) ^ 12 := by
  obtain ⟨e, h1, h2, h3⟩ := aux_le_lem_2681 w.1 hx hy hdy
  have hna : IsNonarchimedean w.1 := fun s t => w.add_le s t
  obtain ⟨⟨-, hX⟩, ⟨-, hA⟩, ⟨-, hB⟩⟩ := (hloc F w.1 a b x y h_step_25907 hx hy hdy).1 _ h1 h2 h3
  replace hX : w 3 * w x ≤ w (y * aux_sym_7507 a x y e) ^ 2 := by
    simpa [← FinitePlace.coe_apply, map_mul] using hX hna
  replace hA : w 3 * w a ≤ w (y * aux_sym_7507 a x y e) ^ 4 := by
    simpa [← FinitePlace.coe_apply, map_mul] using hA hna
  replace hB : w 3 ^ 3 * w b ≤ w (y * aux_sym_7507 a x y e) ^ 6 := by
    have h_step_19903 : w (27 : F) = w 3 ^ 3 := by rw [← map_pow]; norm_num
    simpa [← FinitePlace.coe_apply, map_mul, h_step_19903] using hB hna
  refine ⟨e, fun i => ?_⟩
  set μ := w (y * aux_sym_7507 a x y e)
  have h_step_38790 := apply_nonneg w (3 : F)
  have h31 := le_of_place_lem_53 w
  fin_cases i
  · have := pow_le_pow_left₀ (mul_nonneg h_step_38790 (apply_nonneg w x)) hX 6
    simpa [map_pow, mul_pow, ← pow_mul] using this
  · have := pow_le_pow_left₀ (mul_nonneg h_step_38790 (apply_nonneg w a)) hA 3
    have h_step_32283 : w 3 ^ 3 ≤ 1 := pow_le_one₀ h_step_38790 h31
    have key : w 3 ^ 6 * w a ^ 3 ≤ (w 3 * w a) ^ 3 := by
      rw [mul_pow, show w 3 ^ 6 = w 3 ^ 3 * w 3 ^ 3 by ring, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) h_step_32283
    simpa [map_pow, ← pow_mul] using key.trans this
  · have := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_38790 3) (apply_nonneg w b)) hB 2
    simpa [map_pow, mul_pow, ← pow_mul] using this

theorem eq_of_place_lem_7 (hloc : auxDef_2070) (w : FinitePlace F) (aux_sym_10106 : w 6 = 1) (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hxw : w x ≤ 1) (hΔ : w (4 * a ^ 3 + 27 * b ^ 2) = 1) (h_step_25907 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) :
    ∃ e, w (auxDef_9349 a x y e) = 1 ∧ w (y * aux_sym_7507 a x y e) = 1 := by
  have hna : IsNonarchimedean w.1 := fun s t => w.add_le s t
  rcases (hloc F w.1 a b x y h_step_25907 hx hy hdy).2 hna aux_sym_10106 ha hb hxw hΔ with ⟨hy1, hx1 | hx1⟩ | ⟨aux_sym_1538, hy1⟩
  · change w y = 1 at hy1
    change w x = 1 at hx1
    refine ⟨0, by simpa [auxDef_9349] using hx1, ?_⟩
    simp [aux_sym_7507, map_mul, hx1, hy1]
  · change w y = 1 at hy1
    change w (x + 1) = 1 at hx1
    refine ⟨3, by simpa [auxDef_9349] using hx1, ?_⟩
    simp [aux_sym_7507, map_mul, hx1, hy1]
  · change w ((3 * x ^ 2 + a) / 2) = 1 at aux_sym_1538
    change w (y + 1) = 1 at hy1
    have h_step_20705 : y + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hy1
      exact zero_ne_one hy1
    refine ⟨4, by simpa [auxDef_9349] using hy1, ?_⟩
    have heq : y * aux_sym_7507 a x y 4 = (3 * x ^ 2 + a) / 2 / (y + 1) := by
      simp only [aux_sym_7507, Matrix.cons_val]
      field_simp
    rw [heq, map_div₀, aux_sym_1538, hy1, div_one]

end AuxNs3019.Integral
