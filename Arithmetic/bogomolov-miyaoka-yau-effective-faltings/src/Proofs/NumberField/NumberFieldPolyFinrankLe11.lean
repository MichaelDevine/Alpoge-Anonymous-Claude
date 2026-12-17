import Proofs.NumberField.NumberFieldPlacePoly22

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs6255

open NumberField Height Module Polynomial
open aux_sym_279
open aux_sym_5167.aux_sym_7962.aux_sym_279

namespace AuxNs520

theorem aux_sym_2842 {x y S B₀ c e μ t : ℝ} (ht : 0 < t) (aux_sym_799 : t ≤ 1) (hc : c = 1 - t)
    (he : e = μ * t / 4) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + e) * (S + y) + B₀) (hyx : y ≤ c * x) :
    x - y ≤ (1 + 7 * μ / 12) * S + 2 * |B₀| := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hB : B₀ ≤ |B₀| := le_abs_self B₀
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  have h1 : c * x ≤ c * ((1 + e) * (S + y) + B₀) := mul_le_mul_of_nonneg_left hx hc0
  have h2 : c * (1 + e) ≤ 1 - 3 * t / 4 := by
    rw [hc, he]; nlinarith [mul_pos hμ0 ht, mul_nonneg (mul_nonneg hμ0.le ht.le) ht.le]
  have h3 : c * B₀ ≤ |B₀| := by
    calc c * B₀ ≤ c * |B₀| := mul_le_mul_of_nonneg_left hB hc0
      _ ≤ 1 * |B₀| := mul_le_mul_of_nonneg_right hc1 hB0
      _ = |B₀| := one_mul _
  have h_step_2653 : 0 ≤ S + y := by linarith
  have h4 : c * (1 + e) * (S + y) ≤ (1 - 3 * t / 4) * (S + y) :=
    mul_le_mul_of_nonneg_right h2 h_step_2653
  have h5 : y ≤ (1 - 3 * t / 4) * (S + y) + |B₀| := by nlinarith
  have aux_sym_10106 : 3 * t / 4 * y ≤ S + |B₀| := by nlinarith [mul_nonneg ht.le hS]
  have h7 : e * y ≤ μ / 3 * (S + |B₀|) := by
    have : e * y = μ / 3 * (3 * t / 4 * y) := by rw [he]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left aux_sym_10106 (by linarith)
  have h_step_21241 : e ≤ μ / 4 := by rw [he]; nlinarith
  have h_step_256 : e * S ≤ μ / 4 * S := mul_le_mul_of_nonneg_right h_step_21241 hS
  have h_step_42554 : μ / 3 * |B₀| ≤ |B₀| := by nlinarith
  nlinarith

end AuxNs520

theorem AuxNs520 : auxDef_11530 := by
  intro h_step_36879 hCB aux_sym_7773 hDiv d m r h_step_23904 hdm ε hε
  have h_step_56180 : 3 ≤ d := by
    by_contra h
    have h' : d - 2 = 0 := by omega
    rw [h'] at hdm
    simp at hdm
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have aux_sym_5488 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast h_step_56180
    linarith
  have h_step_53201 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (d : ℝ) < m * ((d : ℝ) - 2) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdm
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  set c : ℝ := (d : ℝ) / (m * ((d : ℝ) - 2)) with h_step_12036
  have hc1 : c < 1 := by rw [h_step_12036, div_lt_one (by positivity)]; exact hlt
  have hc0 : 0 ≤ c := by positivity
  set t : ℝ := 1 - c with h_step_26333
  have ht : 0 < t := by linarith
  have aux_sym_799 : t ≤ 1 := by linarith
  set μ : ℝ := min ε 1 with h_step_19596
  have hμ0 : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have h_step_44720 : μ ≤ ε := min_le_left _ _
  set e : ℝ := μ * t / 4 with h_step_49467
  have he : 0 < e := by positivity
  obtain ⟨B₀, hB₀⟩ := hDiv d r e he
  refine ⟨2 * |B₀|, ?_⟩
  intro F E _ _ _ _ _ hr f α hinj aux_sym_5060
  have hD := hB₀ F E hr f α hinj aux_sym_5060
  have hL := aux_sym_7773 F E d m f α h_step_56180 h_step_23904 hinj aux_sym_5060
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_step_56180 hinj
  have aux_sym_6142 : 0 ≤ aux_sym_2126 α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_step_36879.1 F {w | ¬placeMvpolyPolyDef m f w} {w | ¬placeMvpolyPolyDef m f w}).1
  have h_step_47409 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB0 : 0 ≤ |B₀| := abs_nonneg B₀
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + ε) *
        (primeSum_2 {w | ¬placeMvpolyPolyDef m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with h_step_51294
    set S : ℝ := primeSum_2 {w | ¬placeMvpolyPolyDef m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_step_25761
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ aux_sym_2126 α / m / n := by positivity
    have hx : diffHeight_2 α / n ≤ (1 + e) * (S + aux_sym_2126 α / m / n) + B₀ := by
      have : primeSum_2 {w | ¬AuxNs6688 f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + aux_sym_2126 α / m / n := by rw [h_step_25761]; linarith
      have := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + e)
      linarith
    have hyx : aux_sym_2126 α / m / n ≤ c * (diffHeight_2 α / n) := by
      have h1 : aux_sym_2126 α ≤ d * diffHeight_2 α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ aux_sym_5488]; linarith
      have h2 : aux_sym_2126 α / m / n ≤ d * diffHeight_2 α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_step_53201.le) hn.le
      calc aux_sym_2126 α / m / n ≤ d * diffHeight_2 α / ((d : ℝ) - 2) / m / n := h2
        _ = c * (diffHeight_2 α / n) := by
          rw [h_step_12036]; field_simp
    have key := AuxNs520.aux_sym_2842 ht aux_sym_799 (by rw [h_step_26333]; ring) h_step_49467 hμ0 hμ1 hy hS
      hx hyx
    have hfin : (1 + 7 * μ / 12) * S ≤ (1 + ε) * S :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    rw [sub_div]
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs6255
