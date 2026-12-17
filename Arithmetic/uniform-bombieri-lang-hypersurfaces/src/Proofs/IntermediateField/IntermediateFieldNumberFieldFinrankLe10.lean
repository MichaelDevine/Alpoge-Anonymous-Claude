import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F

open aux_sym_8266

namespace IntermediateFieldNumberFieldNs21

theorem le_of_log_lem_23 (n c κ k X d h : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hk : 2 ≤ k) (hX : 1 ≤ X)
    (aux_sym_6653 : 0 ≤ d) (hd : d ≤ k) (aux_sym_8602 : 0 ≤ h) (hh : h ≤ X * Real.log (6 * n))
    (hIE : n ≤ c * (d * (1 + h)) ^ κ) :
    n ≤ 6 * c ^ 2 * (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
  have hy : (6 : ℝ) ≤ 6 * n := by linarith
  have hy0 : (0 : ℝ) ≤ 6 * n := by linarith
  have h_step_28299 : 1 ≤ Real.log (6 * n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hε : (0 : ℝ) < 1 / (2 * κ) := by positivity
  have h_step_11388 : Real.log (6 * n) ≤ 2 * κ * (6 * n) ^ (1 / (2 * κ)) := by
    have := Real.log_le_rpow_div hy0 hε
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  set r : ℝ := (6 * n) ^ (1 / (2 * κ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hy0 _
  have h1 : d * (1 + h) ≤ (4 * κ * k * X) * r := by
    have a1 : 1 + h ≤ 2 * (X * Real.log (6 * n)) := by nlinarith
    have a2 : 2 * (X * Real.log (6 * n)) ≤ 2 * (X * (2 * κ * r)) := by
      have := mul_le_mul_of_nonneg_left h_step_11388 (by linarith : (0 : ℝ) ≤ X)
      linarith
    have a3 : 0 ≤ 2 * (X * (2 * κ * r)) := by positivity
    calc d * (1 + h) ≤ k * (2 * (X * (2 * κ * r))) :=
          mul_le_mul hd (a1.trans a2) (by linarith) (by linarith)
      _ = (4 * κ * k * X) * r := by ring
  have aux_sym_989 : 0 ≤ 4 * κ * k * X := by positivity
  have h2 : n ≤ c * ((4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ)) := by
    have e1 : ((4 * κ * k * X) * r) ^ κ = (4 * κ * k * X) ^ κ * (6 * n) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow aux_sym_989 hr0, hr, ← Real.rpow_mul hy0]
      congr 2
      field_simp
    rw [← e1]
    refine hIE.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact Real.rpow_le_rpow (by positivity) h1 (by linarith)
  set P : ℝ := (4 * κ * k * X) ^ κ with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg aux_sym_989 _
  set s : ℝ := (6 * n) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy0 _
  have aux_sym_4074 : s ^ 2 = 6 * n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  have h3 : n ^ 2 ≤ (c * (P * s)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h4 : n * n ≤ (6 * c ^ 2 * P ^ 2) * n := by
    calc n * n = n ^ 2 := by ring
      _ ≤ (c * (P * s)) ^ 2 := h3
      _ = c ^ 2 * P ^ 2 * s ^ 2 := by ring
      _ = (6 * c ^ 2 * P ^ 2) * n := by rw [aux_sym_4074]; ring
  have h5 : n ≤ 6 * c ^ 2 * P ^ 2 := le_of_mul_le_mul_right h4 (by linarith)
  have aux_sym_10106 : P ^ 2 = (4 * κ * k * X) ^ (2 * κ) := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_989]; congr 1; push_cast; ring
  have h7 : (4 * κ * k * X) ^ (2 * κ) ≤ (2 * κ * (X * k ^ 2)) ^ (2 * κ) := by
    refine Real.rpow_le_rpow aux_sym_989 ?_ (by linarith)
    have : 0 ≤ 2 * κ * X * k := by positivity
    nlinarith
  calc n ≤ 6 * c ^ 2 * P ^ 2 := h5
    _ ≤ _ := by rw [aux_sym_10106]; exact mul_le_mul_of_nonneg_left h7 (by positivity)

theorem aux_le_lem_7207 {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ aux_decl_372 t := by
  unfold aux_decl_372 NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) := IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem aux_le_lem_8868 {A : ℝ} (hA : 1 ≤ A) (B d : ℕ) : (d : ℝ) ≤ (aux_sym_2312 A B d : ℝ) := by
  unfold aux_sym_2312
  refine le_trans ?_ (Nat.le_ceil _)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_10106 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : 6 * (d : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := le_self_pow₀ aux_sym_10106 (by omega)
  nlinarith

end IntermediateFieldNumberFieldNs21

open IntermediateFieldNumberFieldNs21 in
theorem aux_lem_33473 : aux_sym_8266.F.aux_sym_4995 := by
  intro h0 A B c κ hA hU hc hκ hIE K _ _ W _ N h_step_35176 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h_step_34334 : (1024 : ℝ) ≤ (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast aux_le_lem_10062 hA B hd
  have hdk := aux_le_lem_8868 hA B (Module.finrank ℚ K)
  have h_step_15621 := hIE K W N h_step_35176 hS
  have h_step_44196 := h0 A B hA hU K W N hS
  generalize aux_sym_5336 = e at h_step_44196 ⊢
  set k : ℝ := (aux_sym_2312 A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have aux_sym_5406 : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [aux_sym_5406]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases h_step_44196 with h1 | h2
  · have h_step_48525 : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have aux_sym_5944 : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have aux_sym_9222 : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans aux_sym_9222
    have aux_sym_1266 : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans aux_sym_5944
    have hZ2 := Real.self_le_rpow_of_one_le aux_sym_1266 (by linarith : (1 : ℝ) ≤ 2 * κ)
    have aux_sym_514 : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have aux_sym_8602 : 0 ≤ aux_decl_372 W.j := aux_le_lem_7207 _
    exact le_of_log_lem_23 N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk aux_sym_8602 h2 h_step_15621


end aux_sym_8266.F
