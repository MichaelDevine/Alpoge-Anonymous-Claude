module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518

namespace LogFinsetNs14

def aux_sym_55 (z : ℤ × ℤ) : ℕ := Nat.log 2 z.2.toNat

theorem log_le_lem_418 (n : ℤ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ Nat.log 2 n.toNat ≤ n ∧ (n : ℝ) ≤ 2 * 2 ^ Nat.log 2 n.toNat := by
  have h0 : n.toNat ≠ 0 := by omega
  have hc : (n : ℝ) = (n.toNat : ℝ) := by
    have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    rw [← this, Int.cast_natCast]
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n.toNat
  rw [pow_succ] at h2
  rw [hc]
  constructor
  · exact_mod_cast h1
  · have : n.toNat ≤ 2 * 2 ^ Nat.log 2 n.toNat := by omega
    exact_mod_cast this

def logDef_91 (C A δ : ℝ) : ℝ :=
  (|Real.log C| + max A 0 * Real.log 2 + max A 0 * (2 / δ)) / Real.log 2 + 1

theorem aux_le_lem_1843 (C A : ℝ) {δ : ℝ} (hδ : 0 < δ) : 1 ≤ logDef_91 C A δ := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold logDef_91
  have : 0 ≤ (|Real.log C| + max A 0 * Real.log 2 + max A 0 * (2 / δ)) / Real.log 2 := by
    positivity
  linarith

theorem aux_le_lem_5334 {C A δ N : ℝ} {j : ℕ} (hC : 0 < C) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hj : (2 : ℝ) ^ j ≤ C * (1 + N) ^ max A 0) :
    (j : ℝ) + 1 ≤ logDef_91 C A δ * N ^ (δ / 2) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_6804 : 0 < N := by linarith
  have ha : 0 ≤ max A 0 := le_max_right _ _
  have hP : 1 ≤ N ^ (δ / 2) := Real.one_le_rpow hN (by positivity)
  have h_step_33088 : Real.log N ≤ N ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div aux_sym_6804.le (by positivity)
  have h_step_23923 : Real.log (1 + N) ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) aux_sym_6804.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have h_step_316 : (j : ℝ) * Real.log 2 ≤ Real.log C + max A 0 * Real.log (1 + N) := by
    have h := Real.log_le_log (by positivity) hj
    rwa [Real.log_pow, Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h
  have hlc : Real.log C ≤ |Real.log C| := le_abs_self _
  have aux_sym_2075 : N ^ (δ / 2) / (δ / 2) = (2 / δ) * N ^ (δ / 2) := by field_simp
  have hm : max A 0 * Real.log (1 + N) ≤
      max A 0 * Real.log 2 + max A 0 * (2 / δ) * N ^ (δ / 2) := by
    have h3 : Real.log (1 + N) ≤ Real.log 2 + (2 / δ) * N ^ (δ / 2) := by
      rw [aux_sym_2075] at h_step_33088; linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 ha]
  unfold logDef_91
  set x := |Real.log C|
  set y := max A 0 * Real.log 2
  set w := max A 0 * (2 / δ)
  set P := N ^ (δ / 2)
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := by positivity
  rw [show ((x + y + w) / Real.log 2 + 1) * P = ((x + y + w) * P + Real.log 2 * P) / Real.log 2 by
    field_simp, le_div_iff₀ hL]
  nlinarith

end LogFinsetNs14

open LogFinsetNs14 in
theorem aux_sym_10739 : auxDef_237 := by
  intro f H S δ C A hH hδ hS hV hB
  refine ⟨H, δ / 2, |C| * logDef_91 C A δ, hH, by positivity, ?_⟩
  intro N hN T hT
  have hK := aux_le_lem_1843 C A hδ
  have aux_sym_6804 : 0 < N := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ logDef_91 C A δ := by linarith
    positivity
  have aux_sym_2202 : ∀ z ∈ T, 1 ≤ z.2 ∧ (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A := by
    intro z hz
    obtain ⟨h_step_3067, h_step_44395, -⟩ := hT z hz
    refine ⟨?_, hV z h_step_3067 h_step_44395⟩
    have h := hS _ h_step_3067
    simp only at h
    exact_mod_cast h
  have hC : 0 < C := by
    obtain ⟨h1, h2⟩ := aux_sym_2202 z₀ hz₀
    have hpos : 0 < (1 + |(val f z₀ : ℝ)|) ^ A := by positivity
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hpos.le
    have h_step_48525 : (1 : ℝ) ≤ z₀.2 := by exact_mod_cast h1
    linarith
  have aux_sym_10764 : ∀ z ∈ T, (z.2 : ℝ) ≤ C * (1 + N) ^ max A 0 := by
    intro z hz
    obtain ⟨-, h2⟩ := aux_sym_2202 z hz
    obtain ⟨-, -, hf⟩ := hT z hz
    have hb : 1 ≤ 1 + |(val f z : ℝ)| := by linarith [abs_nonneg (val f z : ℝ)]
    have e1 : (1 + |(val f z : ℝ)|) ^ A ≤ (1 + |(val f z : ℝ)|) ^ max A 0 :=
      Real.rpow_le_rpow_of_exponent_le hb (le_max_left _ _)
    have e2 : (1 + |(val f z : ℝ)|) ^ max A 0 ≤ (1 + N) ^ max A 0 :=
      Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)
    calc (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A := h2
      _ ≤ C * (1 + N) ^ max A 0 := mul_le_mul_of_nonneg_left (e1.trans e2) hC.le
  have hmaps : (T : Set (ℤ × ℤ)).MapsTo aux_sym_55
      (Finset.range ⌊logDef_91 C A δ * N ^ (δ / 2)⌋₊) := by
    intro z hz
    have hz' : z ∈ T := hz
    obtain ⟨h1, -⟩ := aux_sym_2202 z hz'
    have hj := (log_le_lem_418 z.2 h1).1
    have := aux_le_lem_5334 hC hN hδ (hj.trans (aux_sym_10764 z hz'))
    simp only [Finset.coe_range, Set.mem_Iio]
    have : aux_sym_55 z + 1 ≤ ⌊logDef_91 C A δ * N ^ (δ / 2)⌋₊ :=
      Nat.le_floor (by unfold aux_sym_55; push_cast; exact this)
    omega
  have hrange : ∀ j : ℕ, (({z ∈ T | aux_sym_55 z = j} : Finset (ℤ × ℤ)).card : ℝ) ≤ C * N ^ (1 - δ) := by
    intro j
    apply hB N (2 ^ j) hN (one_le_pow₀ (by norm_num))
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨h_step_36618, h_step_281⟩ := hz
    obtain ⟨h_step_3067, h_step_44395, hf⟩ := hT z h_step_36618
    obtain ⟨h1, -⟩ := aux_sym_2202 z h_step_36618
    have hb := log_le_lem_418 z.2 h1
    unfold aux_sym_55 at h_step_281
    rw [h_step_281] at hb
    exact ⟨h_step_3067, h_step_44395, hf, hb.1, hb.2⟩
  have hX : 0 ≤ logDef_91 C A δ * N ^ (δ / 2) := by
    have : 0 ≤ logDef_91 C A δ := by linarith
    positivity
  calc (T.card : ℝ)
      = ∑ j ∈ Finset.range ⌊logDef_91 C A δ * N ^ (δ / 2)⌋₊,
          (({z ∈ T | aux_sym_55 z = j} : Finset (ℤ × ℤ)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _j ∈ Finset.range ⌊logDef_91 C A δ * N ^ (δ / 2)⌋₊, C * N ^ (1 - δ) :=
        Finset.sum_le_sum fun j _ => hrange j
    _ = (⌊logDef_91 C A δ * N ^ (δ / 2)⌋₊ : ℝ) * (C * N ^ (1 - δ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (logDef_91 C A δ * N ^ (δ / 2)) * (C * N ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hX) (by positivity)
    _ = |C| * logDef_91 C A δ * N ^ (1 - δ / 2) := by
        rw [abs_of_pos hC, show (1 : ℝ) - δ / 2 = δ / 2 + (1 - δ) by ring, Real.rpow_add aux_sym_6804]
        ring

end aux_sym_5167.AuxNs288.AuxNs4518
