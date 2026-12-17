import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

private theorem le_of_number_field_lem_30 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_91 F := by
  unfold aux_sym_91; positivity

private theorem le_of_number_field_prime_lem_2 (hH : numberFieldPlaceDef_4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ aux_sym_10904 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (aux_sym_10904 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have hfl : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
  constructor
  · have h2 := Nat.pow_log_le_self q (Nat.one_le_iff_ne_zero.mp hfl)
    have h3 : ((q ^ aux_sym_10904 q x : ℕ) : ℝ) ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  · have h2 := Nat.lt_pow_succ_log_self hq.one_lt ⌊house (x : F)⌋₊
    have h3 : ((⌊house (x : F)⌋₊ : ℕ) : ℝ) + 1 ≤ ((q ^ (aux_sym_10904 q x + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    have h4 := Nat.lt_floor_add_one (house (x : F))
    linarith

private theorem log_le_lem_213 {F : Type} [Field F] [NumberField F] {y : 𝓞 F} {B : ℝ} {q m : ℕ} (hq : 1 ≤ q)
    (hB : 1 ≤ B) (h : house (y : F) ≤ B * (q : ℝ) ^ m) : aux_sym_2211 y - m * Real.log q ≤ Real.log B := by
  have hqm : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hq)
  have hmax : max 1 (house (y : F)) ≤ B * (q : ℝ) ^ m := max_le (by nlinarith) h
  have h2 := Real.log_le_log (lt_max_of_lt_left one_pos) hmax
  rw [Real.log_mul (by linarith) (by linarith), Real.log_pow] at h2
  simp only [aux_sym_5167.aux_sym_349.aux_sym_2211]
  linarith

private theorem aux_le_lem_10386 {Q' : ℕ} {x L J : ℝ} (hx : x ≤ L) (hL : Q' * L ≤ J) : Q' * x ≤ J :=
  (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hL

theorem aux_lem_4401 : numberFieldPlaceRingHomDef_5 := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c aux_sym_5952 hq h_step_5396 _ h_step_37700 hz h_step_43223 h_step_1963 j a ha
  set x := z (u j)
  set i := aux_sym_10904 q x
  have hx : x ≠ 0 := (h_step_43223 j).1
  have hk : (0 : ℝ) < auxDef_12700 k := by
    have : 0 < k := lt_of_lt_of_le hn hnk
    unfold auxDef_12700; push_cast; positivity
  have h_step_7959 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hr0 := le_of_number_field_lem_30 F
  have hB : (1 : ℝ) ≤ 3 + aux_sym_91 F := by linarith
  obtain ⟨h_step_42409, h_step_44443⟩ := le_of_number_field_prime_lem_2 hH hq hx
  rcases ha with rfl | rfl
  ·
    have hden : (auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () 2) : ℝ) = i + 1 := by
      show ((aux_sym_10904 q (z (u j)) + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_step_13495 : auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 2) * (auxDef_12700 k * J) = (1 / 4 + auxDef_6706 k) * J := by
      show (1 / 4 + auxDef_6706 k) / (auxDef_12700 k : ℝ) * (auxDef_12700 k * J) = _
      field_simp
    rw [hden, h_step_13495]
    constructor
    · have h1 : (i : ℝ) * Real.log q ≤ aux_sym_2211 x := by
        rw [← Real.log_pow]
        simp only [aux_sym_5167.aux_sym_349.aux_sym_2211]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) (h_step_42409.trans (le_max_right _ _))
      obtain ⟨hl, -, hτ⟩ := hz (u j)
      have : τ (u j) * J ≤ 1 / 4 * J := mul_le_mul_of_nonneg_right hτ aux_sym_5952.le
      nlinarith
    · refine aux_le_lem_10386 ?_ h_step_37700
      have hnum : auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () 2) =
          (q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x := rfl
      rw [hnum]
      have hcast : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_213 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x) 1).2.2.1
      rw [hw]
      calc w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F) ≤ aux_sym_91 F * w (x : F) := h_step_1963 j w
        _ ≤ aux_sym_91 F * house (x : F) := mul_le_mul_of_nonneg_left ((hH F x x).2.1 w) hr0
        _ ≤ aux_sym_91 F * (q : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left h_step_44443.le hr0
        _ ≤ (3 + aux_sym_91 F) * (q : ℝ) ^ (i + 1) := by
          have : (0 : ℝ) ≤ (q : ℝ) ^ (i + 1) := by positivity
          nlinarith
  ·
    have hden : (auxDef_12334 (s := s) n k q J τ z u (aux_sym_1981 j () 3) : ℝ) = aux_sym_6111 n k q J + 1 := by
      show ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) = _; push_cast; rfl
    have h_step_13495 : auxDef_10361 (s := s) n k τ u (aux_sym_1981 j () 3) * (auxDef_12700 k * J) = (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) * J := by
      show (1 / (aux_sym_6686 n k : ℝ) + 2 * auxDef_6706 k) / (auxDef_12700 k : ℝ) * (auxDef_12700 k * J) = _
      field_simp
    rw [hden, h_step_13495]
    constructor
    · have hr : (0 : ℝ) < aux_sym_6686 n k := by
        have : 0 < k := lt_of_lt_of_le hn hnk
        unfold aux_sym_6686; push_cast; positivity
      have hc := Nat.ceil_lt_add_one (div_nonneg aux_sym_5952.le (mul_pos hr h_step_7959).le)
      have h1 : (aux_sym_6111 n k q J : ℝ) * Real.log q < J / aux_sym_6686 n k + Real.log q := by
        have h2 := mul_lt_mul_of_pos_right hc h_step_7959
        have h3 : J / ((aux_sym_6686 n k : ℝ) * Real.log q) * Real.log q = J / aux_sym_6686 n k := by
          field_simp
        unfold aux_sym_6111; nlinarith
      have h4 : J / (aux_sym_6686 n k : ℝ) = 1 / aux_sym_6686 n k * J := by ring
      nlinarith
    · refine aux_le_lem_10386 ?_ h_step_37700
      have hnum : auxDef_10073 (s := s) n k q J z u c (aux_sym_1981 j () 3) = c j := rfl
      rw [hnum]
      have hcast : ((aux_sym_6111 n k q J : ℝ) + 1) = ((aux_sym_6111 n k q J + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      refine log_le_lem_213 hq.one_lt.le hB ?_
      obtain ⟨w, hw⟩ := (hH F (c j) 1).2.2.1
      rw [hw, ← w.norm_embedding_eq]
      set e := w.embedding
      have hU : 0 < ‖e (x : F)‖ := by
        rw [norm_pos_iff, map_ne_zero]
        exact_mod_cast hx
      have hbx : house (x : F) ≤ 3 * ‖e (x : F)‖ := (h_step_43223 j).2 e
      have hsx : ‖e ((((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F))‖ ≤ aux_sym_91 F * ‖e (x : F)‖ := by
        rw [w.norm_embedding_eq, w.norm_embedding_eq]; exact h_step_1963 j w
      have aux_sym_8526 : e ((c j : 𝓞 F) : F) * e (x : F) =
          (q : ℂ) ^ (aux_sym_6111 n k q J + i + 1) - e ((((q : 𝓞 F) ^ (aux_sym_6111 n k q J + i + 1) - c j * x : 𝓞 F) : F)) := by
        push_cast; simp only [map_sub, map_mul, map_pow, map_natCast]; ring
      have aux_sym_8200 : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤
          (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * (3 * ‖e (x : F)‖) + aux_sym_91 F * ‖e (x : F)‖ := by
        rw [← norm_mul, aux_sym_8526]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, Complex.norm_natCast]
        have hN : (q : ℝ) ^ (aux_sym_6111 n k q J + i + 1) = (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * (q : ℝ) ^ i := by ring
        have aux_sym_2439 : (0 : ℝ) ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) := by positivity
        have := mul_le_mul_of_nonneg_left (h_step_42409.trans hbx) aux_sym_2439
        rw [hN]
        linarith
      have hcU : ‖e ((c j : 𝓞 F) : F)‖ ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) * 3 + aux_sym_91 F := by
        have : ‖e ((c j : 𝓞 F) : F)‖ * ‖e (x : F)‖ ≤ ((q : ℝ) ^ (aux_sym_6111 n k q J + 1) * 3 + aux_sym_91 F) * ‖e (x : F)‖ := by
          nlinarith
        exact le_of_mul_le_mul_right this hU
      have aux_sym_1386 : (1 : ℝ) ≤ (q : ℝ) ^ (aux_sym_6111 n k q J + 1) := one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
      nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs5223
