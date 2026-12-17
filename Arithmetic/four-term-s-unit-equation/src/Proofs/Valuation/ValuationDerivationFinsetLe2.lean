import Proofs.Valuation.ValuationDerivationFinsetEq3

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem le_of_valuation_derivation_lem_261 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : aux_sym_4461.aux_sym_9970 D b) (aux_sym_3145 : w (b 0) < w (b 1))
    (h_step_12017 : w (b 0) < w (b 3)) (aux_sym_5944 : aux_sym_4461.auxDef_71 D w δ b X) (hL : w 2 * aux_sym_4461.auxDef_189 D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := aux_sym_5944
  have aux_sym_3759 : 0 < aux_sym_4 w b := zero_lt_iff.2 (ne_zero_of_valuation_lem_36 w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ aux_sym_3145 zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : aux_sym_4461.aux_sym w b = w (b 1) / aux_sym_4 w b := by rw [aux_sym_4461.aux_sym, max_eq_right aux_sym_3145.le]
  have hnb : aux_sym_4461.aux_sym_5 w b = aux_sym_4461.aux_sym w b ^ 8 := by rw [aux_sym_4461.aux_sym_5, aux_sym_4461.aux_sym_246, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → aux_sym_4 w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := aux_eq_lem_4931 w b
    rw [← hk]
    fin_cases k
    exacts [aux_sym_3145.trans a1, a1, a2, a3]
  obtain ⟨rfl, aux_sym_1090⟩ : σ = false ∧ aux_sym_4461.aux_sym w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : aux_sym_4461.aux_sym_644 D w δ b := hR
      rw [aux_sym_4461.aux_sym_644, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : aux_sym_4461.aux_sym_644 D w δ (aux_sym_648 b) := hR
      by_cases z : aux_sym_4461.aux_sym w (aux_sym_648 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / aux_sym_4 w (aux_sym_648 b) < 1 := z
        rw [aux_eq_lem_14347, div_lt_one₀ aux_sym_3759, max_lt_iff] at z'
        have := aux_lt_lem_845 w (h_step_12017.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (aux_lt_lem_271 w this) z'.1 z'.2).false
      · rw [aux_sym_4461.aux_sym_644, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / aux_sym_4 w (aux_sym_648 (aux_sym_648 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / aux_sym_4 w (aux_sym_648 b) ^ 8 < 1 := hR'.2.1
        rw [aux_eq_lem_14347, aux_eq_lem_14347, max_eq_right aux_sym_3145.le] at a1
        rw [aux_eq_lem_14347, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : aux_sym_4461.aux_sym_2658 D w δ b = X ^ 2 := hz
  replace hn : aux_sym_4461.auxDef_5415 D w δ b ≤ w 2 * X := hn
  have aux_sym_8407 : w (b 1) < aux_sym_4 w b := by rwa [hem, div_lt_one₀ aux_sym_3759] at aux_sym_1090
  have aux_sym_2387 : max (w (b 2)) (w (b 3)) = aux_sym_4 w b := le_antisymm (max_le (aux_sym_4695 _ _ _) (aux_sym_4695 _ _ _))
    (le_of_not_gt fun z => (top aux_sym_8407 ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_1076 w aux_sym_3759.ne' aux_sym_2387 (by rw [e', hbe]; exact pow_lt_pow_left₀ aux_sym_8407 zero_le' (by norm_num))
  have M0 : 0 < aux_sym_4461.aux_sym w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) aux_sym_3759.ne')
  have aux_sym_5432 : 0 < aux_sym_2 D w b := zero_lt_iff.2 (ne_zero_of_valuation_lem_29 w s)
  have aux_sym_2720 : aux_sym_4461.auxDef_189 D w b = aux_sym_2 D w b / aux_sym_4461.aux_sym w b := by
    rw [aux_sym_4461.auxDef_189, aux_sym_43, aux_sym_2387, max_eq_right aux_sym_3145.le, min_eq_left aux_sym_8407.le, hem]
  have h23 : w (aux_sym_68 D b 2 3) / aux_sym_4 w b ^ 2 ≤ aux_sym_4461.aux_sym w b ^ 7 * aux_sym_2 D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * aux_sym_68 D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 aux_sym_3145.le) (l 1 le_rfl)
    rw [← aux_eq_lem_11305 D b s.eq, map_mul, map_pow, aux_sym_6691, ← le_div_iff₀' (pow_pos aux_sym_3759 7)] at this
    rw [hem, aux_sym_2, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (aux_sym_4 w b ^ 2),
      div_eq_mul_inv _ (aux_sym_4 w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : AuxNs3564.aux_sym_6 D w b = max (aux_sym_4461.aux_sym_2030 D w b) (w (aux_sym_68 D b 2 3) / aux_sym_4 w b ^ 2) := by
    rw [AuxNs3564.aux_sym_6, aux_sym_4461.aux_sym_2030, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := aux_lem_21605 K F D w δ b X h2 s aux_sym_1090
  have aux_sym_4648 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [aux_sym_4461.auxDef_5415, hz] at hn
  rw [aux_sym_4461.aux_sym_2658, aux_sym_4461.aux_sym_7, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' aux_sym_4648)] at hz
  rw [aux_sym_2720] at hL
  rw [aux_sym_5404, ← le_div_iff₀ (pow_pos aux_sym_3759 4), ← div_pow, ← hem]
  refine ⟨aux_sym_8407, ?_⟩
  generalize aux_sym_4461.aux_sym w b = M at *
  generalize aux_sym_2 D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 aux_sym_5432) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have aux_sym_10146 := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at aux_sym_10146
  have aux_sym_10046 := (p0 c1 aux_sym_10146.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have aux_sym_4544 : w (aux_sym_68 D b 2 3) / aux_sym_4 w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' aux_sym_1090 (by norm_num)))).trans_le c1
  have aux_sym_6327 : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt aux_sym_10046 aux_sym_4544)).elim
    · exact sq.1 z
  have aux_sym_6317 := hL.trans aux_sym_6327
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at aux_sym_6317
  exact le_of_mul_le_mul_right aux_sym_6317 (pow_pos aux_sym_5432 2)

end aux_sym_5167.AuxNs1900
