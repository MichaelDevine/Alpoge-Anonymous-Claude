import Proofs.LinearRecurrence.OneDefsCoeffProdExists

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138
namespace CombinatoricsGraphNs632
open Polynomial Arithmetic2.One

variable {L : Type} [Field L] [CharZero L]

theorem coeff_eq_zero_of_nat_deg_lem_8 {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ coeffAbsDef m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [coeffAbsDef, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem nat_deg_eq_lem_164 {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (derivDef_54 n g).Monic ∧ (derivDef_54 n g).natDegree = n := by
  have hle : (derivDef_54 n g).natDegree ≤ n := by
    unfold derivDef_54
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (derivDef_54 n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [derivDef_54, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem nat_deg_eq_lem_214 (n k : ℕ) (g : (PowerSeries L)[X]) :
    (coeffAbsDef_4 n k g).Monic ∧ (coeffAbsDef_4 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [coeffAbsDef_4, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_le_lem_158 {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ coeffAbsDef n (derivDef_54 n g) → s ∈ coeffAbsDef (n + 1) g) ∧
    (∀ k ≤ n, s ∈ coeffAbsDef n (coeffAbsDef_4 n k g) → s ∈ coeffAbsDef (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ coeffAbsDef (n + 1) g) := by
  simp only [coeffAbsDef, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem coeff_nat_deg_abs_eq_lem {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem coeff_le_lem_150 (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem witt_coeff_eq_of_poly_lem (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem deriv_coeff_mem_of_nat_deg_lem {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem coeff_eq_lem_28 {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * coeffDef_40 s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [coeffDef_40]
  · rw [coeffDef_40]
    field_simp

theorem abelian_heights_le_lem_6 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have h_step_hyp_410 : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_le_hyp_1674 : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_3242) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end CombinatoricsGraphNs632

open Polynomial Arithmetic2.One CombinatoricsGraphNs632 in
theorem combinatorics_graph_eq_lem_4270 : CombinatoricsGraphNs632 := by
  intro hCB h_ideal_hyp_70 h_eq_hyp_6846 h_ne_zero_hyp_828 h_le_hyp_1434 h_le_hyp_9956 L _ _ _ w d n hnd ih g hg IsPolyCoeffNatDegLePred6 hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with h_step_hyp_22732
  set c := 4 * (d : ℝ) * 4 ^ d * M with h_step_hyp_53444
  set B := c ^ n with h_step_hyp_21066
  have hM : 1 ≤ M := le_max_left _ _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have h_step_hyp_53612 : IsCoeffEqZeroPred10 w n (derivDef_54 n g) := by
    intro s hs
    exact hsym s (coeff_le_lem_158.1 hs)
  have h_le_hyp_7560 : ∀ k ≤ n, IsCoeffEqZeroPred10 w n (coeffAbsDef_4 n k g) := by
    intro k hk s hs
    exact hsym s (coeff_le_lem_158.2.1 k hk hs)
  have h_le_hyp_5558 : ∀ k ≤ n, w (coeffDef_40 (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (coeff_le_lem_158.2.2 k hk rfl)).2
  obtain ⟨h_eq_hyp_8532, h_le_hyp_4568⟩ := nat_deg_eq_lem_164 hg IsPolyCoeffNatDegLePred6
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    h_ideal_hyp_70 L g x hg (coeff_eq_zero_of_nat_deg_lem_8 hg IsPolyCoeffNatDegLePred6 fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, h_exp_le_hyp_16⟩ := h_le_hyp_1434 L w n g x hg IsPolyCoeffNatDegLePred6 (fun s hs => (hsym s hs).1) hx
  have h_log_le_hyp_998 : coeffDef_40 (0 : PowerSeries L) = 0 := by simp [coeffDef_40]
  have h_log_hyp_282 : coeffDef_40 (1 : PowerSeries L) = 0 := by simp [coeffDef_40]
  have h_step_hyp_15194 : w (coeffDef_40 a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [h_log_le_hyp_998, map_zero]
      linarith
    · exact ih _ h_eq_hyp_8532 h_le_hyp_4568 h_step_hyp_53612 a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (h_ideal_hyp_70 L _ a h_eq_hyp_8532 (coeff_eq_zero_of_nat_deg_lem_8 h_eq_hyp_8532 h_le_hyp_4568 fun s hs => (h_step_hyp_53612 s hs).1)
        (ha.resolve_left ha0) ha0)
  have h_eq_hyp_9468 : ∀ k < n + 1 + 1, w (coeffDef_40 ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, h_log_le_hyp_998, map_zero]
      linarith
    by_cases matrix_linear_eq_lem_14132 : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [coeff_le_lem_150]
        exact (h_le_hyp_5558 k matrix_linear_eq_lem_14132).trans hB
      · obtain ⟨prop_fld_2190, h_eq_hyp_7304⟩ := nat_deg_eq_lem_214 n k g
        exact ih _ prop_fld_2190 h_eq_hyp_7304 (h_le_hyp_7560 k matrix_linear_eq_lem_14132) _ (h_exp_le_hyp_16 ha0 k matrix_linear_eq_lem_14132) hz
    · obtain rfl : k = n + 1 := by omega
      rw [coeff_nat_deg_abs_eq_lem hg IsPolyCoeffNatDegLePred6, eval_one, h_log_hyp_282, map_zero]
      linarith
  rcases hy with hy0 | h_step_hyp_306
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (coeffDef_40 x) ≤ B := h_step_hyp_15194
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have coeff_ne_zero_of_val_lem : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply h_step_hyp_306
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← witt_coeff_eq_of_poly_lem, hx, map_zero]
  have h_step_hyp_47996 : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨val_fld_2938, h_eq_hyp_7670, hgd, h_cont_hyp_150, h_le_hyp_10348⟩ := h_ne_zero_hyp_828 L w _ _ _ hg0 coeff_ne_zero_of_val_lem h_step_hyp_47996
  have h_supp_le_hyp_2 : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans IsPolyCoeffNatDegLePred6.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at val_fld_2938 h_eq_hyp_7670 h_cont_hyp_150 h_le_hyp_10348 h_supp_le_hyp_2
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [h_le_hyp_10348 k, witt_coeff_eq_of_poly_lem, ← hasseDeriv_map, map_sub]
  obtain ⟨-, val_fld_6406⟩ := h_eq_hyp_6846 L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) h_step_hyp_306 hc0
  rw [IsPolyCoeffNatDegLePred6] at val_fld_6406
  simp only [hz] at val_fld_6406
  rw [← deriv_coeff_mem_of_nat_deg_lem h_supp_le_hyp_2] at val_fld_6406
  have h_finrank_ne_zero_hyp_2 : (derivative G).eval 1 ≠ 0 := by
    rw [h_eq_hyp_7670]
    exact mul_ne_zero (sub_ne_zero.2 coeff_ne_zero_of_val_lem.symm) hgd
  have h_eq_hyp_696 : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k h_supp_le_hyp_2 val_fld_2938 h_cont_hyp_150).1.trans ?_
    gcongr
    exact h_le_hyp_9956 L w (n + 1) d hnd
  have h_step_hyp_25694 : w (coeffDef_40 (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have h_mem_hyp_2902 : 0 < w ((derivative G).eval 1) := w.pos h_finrank_ne_zero_hyp_2
    have h1 : w ((derivative G).eval 1) * w (coeffDef_40 (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left val_fld_6406, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (h_eq_hyp_696 k) (h_eq_hyp_9468 k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) h_mem_hyp_2902
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * coeffDef_40 x =
      PowerSeries.coeff 0 a * coeffDef_40 a + PowerSeries.coeff 0 (x - a) * coeffDef_40 (x - a) := by
    rw [coeff_eq_lem_28 (Or.inr hxu), coeff_eq_lem_28 hau,
        coeff_eq_lem_28 (Or.inr h_step_hyp_306),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (coeffDef_40 x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 h_step_hyp_15194 (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx h_step_hyp_25694 (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (coeffDef_40 x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (abelian_heights_le_lem_6 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

private lemma core_arithmetic_le_lem_4066 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma core_arithmetic_le_of_prime_lem_32 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have h_step_hyp_22856 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at h_step_hyp_22856
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) h_step_hyp_22856
    push_cast at h
    exact h
  have h_lt_hyp_1826 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (core_arithmetic_le_lem_4066 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (core_arithmetic_le_lem_4066 hw _)) h_lt_hyp_1826
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma core_arithmetic_le_of_prime_lem_36 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := core_arithmetic_le_of_prime_lem_32 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (core_arithmetic_le_lem_4066 hw r.num).trans hden

private lemma core_arithmetic_dvd_of_prime_lem_12 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma core_arithmetic_dvd_of_prime_lem_26 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma core_arithmetic_dvd_of_prime_lem_2 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine core_arithmetic_dvd_of_prime_lem_12 hq he (core_arithmetic_dvd_of_prime_lem_26 hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma sum_lt_lem_146 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem core_arithmetic_eq_lem_8990 : PrimeSumStruct2 := by
  intro L _ _ w q N ρ j z matrixDetDef_42 e f hq hw hwq hρ hf h_step_hyp_21172 hG h_le_hyp_11138 matrix_linear_eq_lem_8390 heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with h_step_hyp_17858
  have coeff_ne_zero_of_val_lem : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_1260 : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have h_le_hyp_1794 : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := matrix_linear_eq_lem_8390 k₀ h_le_hyp_1794 h_ne_zero_hyp_1260
  have h_lt_hyp_2122 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (matrixDetDef_42 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * matrixDetDef_42 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [h_step_hyp_17858, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [h_step_hyp_21172, mul_zero, sub_zero] at hsum
  have h_eq_hyp_322 : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [h_eq_hyp_322, w.map_neg]
    refine sum_lt_lem_146 hw ⟨0, by simp⟩ t fun i hi => ?_
    have convexMeasureDef_912 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using h_lt_hyp_2122
    obtain ⟨coreArithmeticDef_1336, h_eq_hyp_7176, h_step_hyp_21936⟩ := matrix_linear_eq_lem_8390 i convexMeasureDef_912 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (matrixDetDef_42 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos h_step_hyp_21936) (h_le_hyp_11138 i convexMeasureDef_912)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases core_arithmetic_eq_lem_15176 : e i + i * f = μ
      · simpa [core_arithmetic_eq_lem_15176] using h_lt_hyp_2122
      have h_lt_hyp_772 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have h_step_hyp_4992 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun h_eq_hyp_9176 => core_arithmetic_eq_lem_15176 ?_
        rw [h_eq_hyp_7176, hv₀] at h_eq_hyp_9176
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff h_lt_hyp_772).mp h_eq_hyp_9176.le)
          ((Real.rpow_le_rpow_left_iff h_lt_hyp_772).mp h_eq_hyp_9176.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine core_arithmetic_le_of_prime_lem_36 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine core_arithmetic_dvd_of_prime_lem_12 hq (core_arithmetic_dvd_of_prime_lem_2 hq i coreArithmeticDef_1336 hf) ?_
        rw [Rat.neg_den]
        exact core_arithmetic_dvd_of_prime_lem_2 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact h_step_hyp_4992
        _ ≤ w G := h_le_hyp_11138 k₀ h_le_hyp_1794
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right h_lt_hyp_2122).mp hlt

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs138

end

end
