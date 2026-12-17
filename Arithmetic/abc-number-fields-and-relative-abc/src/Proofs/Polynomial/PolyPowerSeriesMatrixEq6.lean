import Proofs.NumberField.NumberFieldPolyPowerSeries3

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial aux_sym_5167.One

namespace AuxNs2158

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem poly_eq_lem_153 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (polyDef_59 n g).Monic ∧ (polyDef_59 n g).natDegree = n := by
  have hc : ∀ m, (polyDef_59 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [polyDef_59, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (polyDef_59 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (polyDef_59 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have aux_sym_8921 : (polyDef_59 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, aux_sym_8921, hn], aux_sym_8921⟩

theorem poly_eq_lem_203 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (polyAevalDef_10 n k g).Monic ∧ (polyAevalDef_10 n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [polyAevalDef_10, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_of_poly_lem_10 {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ aux_decl_197 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [aux_decl_197, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_of_poly_lem_31 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ aux_decl_197 n (polyDef_59 n g)) :
    s ∈ aux_decl_197 (n + 1) g := by
  simp only [aux_decl_197, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_of_poly_lem_18 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ aux_decl_197 n (polyAevalDef_10 n k g)) : s ∈ aux_decl_197 (n + 1) g := by
  simp only [aux_decl_197, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem power_series_coeff_eq_zero_of_poly_lem [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ aux_decl_197 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_of_poly_lem_10 P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_eq_lem_142 {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * coeffDef_21 s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [coeffDef_21]
    field_simp

theorem power_series_coeff_lem_4 (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem finset_coeff_eq_of_poly_lem_7 (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem sum_le_of_finset_lem_107 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem aux_eq_lem_15632 (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h_step_23904 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_step_23904
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end AuxNs2158

theorem aux_lem_31001 : AuxNs2158 := by
  intro hCB h_step_23503 h_step_39332 h_step_23429 h_step_5293 L _ _ _ w d n hnd hna aux_sym_7270 hB g hg aux_sym_8921 hS x hx hx0
  have h_step_23904 := AuxNs2158.poly_eq_lem_153 hg aux_sym_8921
  have h_step_37453 : powerSeriesCoeffDef_9 w n (polyDef_59 n g) :=
    fun s hs => hS s (AuxNs2158.mem_of_poly_lem_31 hs)
  have hunit : ∀ s ∈ aux_decl_197 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := aux_sym_8921 ▸ hg.coeff_natDegree
  have h_step_3291 : PowerSeries.coeff 0 x ≠ 0 :=
    h_step_23503 L g x hg (AuxNs2158.power_series_coeff_eq_zero_of_poly_lem hg aux_sym_8921 hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, h_step_42453, hc, h_step_8070⟩ := h_step_5293 L w n g x hg aux_sym_8921 hunit hx
  have h_step_6138 : w (coeffDef_21 a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, coeffDef_21]
    · exact hB _ h_step_23904.1 h_step_23904.2 h_step_37453 a (ha.resolve_left ha0) ha0
  have aux_sym_4153 : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * coeffDef_21 a := by
    refine AuxNs2158.coeff_eq_lem_142 fun h0 => ?_
    by_contra ha0
    exact h_step_23503 L _ a h_step_23904.1 (AuxNs2158.power_series_coeff_eq_zero_of_poly_lem h_step_23904.1 h_step_23904.2 fun s hs => (h_step_37453 s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy h_step_42453
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_step_6138
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (coeffDef_21 ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases aux_sym_11025 : k = n + 1
    · subst aux_sym_11025
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [coeffDef_21]
    have hk' : k ≤ n := by omega
    by_cases h_step_54076 : (hasseDeriv k g).eval a = 0
    · rw [h_step_54076]
      simp [coeffDef_21]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (AuxNs2158.coeff_mem_of_poly_lem_10 g (by omega))).2
    · have aux_sym_7610 := AuxNs2158.poly_eq_lem_203 n k g
      exact hB _ aux_sym_7610.1 aux_sym_7610.2 (fun s hs => hS s (AuxNs2158.mem_of_poly_lem_18 hk' hs)) _
        (h_step_8070 ha0 k hk') h_step_54076
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have aux_sym_398 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [AuxNs2158.power_series_coeff_lem_4, hx, map_zero]
  have aux_sym_8036 : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨aux_sym_4939, h_step_43943, h_step_17117, h_step_54295, h_step_32086⟩ := h_step_23429 L w (g.map PowerSeries.constantCoeff) _ _ aux_sym_398 aux_sym_8036
    fun b hb => by rw [hsub]; exact h_step_42453 b hb
  rw [hsub] at aux_sym_4939 h_step_43943 h_step_54295 h_step_32086
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [h_step_32086, hasseDeriv_map, AuxNs2158.power_series_coeff_lem_4]
  have h_step_53182 : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_step_43943]
    exact mul_ne_zero hy0 h_step_17117
  have hfac : w ((n + 1).factorial : L) = 1 := AuxNs2158.aux_eq_lem_15632 w hna hnd aux_sym_7270
  have h_step_11302 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k h_step_53182 aux_sym_4939 h_step_54295).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_step_39332 L g a y hx hy0 hc
  rw [aux_sym_8921] at hT
  simp only [hz] at hT
  rw [← AuxNs2158.finset_coeff_eq_of_poly_lem_7 G (n + 1) h_step_53182] at hT
  have h_step_22707 : w (coeffDef_21 y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * coeffDef_21 y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine AuxNs2158.sum_le_of_finset_lem_107 w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (coeffDef_21 ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_step_11302 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * coeffDef_21 y :=
      AuxNs2158.coeff_eq_lem_142 fun h => absurd h hy0
  have h_step_13788 : coeffDef_21 (a + y) =
      (PowerSeries.coeff 0 a * coeffDef_21 a + PowerSeries.coeff 0 y * coeffDef_21 y) / PowerSeries.coeff 0
          (a + y) := by
    rw [coeffDef_21, map_add, aux_sym_4153, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos h_step_3291
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [h_step_13788, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_step_6138 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_step_22707 (w.nonneg _) hxpos.le).trans (mul_one _).le

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial aux_sym_5167.One

private lemma poly_finset_eq_lem_15 {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma power_series_coeff_lem_3 {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * coeffDef_21 y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * coeffDef_21 c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [coeffDef_21, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem aux_decl_577 : polyPowerSeriesFinsetDef_3 := by
  intro L _ g a y hg hy hc
  have hsum := poly_finset_eq_lem_15 g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [power_series_coeff_lem_3 _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

open Finset

private theorem sum_lt_of_finset_lem_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem ne_zero_of_sum_lem_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have h_step_10881 : w (t N) ≤ w (t m) := hmax N (by simp)
  have h_step_52482 : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) h_step_10881
  have hm0 : t m ≠ 0 := fun h => by simp [h] at h_step_52482
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      sum_lt_of_finset_lem_3 hna _ t h_step_52482 fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have h_step_12352 : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [h_step_12352, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, aux_sym_9143⟩ := key
  have h_step_50454 : k ≠ m := ne_of_mem_erase hk
  have h_step_47642 : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have aux_sym_6142 : t k ≠ 0 := fun h => by simp [h] at aux_sym_9143; linarith
  rcases lt_or_gt_of_ne h_step_50454 with h | h
  · exact ⟨k, m, h, hmN, aux_sym_6142, hm0, aux_sym_9143⟩
  · exact ⟨m, k, h, h_step_47642, hm0, aux_sym_6142, aux_sym_9143.symm⟩

private theorem of_prime_lem_136 {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (aux_sym_6589 : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact aux_sym_6589 h
  · exact hn h

theorem aux_lem_13033 : primeFinsetSumDef_4 := by
  intro L _ w q N c e y hq h_step_48168 hna hy h_step_7475 hsum aux_sym_1515
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, h_step_20824, ha0, aux_sym_989, heq⟩ :=
    ne_zero_of_sum_lem_3 hna N (fun k => c k * y ^ k) (mul_ne_zero h_step_7475 (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul aux_sym_989
  obtain ⟨hda, hwa⟩ := aux_sym_1515 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := aux_sym_1515 (a + n + 1) h_step_20824 hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), of_prime_lem_136 hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have aux_sym_5406 : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), aux_sym_5406,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial

namespace AuxNs1092

variable {L : Type} [Field L]

theorem eq_of_power_series_coeff_lem_2 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end AuxNs1092

open AuxNs1092 in
theorem aux_lem_20543 : AuxNs1092 := by
  intro L _ P y hP hunit aux_sym_5102 hy
  by_contra h0
  set m := y.order.toNat
  have h_step_50446 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_step_50446, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_step_25630 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := eq_of_power_series_coeff_lem_2 (h_step_25630 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_step_50446 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk aux_sym_8036
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm aux_sym_8036)
      apply PowerSeries.coeff_of_lt_order
      rw [eq_of_power_series_coeff_lem_2 (h_step_25630 k hk) h_step_50446 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [aux_sym_5102, map_zero] at key
  exact key rfl

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

end

end
