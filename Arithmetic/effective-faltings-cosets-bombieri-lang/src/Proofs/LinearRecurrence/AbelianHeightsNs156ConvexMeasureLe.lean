module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Polynomial Arithmetic2.V.EffectiveForm

private theorem convex_measure_le_lem_2408 {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem abs_eq_lem_854 {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : AbelianHeightsFieldNs6 (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem card_abs_sum_le_lem_10 {g : ℕ} {q : ℚ} (h : AbelianHeightsFieldNs6 g q) : AbelianHeightsFieldNs6 g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.mvpoly_poly_eq_lem_14]

private theorem card_sum_mem_lem_4 {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, AbelianHeightsFieldNs6 (K ^ a) (f i)) :
    AbelianHeightsFieldNs6 (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AbelianHeightsFieldNs6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem coeff_prop_of_nat_deg_lem_6 {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, AbelianHeightsFieldNs6 (K ^ a) (p.coeff k)) (hq : ∀ k, AbelianHeightsFieldNs6 (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    AbelianHeightsFieldNs6 (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := card_sum_mem_lem_4 (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact abs_eq_lem_854 (by omega) e

private def normDef_2 (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem linear_recurrence_eq_of_norm_lem_6 {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((normDef_2 q₀ q₁).1 : ℝ) = u.re ∧ ((normDef_2 q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have core_arithmetic_eq_of_has_deriv_lem_2 : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [normDef_2]
  push_cast
  exact ⟨core_arithmetic_eq_of_has_deriv_lem_2, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * core_arithmetic_eq_of_has_deriv_lem_2⟩

private theorem linear_recurrence_prop_lem_100 {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : AbelianHeightsFieldNs6 K q₀)
    (h₁ : AbelianHeightsFieldNs6 K q₁) :
    AbelianHeightsFieldNs6 (K ^ 8) (normDef_2 q₀ q₁).1 ∧ AbelianHeightsFieldNs6 (K ^ 19) (normDef_2 q₀ q₁).2 := by
  have two : AbelianHeightsFieldNs6 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : AbelianHeightsFieldNs6 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : AbelianHeightsFieldNs6 (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).core_arithmetic_prop_lem_12 (h₁.pow 2)).add one).core_arithmetic_eq_lem_300 two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := convex_measure_le_lem_2408 hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).core_arithmetic_prop_lem_12 (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := convex_measure_le_lem_2408 hK (by norm_num) (by     norm_num)

private noncomputable def linearRecurrenceDef_174 (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem nat_deg_eq_lem_120 (p : ℚ × ℚ) : (linearRecurrenceDef_174 p).Monic := by
  unfold linearRecurrenceDef_174
  monicity!

private theorem irred_deg_nat_deg_lt_lem (p : ℚ × ℚ) : (linearRecurrenceDef_174 p).natDegree = 2 := by
  unfold linearRecurrenceDef_174
  compute_degree!

private theorem irred_prop_lem_20 {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (linearRecurrenceDef_174 p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [irred_deg_nat_deg_lt_lem]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [linearRecurrenceDef_174] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem inj_eq_lem_334 : Function.Injective linearRecurrenceDef_174 := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [linearRecurrenceDef_174, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem coeff_prop_lem_18 {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : AbelianHeightsFieldNs6 (K ^ 8) p.1) (hc : AbelianHeightsFieldNs6 (K ^ 19) p.2) (k : ℕ) :
    AbelianHeightsFieldNs6 (K ^ 36) ((linearRecurrenceDef_174 p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : linearRecurrenceDef_174 p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [linearRecurrenceDef_174, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : AbelianHeightsFieldNs6 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := convex_measure_le_lem_2408 hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).mvpoly_poly_eq_lem_14.mono (convex_measure_le_lem_2408 hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact abs_eq_lem_854 (by omega) 36

private theorem linear_recurrence_mem_lem_86 {z z₀ : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : z.re = z₀.re)
    (core_arithmetic_eq_of_has_deriv_lem : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 core_arithmetic_eq_of_has_deriv_lem with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext core_arithmetic_eq_of_has_deriv_lem_2 h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using core_arithmetic_eq_of_has_deriv_lem_2)
      (by simpa using h)))

theorem linear_recurrence_le_lem_26 : IsAbelianHeightsEqPred650 := by
  classical
  intro G G' hL h_step_hyp_10658 g S hS h0 h1 w hw h_step_hyp_60128 z h_step_hyp_3496 h_step_hyp_61528
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.core_arithmetic_le_lem_2840 g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (AbelianHeightsFieldNs6 (G^[2] g ^ 8) p.1 ∧ AbelianHeightsFieldNs6 (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((h_step_hyp_60128 j).2.2.1).mono (hL.1.core_arithmetic_le_lem_262 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((h_step_hyp_60128 j).2.2.2).mono (hL.1.core_arithmetic_le_lem_262 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨normDef_2 q₀ q₁, linear_recurrence_prop_lem_100 hK hb₀ hb₁, linear_recurrence_eq_of_norm_lem_6 hq₀ hq₁⟩
  choose P hPb core_arithmetic_eq_lem_17460 h_step_hyp_3154 using key
  have h_step_hyp_26934 : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact linear_recurrence_mem_lem_86 (by rw [← core_arithmetic_eq_lem_17460, ← core_arithmetic_eq_lem_17460, hj'])
      (by rw [← h_step_hyp_3154, ← h_step_hyp_3154, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 h_step_hyp_26934
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, h_scheme_hyp_2, h_eq_hyp_5874⟩ := Finset.exists_subset_card_eq h3
  have h_dvd_hyp_170 : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h_scheme_hyp_2 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (linearRecurrenceDef_174 p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_dvd_hyp_170 p hp
    refine irred_prop_lem_20 ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [h_step_hyp_3154]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (h_step_hyp_60128 j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, AbelianHeightsFieldNs6 (G^[2] g ^ 36) ((linearRecurrenceDef_174 p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := h_dvd_hyp_170 p hp
    exact coeff_prop_lem_18 hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, linearRecurrenceDef_174 p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ coeff_ne_zero_of_val_lem ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ coeff_ne_zero_of_val_lem (inj_eq_lem_334 ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (nat_deg_eq_lem_120 p)
      (nat_deg_eq_lem_120 q) hd ?_).symm
    rw [irred_deg_nat_deg_lt_lem, irred_deg_nat_deg_lt_lem]
  have IsPolyCoeffNatDegLePred6 : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ nat_deg_eq_lem_120 p]
    simp [irred_deg_nat_deg_lt_lem, h_eq_hyp_5874]
  have h_step_hyp_58080 : ∀ k, AbelianHeightsFieldNs6 (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 h_eq_hyp_5874
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine coeff_prop_of_nat_deg_lem_6 (n := 6) hK (hcoeff _ hmem.1)
      (coeff_prop_of_nat_deg_lem_6 (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [irred_deg_nat_deg_lt_lem]) (by norm_num)) ?_ (by norm_num)
    rw [irred_deg_nat_deg_lt_lem]
    have := natDegree_mul_le (p := linearRecurrenceDef_174 p₂) (q := linearRecurrenceDef_174 p₃)
    rw [irred_deg_nat_deg_lt_lem, irred_deg_nat_deg_lt_lem] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z h_step_hyp_3496 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z h_step_hyp_3496 1 h1
  rw [sub_zero] at hq₀
  set x := (normDef_2 q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (linear_recurrence_eq_of_norm_lem_6 hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := h_dvd_hyp_170 p hp
    obtain ⟨t, ht⟩ := hS z h_step_hyp_3496 (w j) (h_step_hyp_60128 j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, h_step_hyp_61528] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [linearRecurrenceDef_174, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, core_arithmetic_eq_lem_17460, h_step_hyp_3154]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := h_step_hyp_10658 _ f hsep IsPolyCoeffNatDegLePred6 h_step_hyp_58080 x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [h_step_hyp_61528])
  have h_step_hyp_24042 : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.abelian_heights_le_lem_2 (hL.1.artin_galois_le_of_nat_deg_lem (hL.1.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.core_arithmetic_le_lem_134 g)))
  have h_le_hyp_10802 : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.tensor_liouville_le_lem_8 (hL.1.up (le_trans (by norm_num) (hL.1.core_arithmetic_le_lem_2840 g)) (by norm_num)) h_step_hyp_24042
  refine ⟨⟨|x|, (card_abs_sum_le_lem_10 hxb).mono (hL.le h_step_hyp_24042 (by norm_num)), ?_⟩,
    ⟨|x - 1|, (card_abs_sum_le_lem_10 (hxb.core_arithmetic_prop_lem_12 (⟨by norm_num, by norm_num⟩ : AbelianHeightsFieldNs6 1 1))).mono
      (hL.le h_le_hyp_10802 (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end Corollaries.AbelianHeightsNs156
