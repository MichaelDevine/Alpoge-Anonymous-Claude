module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

@[expose] public section

namespace Arithmetic2.V.SharpForm

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem val_lt_lem_202 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem val_lt_lem_46 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem val_lt_lem_310 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem val_ne_zero_lem_18 (𝒲 : CoreArithmeticNs88 O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem val_lt_lem_180 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := val_ne_zero_lem_18 𝒲 hy
  have h_deriv_hyp_28 := val_ne_zero_lem_18 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem core_arithmetic_prop_lem_1956 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.MatrixLinearExpansionNs D y)
    (hy' : 𝒲.MatrixLinearExpansionNs D y') : 𝒲.MatrixLinearExpansionNs D (y * y') := by
  unfold CoreArithmeticNs88.MatrixLinearExpansionNs at *
  rcases hy with rfl | ⟨h_eq_hyp_1518, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_le_hyp_1300, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_eq_hyp_1518 y' h_le_hyp_1300).1, ?_⟩
  have h := val_lt_lem_202 (val_lt_lem_202 (val_lt_lem_180 𝒲 D h_eq_hyp_1518 h_le_hyp_1300) hy) hy'
  convert h using 2
  ring

private theorem core_arithmetic_prop_lem_1014 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.MatrixLinearExpansionNs D y) :
    𝒲.MatrixLinearExpansionNs D y⁻¹ := by
  unfold CoreArithmeticNs88.MatrixLinearExpansionNs at *
  rcases hy with rfl | ⟨h_eq_hyp_1518, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y h_eq_hyp_1518
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := val_lt_lem_180 𝒲 D h_eq_hyp_1518 hinv
  rw [mul_inv_cancel₀ (val_ne_zero_lem_18 𝒲 h_eq_hyp_1518), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have matrix_linear_le_lem_796 : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert val_lt_lem_46 (val_lt_lem_46 hn hy) matrix_linear_le_lem_796 using 2
  ring

omit [CharZero Ω] in
private theorem val_lt_lem_136 (𝒲 : CoreArithmeticNs88 O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine val_lt_lem_310 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have log_height_finrank_log_le_lem_8 : s * (z / s) = z := by field_simp [val_ne_zero_lem_18 𝒲 hs]
    rw [log_height_finrank_log_le_lem_8] at hm
    refine val_lt_lem_310 h.le ?_
    convert val_lt_lem_202 hm hch using 2
    ring

private theorem core_arithmetic_prop_of_val_lem_8 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.MatrixLinearExpansionNs D y)
    (hy' : 𝒲.MatrixLinearExpansionNs D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.MatrixLinearExpansionNs D (y + y') := by
  unfold CoreArithmeticNs88.MatrixLinearExpansionNs at *
  rcases hy with rfl | ⟨h_eq_hyp_1518, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨h_le_hyp_1300, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨h_eq_hyp_1518, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := val_ne_zero_lem_18 𝒲 h_eq_hyp_1518
  have h_deriv_hyp_28 := val_ne_zero_lem_18 𝒲 h_le_hyp_1300
  have hs0 := val_ne_zero_lem_18 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := val_lt_lem_310 ht hy
  have e2 := val_lt_lem_310 ht' hy'
  have witt_subspace_eq_lem_336 := val_lt_lem_136 𝒲 h_eq_hyp_1518 hs ht
  have core_arithmetic_exists_lem_182 := val_lt_lem_136 𝒲 h_le_hyp_1300 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact val_lt_lem_202 (val_lt_lem_202 e1 e2) (val_lt_lem_202 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182)

private theorem val_lt_lem_172 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := val_lt_lem_180 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert val_lt_lem_202 hd he using 2
    push_cast
    ring

private theorem core_arithmetic_prop_lem_3970 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (h_step_hyp_47996 : 𝒲.MatrixLinearExpansionNs D (y ^ j)) : 𝒲.MatrixLinearExpansionNs D y := by
  unfold CoreArithmeticNs88.MatrixLinearExpansionNs at *
  rcases h_step_hyp_47996 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have h_eq_hyp_1518 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨h_eq_hyp_1518, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (val_lt_lem_172 𝒲 D h_eq_hyp_1518 k).2
  have core_arithmetic_eq_lem_15176 : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert val_lt_lem_46 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at core_arithmetic_eq_lem_15176

private theorem val_lt_lem_228 (𝒲 : CoreArithmeticNs88 O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (h_mem_hyp_2612 : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := val_ne_zero_lem_18 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact val_lt_lem_310 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 h_mem_hyp_2612) hu
    rw [mul_comm]
    exact val_lt_lem_310 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem supp_coeff_exists_of_poly_lem {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (coeff_ne_zero_of_val_lem k₀ hk₀ k hk h).symm
    · exact coeff_ne_zero_of_val_lem k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← witt_subspace_prop_of_mvpoly_poly_lem_138,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have h_prod_mem_hyp_4 := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at h_prod_mem_hyp_4
  exact lt_irrefl _ h_prod_mem_hyp_4

omit [CharZero Ω] in
private theorem core_arithmetic_mem_of_val_lem_2 (𝒲 : CoreArithmeticNs88 O n) {y ci val_lt_lem_128 : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : val_lt_lem_128 ∈ 𝒲.H) (hji : j < i) (core_arithmetic_prop_lem_2620 : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (val_lt_lem_128 * y ^ j)) : y ∈ 𝒲.H := by
  have h_eq_hyp_9806 := val_ne_zero_lem_18 𝒲 hj
  have h_eq_hyp_2542 := val_ne_zero_lem_18 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / val_lt_lem_128) = 1 := by
    have coeff_ne_zero_of_val_lem : O.valuation (val_lt_lem_128 * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero h_eq_hyp_9806 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / val_lt_lem_128 * (val_lt_lem_128 * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ coeff_ne_zero_of_val_lem (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have deriv_coeff_nat_deg_le_lem_6 : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / val_lt_lem_128 * (val_lt_lem_128 * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans core_arithmetic_prop_lem_2620) deriv_coeff_nat_deg_le_lem_6

omit [CharZero Ω] in
private theorem linear_recurrence_mem_of_coeff_val_lem (𝒲 : CoreArithmeticNs88 O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (IsPolyCoeffNatDegLePred6 : g.natDegree ≤ n) (h_step_hyp_40776 : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := supp_coeff_exists_of_poly_lem (O := O) hg hy witt_subspace_prop_of_mvpoly_poly_lem_138
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (h_step_hyp_40776 k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact core_arithmetic_mem_of_val_lem_2 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans IsPolyCoeffNatDegLePred6) heq

theorem core_arithmetic_eq_lem_4014 : PolyCoeffNatDegStruct4 := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨core_arithmetic_prop_lem_1956 𝒲 D hy hy', core_arithmetic_prop_lem_1014 𝒲 D hy,
      fun hs hle => core_arithmetic_prop_of_val_lem_8 𝒲 D hy hy' hs hle⟩,
    core_arithmetic_prop_lem_3970 𝒲 D, val_lt_lem_228 𝒲 D, linear_recurrence_mem_of_coeff_val_lem 𝒲⟩

end Arithmetic2.V.SharpForm
