module
public import Proofs.Derivation.DerivationMvpolyPolyDefs

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem aux_lt_lem_942 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem aux_lt_lem_220 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem aux_lt_lem_1337 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem aux_ne_zero_lem_198 (𝒲 : AuxNs175 O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem aux_lem_20300 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := aux_ne_zero_lem_198 𝒲 hy
  have h_step_51736 := aux_ne_zero_lem_198 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem aux_lem_16449 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.aux_sym_7087 D y)
    (hy' : 𝒲.aux_sym_7087 D y') : 𝒲.aux_sym_7087 D (y * y') := by
  unfold AuxNs175.aux_sym_7087 at *
  rcases hy with rfl | ⟨h_step_8828, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_step_4772, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_step_8828 y' h_step_4772).1, ?_⟩
  have h := aux_lt_lem_942 (aux_lt_lem_942 (aux_lem_20300 𝒲 D h_step_8828 h_step_4772) hy) hy'
  convert h using 2
  ring

private theorem aux_lem_8628 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.aux_sym_7087 D y) :
    𝒲.aux_sym_7087 D y⁻¹ := by
  unfold AuxNs175.aux_sym_7087 at *
  rcases hy with rfl | ⟨h_step_8828, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y h_step_8828
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := aux_lem_20300 𝒲 D h_step_8828 hinv
  rw [mul_inv_cancel₀ (aux_ne_zero_lem_198 𝒲 h_step_8828), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have aux_sym_3753 : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert aux_lt_lem_220 (aux_lt_lem_220 hn hy) aux_sym_3753 using 2
  ring

omit [CharZero Ω] in
private theorem aux_lt_lem_593 (𝒲 : AuxNs175 O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine aux_lt_lem_1337 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have aux_sym_2965 : s * (z / s) = z := by field_simp [aux_ne_zero_lem_198 𝒲 hs]
    rw [aux_sym_2965] at hm
    refine aux_lt_lem_1337 h.le ?_
    convert aux_lt_lem_942 hm hch using 2
    ring

private theorem aux_lem_30829 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.aux_sym_7087 D y)
    (hy' : 𝒲.aux_sym_7087 D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.aux_sym_7087 D (y + y') := by
  unfold AuxNs175.aux_sym_7087 at *
  rcases hy with rfl | ⟨h_step_8828, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨h_step_4772, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨h_step_8828, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := aux_ne_zero_lem_198 𝒲 h_step_8828
  have h_step_51736 := aux_ne_zero_lem_198 𝒲 h_step_4772
  have hs0 := aux_ne_zero_lem_198 𝒲 hs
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
  have e1 := aux_lt_lem_1337 ht hy
  have e2 := aux_lt_lem_1337 ht' hy'
  have aux_sym_1323 := aux_lt_lem_593 𝒲 h_step_8828 hs ht
  have aux_sym_1492 := aux_lt_lem_593 𝒲 h_step_4772 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact aux_lt_lem_942 (aux_lt_lem_942 e1 e2) (aux_lt_lem_942 aux_sym_1323 aux_sym_1492)

private theorem aux_lem_19647 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := aux_lem_20300 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert aux_lt_lem_942 hd he using 2
    push_cast
    ring

private theorem aux_lem_33401 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (h_step_42453 : 𝒲.aux_sym_7087 D (y ^ j)) : 𝒲.aux_sym_7087 D y := by
  unfold AuxNs175.aux_sym_7087 at *
  rcases h_step_42453 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have h_step_8828 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨h_step_8828, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (aux_lem_19647 𝒲 D h_step_8828 k).2
  have aux_sym_6589 : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert aux_lt_lem_220 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at aux_sym_6589

private theorem lt_of_derivation_lem_118 (𝒲 : AuxNs175 O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (h_step_33697 : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := aux_ne_zero_lem_198 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact aux_lt_lem_1337 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 h_step_33697) hu
    rw [mul_comm]
    exact aux_lt_lem_1337 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem coeff_lt_of_poly_eval_lem {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (aux_sym_5102 : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (aux_sym_8036 k₀ hk₀ k hk h).symm
    · exact aux_sym_8036 k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← aux_sym_5102,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have h_step_12352 := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at h_step_12352
  exact lt_irrefl _ h_step_12352

omit [CharZero Ω] in
private theorem aux_mem_lem_1853 (𝒲 : AuxNs175 O n) {y ci aux_sym_4629 : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : aux_sym_4629 ∈ 𝒲.H) (hji : j < i) (aux_sym_7472 : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (aux_sym_4629 * y ^ j)) : y ∈ 𝒲.H := by
  have h_step_55993 := aux_ne_zero_lem_198 𝒲 hj
  have h_step_14607 := aux_ne_zero_lem_198 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / aux_sym_4629) = 1 := by
    have aux_sym_8036 : O.valuation (aux_sym_4629 * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero h_step_55993 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / aux_sym_4629 * (aux_sym_4629 * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ aux_sym_8036 (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have aux_sym_5406 : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / aux_sym_4629 * (aux_sym_4629 * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans aux_sym_7472) aux_sym_5406

omit [CharZero Ω] in
private theorem aux_lem_14276 (𝒲 : AuxNs175 O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (aux_sym_8921 : g.natDegree ≤ n) (h_step_36023 : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (aux_sym_5102 : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := coeff_lt_of_poly_eval_lem (O := O) hg hy aux_sym_5102
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (h_step_36023 k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact aux_mem_lem_1853 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans aux_sym_8921) heq

theorem aux_sym_1896 : derivationPolyCoeffDef := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨aux_lem_16449 𝒲 D hy hy', aux_lem_8628 𝒲 D hy,
      fun hs hle => aux_lem_30829 𝒲 D hy hy' hs hle⟩,
    aux_lem_33401 𝒲 D, lt_of_derivation_lem_118 𝒲 D, aux_lem_14276 𝒲⟩

end aux_sym_5167.V.AuxNs1303
