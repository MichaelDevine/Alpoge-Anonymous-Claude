module
public import Proofs.NumberField.NumberFieldPolyCoeff2
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open Polynomial aux_sym_4157

def auxDef_2549 (B : ℕ) : Prop :=
  ∀ a r : ℤ, r ≠ 0 → IsCoprime a r → (∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ primeDef_135 (a + k * r)) →
    |a| ≤ (B : ℤ) ∧ |r| ≤ (B : ℤ)

def auxDef_3238 (K : ℕ → ℕ → ℕ → ℕ) : ℕ := (5 ^ 5 * K 5 50 3 ^ 2) ^ 2

private lemma aux_lem_25442 {x y : ℤ} (hx : primeDef_135 x) (hy : primeDef_135 y) : primeDef_135 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma aux_le_lem_6782 (m : ℕ) : 1 ≤ aux_sym_9553 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma aux_le_lem_1095 {m : ℕ} (hm : m ≠ 0) : aux_sym_9553 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma aux_le_lem_9680 (m n : ℕ) : aux_sym_9553 (m * n) ≤ aux_sym_9553 m * aux_sym_9553 n := by
  have hm1 := aux_le_lem_6782 m
  have hn1 := aux_le_lem_6782 n
  have h0 : aux_sym_9553 0 = 1 := by simp [aux_sym_9553]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h0, one_mul]
    exact hn1
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h0, mul_one]
    exact hm1
  unfold aux_sym_9553
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

private lemma aux_le_lem_10345 {x : ℤ} (hx0 : x ≠ 0) (hx : primeDef_135 x) : aux_sym_9553 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold aux_sym_9553
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private lemma eval_of_poly_lem_8 (f : ℤ[X]) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (aux_decl_911 f a b : ℚ) = (b : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((a : ℚ) / b) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (RingHom.injective_int _), Finset.mul_sum, aux_decl_911]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, eq_intCast, div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add]
  field_simp

private def polyFinsetProdDef : ℤ[X] := ∏ i ∈ Finset.range 5, (X + C (i : ℤ))

private lemma poly_eq_lem_201 : polyFinsetProdDef.natDegree = 5 := by
  rw [polyFinsetProdDef, natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => natDegree_X_add_C (i : ℤ)]
  simp

private lemma aux_lem_10512 : (polyFinsetProdDef.map (Int.castRingHom ℚ)).Separable := by
  have h : polyFinsetProdDef.map (Int.castRingHom ℚ) = ∏ i ∈ Finset.range 5, (X - C (-(i : ℚ))) := by
    simp [polyFinsetProdDef, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, separable_prod_X_sub_C_iff']
  intro i _ j _ hij
  exact_mod_cast neg_inj.mp hij

private lemma eval_eq_lem_88 (x : ℚ) :
    (polyFinsetProdDef.map (Int.castRingHom ℚ)).eval x = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  simp [polyFinsetProdDef, Finset.prod_range_succ]

private lemma aux_eq_lem_2488 (a : ℤ) {r : ℤ} (hr : r ≠ 0) :
    aux_decl_911 polyFinsetProdDef a r = a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have h := eval_of_poly_lem_8 polyFinsetProdDef a hr
  rw [poly_eq_lem_201, eval_eq_lem_88] at h
  have h' : (aux_decl_911 polyFinsetProdDef a r : ℚ) =
      ((a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) : ℤ) : ℚ) := by
    rw [h]
    push_cast
    field_simp
  exact_mod_cast h'

private lemma aux_lem_25499 : polyFinsetProdDef =
    X ^ 5 + C 10 * X ^ 4 + C 35 * X ^ 3 + C 50 * X ^ 2 + C 24 * X ^ 1 := by
  simp only [polyFinsetProdDef, Finset.prod_range_succ, Finset.prod_range_zero, map_ofNat, map_natCast]
  push_cast
  ring

private lemma coeff_le_lem_16 (i : ℕ) : |polyFinsetProdDef.coeff i| ≤ (50 : ℕ) := by
  rw [aux_lem_25499]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | norm_num

private lemma le_of_poly_lem_8 {K : ℝ}
    (h_step_11496 : ∀ a b : ℤ, IsCoprime a b → b * aux_decl_911 polyFinsetProdDef a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((polyFinsetProdDef.natDegree : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1)) ≤
        K * (aux_sym_9553 (b * aux_decl_911 polyFinsetProdDef a b).natAbs : ℝ))
    {a r : ℤ} (hr : r ≠ 0) (aux_sym_8282 : IsCoprime a r)
    (hk : ∀ k : ℕ, k < 5 → a + k * r ≠ 0 ∧ primeDef_135 (a + k * r)) :
    max |(a : ℝ)| |(r : ℝ)| ≤ (5 ^ 5 * K ^ 2) ^ 2 := by
  obtain ⟨h0, p0⟩ : a ≠ 0 ∧ primeDef_135 a := by simpa using hk 0 (by norm_num)
  obtain ⟨h1, p1⟩ : a + r ≠ 0 ∧ primeDef_135 (a + r) := by simpa using hk 1 (by norm_num)
  obtain ⟨h2, p2⟩ : a + 2 * r ≠ 0 ∧ primeDef_135 (a + 2 * r) := by simpa using hk 2 (by norm_num)
  obtain ⟨h3, aux_sym_838⟩ : a + 3 * r ≠ 0 ∧ primeDef_135 (a + 3 * r) := by simpa using hk 3 (by norm_num)
  obtain ⟨h4, aux_sym_2364⟩ : a + 4 * r ≠ 0 ∧ primeDef_135 (a + 4 * r) := by simpa using hk 4 (by norm_num)
  set M : ℤ := a * (a + r) * (a + 2 * r) * (a + 3 * r) * (a + 4 * r) with hM
  have aux_sym_7333 : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4
  have hMp : primeDef_135 M :=
    aux_lem_25442 (aux_lem_25442 (aux_lem_25442 (aux_lem_25442 p0 p1) p2) aux_sym_838) aux_sym_2364
  have aux_sym_8036 : r * aux_decl_911 polyFinsetProdDef a r ≠ 0 := by
    rw [aux_eq_lem_2488 a hr]
    exact mul_ne_zero hr aux_sym_7333
  have aux_sym_8976 := h_step_11496 a r aux_sym_8282 aux_sym_8036
  rw [aux_eq_lem_2488 a hr, poly_eq_lem_201] at aux_sym_8976
  have h_step_21665 : aux_sym_9553 (r * M).natAbs ^ 2 ≤ r.natAbs ^ 2 * M.natAbs := by
    rw [Int.natAbs_mul]
    calc aux_sym_9553 (r.natAbs * M.natAbs) ^ 2 ≤ (r.natAbs * aux_sym_9553 M.natAbs) ^ 2 :=
          Nat.pow_le_pow_left ((aux_le_lem_9680 _ _).trans
            (Nat.mul_le_mul_right _ (aux_le_lem_1095 (Int.natAbs_ne_zero.mpr hr)))) 2
      _ = r.natAbs ^ 2 * aux_sym_9553 M.natAbs ^ 2 := mul_pow _ _ _
      _ ≤ r.natAbs ^ 2 * M.natAbs := Nat.mul_le_mul_left _ (aux_le_lem_10345 aux_sym_7333 hMp)
  set H : ℝ := max |(a : ℝ)| |(r : ℝ)| with hH
  set R : ℝ := (aux_sym_9553 (r * M).natAbs : ℝ) with h_step_40938
  have h_step_55866 : |(r : ℝ)| ≤ H := le_max_right _ _
  have h_step_52633 : |(a : ℝ)| ≤ H := le_max_left _ _
  have h_step_6656 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
    linarith
  have h_step_8519 : 0 < H := by linarith
  have h_step_12338 : ∀ k : ℝ, 0 ≤ k → k ≤ 4 → |(a : ℝ) + k * r| ≤ 5 * H := by
    intro k aux_sym_6142 h_step_54209
    calc |(a : ℝ) + k * r| ≤ |(a : ℝ)| + |k * (r : ℝ)| := abs_add_le _ _
      _ = |(a : ℝ)| + k * |(r : ℝ)| := by rw [abs_mul, abs_of_nonneg aux_sym_6142]
      _ ≤ H + 4 * H := by nlinarith [abs_nonneg (r : ℝ)]
      _ = 5 * H := by ring
  have h_step_36310 : |(M : ℝ)| ≤ (5 * H) ^ 5 := by
    have e : |(M : ℝ)| = |(a : ℝ) + 0 * r| * |(a : ℝ) + 1 * r| * |(a : ℝ) + 2 * r| *
        |(a : ℝ) + 3 * r| * |(a : ℝ) + 4 * r| := by
      simp only [hM]; push_cast; simp [abs_mul]
    rw [e, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> exact h_step_12338 _ (by norm_num) (by norm_num)
  have h_step_2433 : R ^ 2 ≤ 5 ^ 5 * H ^ 7 := by
    have hc : (R ^ 2 : ℝ) ≤ (r.natAbs : ℝ) ^ 2 * (M.natAbs : ℝ) := by
      simp only [h_step_40938]; exact_mod_cast h_step_21665
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hc
    calc R ^ 2 ≤ |(r : ℝ)| ^ 2 * |(M : ℝ)| := hc
      _ ≤ H ^ 2 * (5 * H) ^ 5 := by gcongr
      _ = 5 ^ 5 * H ^ 7 := by ring
  have aux_sym_4200 : ((5 : ℕ) : ℝ) - 1 - 1 / (((3 : ℕ) : ℝ) + 1) = 15 / 4 := by norm_num
  rw [aux_sym_4200] at aux_sym_8976
  have hsq : (H ^ (15 / 4 : ℝ)) ^ 2 = H ^ 7 * Real.sqrt H := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_8519.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast H 7,
      ← Real.rpow_add h_step_8519]
    norm_num
  have h_step_12408 : 0 ≤ R := Nat.cast_nonneg _
  have h_step_41976 : H ^ 7 * Real.sqrt H ≤ H ^ 7 * (5 ^ 5 * K ^ 2) := by
    have hE : 0 ≤ H ^ (15 / 4 : ℝ) := by positivity
    calc H ^ 7 * Real.sqrt H = (H ^ (15 / 4 : ℝ)) ^ 2 := hsq.symm
      _ ≤ (K * R) ^ 2 := pow_le_pow_left₀ hE aux_sym_8976 2
      _ = K ^ 2 * R ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * (5 ^ 5 * H ^ 7) := mul_le_mul_of_nonneg_left h_step_2433 (sq_nonneg K)
      _ = H ^ 7 * (5 ^ 5 * K ^ 2) := by ring
  have hs : Real.sqrt H ≤ 5 ^ 5 * K ^ 2 := le_of_mul_le_mul_left h_step_41976 (by positivity)
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt h_step_8519.le).symm
    _ ≤ (5 ^ 5 * K ^ 2) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem aux_lem_9439 {K : ℕ → ℕ → ℕ → ℕ} (h : polyCoeffDef_47 K) :
    auxDef_2549 (auxDef_3238 K) := by
  intro a r hr aux_sym_8282 hk
  have hB := le_of_poly_lem_8 (K := (K polyFinsetProdDef.natDegree 50 3 : ℝ))
    (fun a b hab aux_sym_8036 => h polyFinsetProdDef aux_lem_10512 50 3 coeff_le_lem_16 a b hab aux_sym_8036)
    hr aux_sym_8282 hk
  rw [poly_eq_lem_201] at hB
  have hC : ((auxDef_3238 K : ℤ) : ℝ) = (5 ^ 5 * (K 5 50 3 : ℝ) ^ 2) ^ 2 := by
    simp [auxDef_3238]
    norm_num
  have ha : (|a| : ℝ) ≤ ((auxDef_3238 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_left _ _).trans hB
  have hr' : (|r| : ℝ) ≤ ((auxDef_3238 K : ℤ) : ℝ) := by
    rw [hC]; exact (le_max_right _ _).trans hB
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hr'⟩

theorem aux_lem_17787 {B : ℕ} (h : auxDef_2549 B) : auxDef_13191 := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  rintro ⟨a, r⟩ ⟨hr, aux_sym_8282, hk⟩
  obtain ⟨ha, hr'⟩ := h a r hr aux_sym_8282 hk
  exact ⟨abs_le.mp ha, abs_le.mp hr'⟩

end AuxNs3019
