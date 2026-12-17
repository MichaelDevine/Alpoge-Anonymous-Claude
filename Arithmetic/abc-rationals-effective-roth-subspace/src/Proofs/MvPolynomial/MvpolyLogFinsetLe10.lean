import Proofs.MvPolynomial.MvpolyPrimeLog7
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe9

section

noncomputable section
namespace aux_sym_4781.AuxNs6682
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace Liouville

theorem aux_le_lem_5133 (u v : ℤ) : aux_sym_5167.aux_sym_17 (u * v) ≤ aux_sym_5167.aux_sym_17 u + aux_sym_5167.aux_sym_17 v := by
  unfold aux_sym_5167.aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem log_eq_lem_35 {c : ℤ} (h : c ≠ 0) : aux_sym_5167.aux_sym_17 c = Real.log |(c : ℝ)| := by
  unfold aux_sym_5167.aux_sym_17
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem aux_eq_zero_lem_1788 {c : ℤ} (h : |c| ≤ 1) : aux_sym_5167.aux_sym_17 c = 0 := by
  unfold aux_sym_5167.aux_sym_17
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem log_le_lem_353 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : aux_sym_5167.aux_sym_17 c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem log_le_lem_271 {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    aux_sym_5167.aux_sym_17 c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact log_le_lem_353 (one_le_pow₀ hX) h

theorem le_of_mvpoly_lem_81 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ aux_sym_9593 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_of_mvpoly_lem_9 (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ aux_sym_9593 Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact le_of_mvpoly_lem_81 Φ

theorem coeff_le_of_mvpoly_lem_30 (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ aux_sym_9593 Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact coeff_le_of_mvpoly_lem_9 Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact le_of_mvpoly_lem_81 Φ

theorem coeff_finsupp_eq_zero_of_mvpoly_lem_3 (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem coeff_le_of_mvpoly_lem_7 (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ aux_sym_9593 Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((mvpolyDef_72 Φ j).coeff d : ℝ)| ≤ aux_sym_9593 Φ := by
  simp only [mvpolyDef_72, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [coeff_finsupp_eq_zero_of_mvpoly_lem_3, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact coeff_le_of_mvpoly_lem_30 Φ d

theorem aux_eq_lem_10411 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem mvpoly_le_lem_286 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := aux_eq_lem_10411 h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem mvpoly_le_lem_30 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (mvpolyDef_72 Φ j).totalDegree ≤ δ := by
  unfold mvpolyDef_72
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (mvpoly_le_lem_286 ha hb h)

theorem eq_of_mvpoly_lem_210 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : aux_sym_2598 Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ aux_sym_2598 Φ 0 y := by
  have he : aux_sym_2598 Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [aux_sym_2598, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have aux_sym_6653 : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at aux_sym_8036
    exact aux_sym_8036 rfl
  have hw := aux_eq_lem_10411 h (MvPolynomial.mem_support_iff.1 hd)
  rw [aux_sym_6653, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := aux_eq_lem_10411 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem eq_of_mvpoly_lem_174 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : aux_sym_2598 Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ aux_sym_2598 Φ x 0 := by
  have he : aux_sym_2598 Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [aux_sym_2598, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have aux_sym_1538 : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at aux_sym_8036
    exact aux_sym_8036 rfl
  have hw := aux_eq_lem_10411 h (MvPolynomial.mem_support_iff.1 hd)
  rw [aux_sym_1538, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := aux_eq_lem_10411 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem aux_sym_2171 (a b : ℕ) (x y : ℤ) : 0 ≤ aux_sym_1849 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem aux_le_lem_2561 {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ aux_sym_1849 a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ aux_sym_1849 a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem aux_le_lem_3803 (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ aux_sym_1849 a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ aux_sym_1849 a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem le_of_mvpoly_lem_111 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : aux_sym_2598 Φ 0 y ≠ 0) :
    aux_sym_1849 a b 0 y ^ (δ : ℝ) ≤ |(aux_sym_2598 Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := eq_of_mvpoly_lem_210 hb h y hm
  have hX : aux_sym_1849 a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold aux_sym_1849
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |aux_sym_2598 Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have aux_sym_4200 : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), aux_sym_4200, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|aux_sym_2598 Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem le_of_mvpoly_lem_125 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : aux_sym_2598 Φ x 0 ≠ 0) :
    aux_sym_1849 a b x 0 ^ (δ : ℝ) ≤ |(aux_sym_2598 Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := eq_of_mvpoly_lem_174 ha h x hm
  have hX : aux_sym_1849 a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold aux_sym_1849
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |aux_sym_2598 Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have aux_sym_4200 : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), aux_sym_4200, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|aux_sym_2598 Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem of_mvpoly_log_lem {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h_step_34892 : a + b < δ)
    (h_step_23905 : δ ≤ k) (h_step_15953 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (h_step_53996 : (δ : ℝ) * μ ≤ a * K + e)
    (aux_sym_3898 : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (aux_sym_4938 a b δ + β))
    (hN : mvpolyPrimeLogDef a b δ k K e μ) (hC : AuxStruct12 (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : AuxStruct29 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : aux_sym_2598 Φ x y ≠ 0) (aux_sym_9303 : 1 ≤ aux_sym_9593 Φ) (h_step_35628 : (J₀ : ℝ) + 1 ≤ Real.log (aux_sym_1849 a b x y))
    (hQ : (Q : ℝ) * Real.log (aux_sym_9593 Φ) ≤ Real.log (aux_sym_1849 a b x y))
    (h_step_50614 : 1 + Real.log (aux_sym_9593 Φ) ≤ Real.log (aux_sym_1849 a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (aux_sym_6589 : |((![x, y] i : ℤ) : ℝ)| = aux_sym_1849 a b x y ^ (wt a b i))
    (h_step_16289 : |(aux_sym_2598 Φ x y : ℝ)| ≤ aux_sym_1849 a b x y ^ ((δ : ℝ) - aux_sym_4938 a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, h_step_37235⟩ : ∃ X, X = aux_sym_1849 a b x y := ⟨_, rfl⟩
  have h_step_51427 : |(x : ℝ)| ≤ X ^ a := h_step_37235 ▸ aux_le_lem_2561 b ha x y
  have h_step_44705 : |(y : ℝ)| ≤ X ^ b := h_step_37235 ▸ aux_le_lem_3803 a hb x y
  have h_step_54353 : 0 ≤ X := h_step_37235 ▸ aux_sym_2171 a b x y
  rw [← h_step_37235] at h_step_35628 hQ h_step_50614 aux_sym_6589 h_step_16289
  obtain ⟨aux_sym_7812, h_step_2123⟩ : ∃ aux_sym_7812, aux_sym_7812 = Real.log X := ⟨_, rfl⟩
  rw [← h_step_2123] at h_step_35628 hQ h_step_50614
  have h_step_52073 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_step_13176 : 1 ≤ aux_sym_7812 := by linarith
  have h_step_1339 : 0 ≤ aux_sym_7812 := by linarith
  have h_step_24650 : 0 < X := by
    rcases h_step_54353.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_step_2123
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_step_24650.le hc.le
    linarith
  have h_step_13697 : 0 ≤ Real.log (aux_sym_9593 Φ) := Real.log_nonneg aux_sym_9303
  have h_step_22835 : aux_sym_5167.aux_sym_17 x ≤ a * aux_sym_7812 := h_step_2123 ▸ log_le_lem_271 hX1 h_step_51427
  have h_step_52199 : aux_sym_5167.aux_sym_17 y ≤ b * aux_sym_7812 := h_step_2123 ▸ log_le_lem_271 hX1 h_step_44705
  have h_step_8699 : 0 < |(aux_sym_2598 Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h_step_29808 : 0 ≤ aux_sym_4938 a b δ := Real.sqrt_nonneg _
  have h_step_39971 : |(aux_sym_2598 Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact h_step_16289.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have h_step_26381 : aux_sym_5167.aux_sym_17 (aux_sym_2598 Φ x y) ≤ δ * aux_sym_7812 := h_step_2123 ▸ log_le_lem_271 hX1 h_step_39971
  have h_step_27957 : aux_sym_5167.aux_sym_17 (aux_sym_2598 Φ x y) ≤ ((δ : ℝ) - aux_sym_4938 a b δ - β) * aux_sym_7812 := by
    rw [log_eq_lem_35 hm, h_step_2123, ← Real.log_rpow h_step_24650]
    exact Real.log_le_log h_step_8699 h_step_16289
  obtain ⟨B, h_step_14542⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← h_step_14542] at aux_sym_3898
  have h_step_19230 : (δ : ℝ) ≤ B := by rw [h_step_14542]; exact_mod_cast le_max_left δ b
  have h_step_16121 : (b : ℝ) ≤ B := by rw [h_step_14542]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_step_9775 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, h_step_27322⟩ : ∃ J : ℝ, J = 4 * B * aux_sym_7812 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have h_step_15765 : 0 < J := by rw [h_step_27322]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have h_step_9750 : J ≠ 0 := h_step_15765.ne'
  have h_step_19851 : 3 * aux_sym_7812 ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) h_step_1339
    rw [h_step_27322]
    linarith
  obtain ⟨s, aux_sym_4289⟩ : ∃ s : ℝ, s = aux_sym_7812 / J := ⟨_, rfl⟩
  obtain ⟨τ, h_step_3369⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => aux_sym_5167.aux_sym_17 (aux_sym_833 Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, h_step_38020⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have h_step_19081 : s * J = aux_sym_7812 := by rw [aux_sym_4289, div_mul_cancel₀ _ h_step_9750]
  have h_step_47702 : ∀ l, τ l * J = aux_sym_5167.aux_sym_17 (aux_sym_833 Φ x y l) := fun l => by rw [h_step_3369, div_mul_cancel₀ _ h_step_9750]
  have h_step_18726 : aux_sym_833 Φ x y 0 = x := rfl
  have aux_sym_10234 : aux_sym_833 Φ x y 1 = y := rfl
  have hz2 : aux_sym_833 Φ x y 2 = aux_sym_2598 Φ x y := rfl
  have hzb : ∀ l, aux_sym_5167.aux_sym_17 (aux_sym_833 Φ x y l) ≤ B * aux_sym_7812 := by
    intro l
    fin_cases l
    · exact h_step_22835.trans (mul_le_mul_of_nonneg_right (hab'.trans h_step_16121) h_step_1339)
    · exact h_step_52199.trans (mul_le_mul_of_nonneg_right h_step_16121 h_step_1339)
    · exact h_step_26381.trans (mul_le_mul_of_nonneg_right h_step_19230 h_step_1339)
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_3369]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le
  obtain ⟨D, hD0, h_step_44293, h_step_22190⟩ := hN Φ hΦ
  have aux_sym_10642 : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h_step_19508⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne aux_sym_10642 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : aux_sym_833 Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have aux_sym_398 : ∀ j f, eval (aux_sym_833 Φ x y) (aux_sym_7431 i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [aux_sym_7431, eval_mul, eval_C, eval_X]
    rw [hzi, h_step_19508]
  have h_step_9797 : aux_sym_5167.aux_sym_17 |(![x, y] i : ℤ)| = (wt a b i : ℝ) * aux_sym_7812 := by
    rw [log_eq_lem_35 (abs_ne_zero.2 aux_sym_10642), Int.cast_abs, abs_abs, aux_sym_6589, Real.log_pow, h_step_2123]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans h_step_16121
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_step_29846 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [aux_sym_4289]; exact div_nonneg h_step_1339 h_step_15765.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (h_step_31128 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [h_step_38020, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have aux_sym_6142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_42523 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * aux_sym_7812 / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = aux_sym_7812 * ((wt a b i : ℝ) * K + e) -
        (aux_sym_7812 * δ - aux_sym_5167.aux_sym_17 (aux_sym_2598 Φ x y)) * μ + J / k := by
      have h := h_step_47702 2
      rw [hz2] at h
      rw [h_step_38020, ← h_step_19081, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * aux_sym_7812 / J)) * J = K * (wt a b i : ℝ) * aux_sym_7812 := by
      rw [mul_assoc, div_mul_cancel₀ _ h_step_9750]
      ring
    have g1 : aux_sym_7812 * (e + 4 * B / k) ≤ aux_sym_7812 *
        (μ * (aux_sym_4938 a b δ + β)) := mul_le_mul_of_nonneg_left aux_sym_3898 h_step_1339
    have g2 : aux_sym_5167.aux_sym_17 (aux_sym_2598 Φ x y) * μ ≤
        ((δ : ℝ) - aux_sym_4938 a b δ - β) * aux_sym_7812 * μ := mul_le_mul_of_nonneg_right h_step_27957 hμ.le
    have h_step_28526 : J / k = aux_sym_7812 * (4 * B / k) := by rw [h_step_27322]; ring
    refine le_of_mul_le_mul_right ?_ h_step_15765
    rw [e1, e2, h_step_28526]
    linarith
  have aux_sym_7333 : x * y * aux_sym_2598 Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have h_step_7713 : aux_sym_5167.aux_sym_17 (x * y * aux_sym_2598 Φ x y * D) ≤ k * J := by
    have h1 := aux_le_lem_5133 (x * y * aux_sym_2598 Φ x y) D
    have h2 := aux_le_lem_5133 (x * y) (aux_sym_2598 Φ x y)
    have h3 := aux_le_lem_5133 x y
    have h4 : (k : ℝ) * (1 + Real.log (aux_sym_9593 Φ)) ≤ k * aux_sym_7812 := mul_le_mul_of_nonneg_left h_step_50614 aux_sym_6142.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have aux_sym_10106 : ((a : ℝ) + b + δ) * aux_sym_7812 ≤ 2 * k * aux_sym_7812 := mul_le_mul_of_nonneg_right h5 h_step_1339
    have h7 : (k : ℝ) * (3 * aux_sym_7812) ≤ k * J := mul_le_mul_of_nonneg_left h_step_19851 aux_sym_6142.le
    linarith
  obtain ⟨p, hp, h_step_41104, hkp, hF⟩ := hC J (aux_sym_833 Φ x y) (mvpolyDef_72 Φ) (aux_sym_7431 i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * aux_sym_2598 Φ x y * D) (by linarith)
    (fun l => ⟨(h_step_47702 l).ge, by
      rw [h_step_3369]
      rw [div_le_iff₀ h_step_15765]
      have := hzb l
      rw [h_step_27322]
      linarith⟩)
    (fun j => ⟨⟨(mvpoly_le_lem_30 ha hb (by omega) hΦ.iso j).trans h_step_23905, fun d => by
      have h1 := log_le_lem_353 aux_sym_9303 (coeff_le_of_mvpoly_lem_7 Φ aux_sym_9303 d j)
      have h2 : (Q : ℝ) * aux_sym_5167.aux_sym_17 ((mvpolyDef_72 Φ j).coeff d) ≤ Q * Real.log (aux_sym_9593 Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [mvpolyDef_72, map_sub, eval_X, eval_rename]
      have aux_sym_1439 : (aux_sym_833 Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [aux_sym_1439]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [aux_sym_7431]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(aux_sym_7431 i σ j f).coeff d| ≤ 1 := by
          simp only [aux_sym_7431, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [aux_eq_zero_lem_1788 h, mul_zero]
        exact h_step_15765.le⟩, h_step_15953, by
        rw [aux_sym_398]
        exact abs_pos.2 aux_sym_10642, by
        rw [aux_sym_398, h_step_9797, h_step_27322]
        have := mul_le_mul_of_nonneg_right hwB h_step_1339
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, h_step_29846, by
        rw [Fintype.sum_unique, aux_sym_398, h_step_9797]
        exact h_step_42523⟩)
    aux_sym_7333 h_step_7713
  have hs0 : 0 ≤ s := by rw [aux_sym_4289]; exact div_nonneg h_step_1339 h_step_15765.le
  have h_step_13443 : ∀ l, ∀ c : ℕ, aux_sym_5167.aux_sym_17 (aux_sym_833 Φ x y l) ≤ c * aux_sym_7812 → τ l ≤ c * s := fun l c h => by
    rw [h_step_3369, aux_sym_4289, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h_step_15765).2 h
  obtain ⟨F, h_step_6425, h_step_52576⟩ := h_step_22190 i σ x y hσ hx hy hm p hp hkp h_step_41104 s τ hs0 (h_step_31128 0) (h_step_13443 0 a h_step_22835)
      (h_step_31128 1)
    (h_step_13443 1 b h_step_52199) (h_step_31128 2) (h_step_13443 2 δ h_step_26381)
  rw [← h_step_38020] at h_step_6425
  exact h_step_52576 (hF F h_step_6425)

end Liouville

open Liouville in
theorem aux_lem_32017 : mvpolyDef_292 := by
  intro a b δ n k K J₀ Q e μ ha hab h_step_34892 hG hN hC Φ hΦ x y hm hX
  obtain ⟨aux_sym_9068, h_step_23905, h_step_15953, hμ, h_step_53996, aux_sym_3898⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h_step_6692 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [aux_sym_2598])
  have aux_sym_9303 : 1 ≤ aux_sym_9593 Φ := le_of_mvpoly_lem_173 h_step_6692
  have h_step_13697 : 0 ≤ Real.log (aux_sym_9593 Φ) := Real.log_nonneg aux_sym_9303
  have h_step_17208 : (0 : ℝ) ≤ Q * Real.log (aux_sym_9593 Φ) := mul_nonneg (Nat.cast_nonneg _) h_step_13697
  have h_step_22699 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have h_step_35628 : (J₀ : ℝ) + 1 ≤ Real.log (aux_sym_1849 a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (aux_sym_9593 Φ) ≤ Real.log (aux_sym_1849 a b x y) := by linarith
  have h_step_50614 : 1 + Real.log (aux_sym_9593 Φ) ≤ Real.log (aux_sym_1849 a b x y) := by linarith
  have h_step_43164 : 1 ≤ Real.log (aux_sym_1849 a b x y) := by linarith
  have h_step_24650 : 0 < aux_sym_1849 a b x y := by
    rcases (aux_sym_2171 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_step_43164
      linarith
  have hX1 : 1 < aux_sym_1849 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_step_24650.le hc
    linarith
  have h_step_29808 : 0 ≤ aux_sym_4938 a b δ := Real.sqrt_nonneg _
  have hlt : aux_sym_1849 a b x y ^ ((δ : ℝ) - aux_sym_4938 a b δ - 1 / ((n : ℝ) + 1)) < aux_sym_1849 a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (le_of_mvpoly_lem_111 ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (le_of_mvpoly_lem_125 ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have h_step_27892 : aux_sym_1849 a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine of_mvpoly_log_lem ha hab h_step_34892 h_step_23905 h_step_15953 hμ hβ h_step_53996 aux_sym_3898 hN hC hΦ hx0 hy0 hm aux_sym_9303 h_step_35628 hQ
        h_step_50614 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = aux_sym_1849 a b x y ^ a
    rw [h_step_27892, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have h_step_9984 : aux_sym_1849 a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine of_mvpoly_log_lem ha hab h_step_34892 h_step_23905 h_step_15953 hμ hβ h_step_53996 aux_sym_3898 hN hC hΦ hx0 hy0 hm aux_sym_9303 h_step_35628 hQ
        h_step_50614 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = aux_sym_1849 a b x y ^ b
    rw [h_step_9984, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end aux_sym_4781.AuxNs6682
