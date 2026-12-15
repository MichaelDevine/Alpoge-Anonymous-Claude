module

public import Proofs.CoreArithmetic.CorollariesPrimeNormSum
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart104
import Proofs.ConvexMeasure.ConvexMeasureNs1490SumEq28

@[expose] public section

namespace Corollaries

open Real UpperHalfPlane Finset ConvexMeasureNs1490

private lemma norm_eq_lem_190 {p : ℕ} (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      rexp (-(π * τ.im / (24 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma core_arithmetic_exists_of_abs_lem {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p) (d : ZMod 48)
    (x : ZMod p) : ∃ r : ℤ, (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p := by
  have : NeZero (48 * p) := ⟨by positivity⟩
  set z := (ZMod.chineseRemainder hcop).symm (d, x)
  refine ⟨z.valMinAbs, ?_⟩
  have h := map_intCast (ZMod.chineseRemainder hcop) z.valMinAbs
  rw [ZMod.coe_valMinAbs, RingEquiv.apply_symm_apply] at h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Prod.fst h
    simpa using this.symm
  · have := congrArg Prod.snd h
    simpa using this.symm
  · have := ZMod.natAbs_valMinAbs_le z
    have h_le_hyp_4810 : 48 * p / 2 = 24 * p := by omega
    rw [h_le_hyp_4810] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

private lemma core_arithmetic_dvd_of_coprime_zmod_lem {p : ℕ} (hcop : Nat.Coprime 48 p) {k m : ℤ}
    (h_le_hyp_4810 : (k : ZMod 48) = m) (hp : (k : ZMod p) = m) : (48 * p : ℤ) ∣ m - k := by
  have a := (ZMod.intCast_eq_intCast_iff_dvd_sub k m 48).1 h_le_hyp_4810
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub k m p).1 hp
  have hc : IsCoprime (48 : ℤ) (p : ℤ) := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) by norm_num]
    exact Nat.isCoprime_iff_coprime.2 hcop
  exact_mod_cast hc.mul_dvd (by exact_mod_cast a) b

private lemma norm_le_of_coprime_abs_lem {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p)
    (c : ZMod 48) (τ : ℍ) (hy : 1 ≤ τ.im) (x : ZMod p) (m : ℤ) (h_step_hyp_12014 : (m : ZMod 48) = c)
    (hmp : (m : ZMod p) = x) (hm : |m| ≤ 24 * p) :
    ‖primeSumZmodDef_4 c τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤
      3 * rexp (-(12 * π * p * τ.im)) := by
  set β := π * τ.im / (24 * p) with h_step_hyp_31898
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp
  have hβ : 0 < β := by positivity
  set e : ℤ → ℂ := fun k => Complex.exp (2 * π * Complex.I * τ * k ^ 2 / (48 * p)) with he
  set f : ℤ → ℂ := fun k => if (k : ZMod 48) = c ∧ (k : ZMod p) = x then e k else 0 with hf
  have hu : primeSumZmodDef_4 c τ x = ∑' k, f k := rfl
  have coeff_ne_zero_of_val_lem : ∀ k, ‖e k‖ = rexp (-β * k ^ 2) := fun k => norm_eq_lem_190 τ k
  set ρ := rexp (-β)
  have h_le_hyp_10326 : ρ < 1 := by
    have := Real.exp_lt_exp.2 (show -β < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hD : Summable (fun k : ℤ => ρ ^ k.natAbs) := (has_sum_eq_lem_28 (by positivity) h_le_hyp_10326).summable
  have matrix_eq_lem_224 : ∀ k, ‖f k‖ ≤ ρ ^ k.natAbs := by
    intro k
    simp only [hf]
    split_ifs
    · rw [coeff_ne_zero_of_val_lem]; exact exp_le_lem_6 hβ.le k
    · simp only [norm_zero]; positivity
  have matrix_eq_lem_1888 : Summable f := Summable.of_norm_bounded hD matrix_eq_lem_224
  have hfm : f m = e m := by simp [hf, h_step_hyp_12014, hmp]
  rw [hu, matrix_eq_lem_1888.tsum_eq_add_tsum_ite m, hfm, add_sub_cancel_left]
  set r := rexp (-(π * τ.im / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have norm_le_lem_480 : r ≤ 1 / 2 := by
    have h1 : π / 2 + 1 ≤ rexp (π / 2) := by have := Real.add_one_le_exp (π / 2); linarith
    have h2 : rexp (π * τ.im / 2) ≥ rexp (π / 2) := by
      apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
    have h3 : r * rexp (π * τ.im / 2) = 1 := by
      simp only [r]; rw [← Real.exp_add]; simp
    have := Real.pi_gt_three
    nlinarith [Real.exp_pos (π * τ.im / 2)]
  have hg : ∀ k : ℤ, ‖if k = m then (0 : ℂ) else f k‖ ≤ r ^ (24 * p) * r ^ k.natAbs := by
    intro k
    split_ifs with artin_galois_eq_lem_8704
    · simp only [norm_zero]; positivity
    simp only [hf]
    split_ifs with hk
    · rw [coeff_ne_zero_of_val_lem]
      obtain ⟨h_step_hyp_2828, hkp⟩ := hk
      have hdvd := core_arithmetic_dvd_of_coprime_zmod_lem hcop (k := k) (m := m) (by rw [h_step_hyp_2828, h_step_hyp_12014]) (by rw [hkp, hmp])
      obtain ⟨j, hj⟩ := hdvd
      have hj0 : j ≠ 0 := by rintro rfl; apply artin_galois_eq_lem_8704; linarith
      have h_abs_le_hyp_26 : (24 * p : ℤ) ≤ |k| := by
        rcases abs_le.1 hm with ⟨hm1, matrix_linear_eq_zero_lem_508⟩
        rcases lt_or_gt_of_ne hj0 with h | h
        · have : j ≤ -1 := by omega
          have : (48 * p : ℤ) * j ≤ -(48 * p) := by nlinarith
          rw [abs_of_pos (by nlinarith)]; linarith
        · have : (48 * p : ℤ) * j ≥ 48 * p := by nlinarith
          rw [abs_of_neg (by nlinarith)]; linarith
      have h_abs_le_hyp_100 : (24 * p : ℝ) ≤ |(k : ℝ)| := by
        have : ((24 * p : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h_abs_le_hyp_26
        push_cast at this; exact this
      rw [← pow_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h4 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      push_cast
      rw [h4, h2, h_step_hyp_31898]
      have hy0 : 0 < τ.im := by linarith
      set t := |(k : ℝ)|
      have key : 12 * (p : ℝ) * (24 * p + t) ≤ t ^ 2 := by nlinarith
      have hc : 0 < π * τ.im / (24 * p) := by positivity
      calc -(π * τ.im / (24 * ↑p)) * t ^ 2
          ≤ -(π * τ.im / (24 * ↑p)) * (12 * p * (24 * p + t)) := by nlinarith
        _ = (24 * ↑p + t) * -(π * τ.im / 2) := by field_simp; ring
    · simp only [norm_zero]; positivity
  have hr1 : r < 1 := by linarith
  have hsum := (has_sum_eq_lem_28 hr0 hr1).mul_left (r ^ (24 * p))
  have hgs : Summable (fun k : ℤ => ‖if k = m then (0 : ℂ) else f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hsum.summable
  have h3 : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 3 := by
    have h1r : 0 < 1 - r := by linarith
    rw [show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by ring, div_le_iff₀ h1r]
    linarith
  calc ‖∑' k, (if k = m then (0 : ℂ) else f k)‖
      ≤ ∑' k, ‖if k = m then (0 : ℂ) else f k‖ := norm_tsum_le_tsum_norm hgs
    _ ≤ ∑' k : ℤ, r ^ (24 * p) * r ^ k.natAbs := Summable.tsum_le_tsum hg hgs hsum.summable
    _ = r ^ (24 * p) * ((1 - r)⁻¹ + r * (1 - r)⁻¹) := hsum.tsum_eq
    _ ≤ r ^ (24 * p) * 3 := by gcongr
    _ = 3 * rexp (-(12 * π * p * τ.im)) := by
      rw [mul_comm, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

private def IsCoreArithmeticLePred100 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma core_arithmetic_le_lem_6486 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ IsCoreArithmeticLePred100 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma core_arithmetic_le_lem_242 : abelianHeightsDef_344 = IsCoreArithmeticLePred100 160 := rfl

private lemma core_arithmetic_le_lem_3526 : 2 ^ 200 ≤ abelianHeightsDef_344 :=
  core_arithmetic_le_lem_242 ▸ core_arithmetic_le_lem_6486 160 (by norm_num)

private lemma norm_zmod_prop_of_prime_lem {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ} (J K : ℕ)
    (hJK : 48 * J ≤ K) (h_eq_hyp_3408 : K < p) (hβ : 0 ≤ β) (h_deg_le_hyp_2 : β * (K : ℝ) ^ 2 ≤ 1) (hT : T ≤ 1 / 100)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖primeSumZmodDef_4 d τ x‖) :
    (J : ℝ) / 9 ≤ ∑ x : ZMod p, ‖primeSumZmodDef_4 d τ x‖ ^ 2 := by
  set g : ℕ → ZMod p := fun j => ((d.val + 48 * j : ℕ) : ZMod p)
  have h_step_hyp_42908 : d.val < 48 := ZMod.val_lt d
  have h_le_hyp_3750 : ∀ j ∈ range J, d.val + 48 * j < K := by
    intro j hj; rw [mem_range] at hj; omega
  have hinj : Set.InjOn g (range J) := by
    intro i hi j hj hij
    simp only [g] at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi' := h_le_hyp_3750 i hi
    have hj' := h_le_hyp_3750 j hj
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    omega
  have h_le_hyp_4810 : ((48 : ℕ) : ZMod 48) = 0 := ZMod.natCast_self 48
  have h_abs_hyp_36 : ∀ j ∈ range J, (1 : ℝ) / 9 ≤ ‖primeSumZmodDef_4 d τ (g j)‖ ^ 2 := by
    intro j hj
    have hlt := h_le_hyp_3750 j hj
    have h_zmod_eq_hyp_46 : (((d.val + 48 * j : ℕ) : ℤ) : ZMod 48) = d := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h_le_hyp_4810, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hcp : (((d.val + 48 * j : ℕ) : ℤ) : ZMod p) = g j := by
      rw [Int.cast_natCast]
    have habs : |((d.val + 48 * j : ℕ) : ℤ)| ≤ 24 * p := by
      rw [abs_of_nonneg (by positivity)]
      have : d.val + 48 * j ≤ 24 * p := by omega
      exact_mod_cast this
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 (g j) _ h_zmod_eq_hyp_46 hcp habs
    have h2 : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ≤ K := by
        rw [Int.cast_natCast]; exact_mod_cast hlt.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h3 : -1 ≤ -β * ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 := by nlinarith
    have h4 := Real.exp_le_exp.2 h3
    have h5 := Real.exp_neg_one_gt_d9
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) / 3 ≤ ‖primeSumZmodDef_4 d τ (g j)‖ := by linarith
    nlinarith
  calc (J : ℝ) / 9 = ∑ j ∈ range J, (1 : ℝ) / 9 := by simp; ring
    _ ≤ ∑ j ∈ range J, ‖primeSumZmodDef_4 d τ (g j)‖ ^ 2 := sum_le_sum h_abs_hyp_36
    _ = ∑ x ∈ (range J).image g, ‖primeSumZmodDef_4 d τ x‖ ^ 2 :=
        (sum_image (f := fun x => ‖primeSumZmodDef_4 d τ x‖ ^ 2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private lemma norm_zmod_prop_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ}
    (h_lt_hyp_2134 : 48 ≤ p) (hβ : 0 ≤ β) (hT : T ≤ rexp (-(2209 * β)) / 2)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖primeSumZmodDef_4 d τ x‖) :
    (rexp (-(2209 * β)) / 2) ^ 2 ≤ ∑ x : ZMod p, ‖primeSumZmodDef_4 d τ x‖ ^ 2 := by
  have h_step_hyp_42908 := ZMod.val_lt d
  have habs : |((d.val : ℕ) : ℤ)| ≤ 24 * p := by
    rw [abs_of_nonneg (by positivity)]
    have : d.val ≤ 24 * p := by omega
    exact_mod_cast this
  have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 ((d.val : ℕ) : ZMod p) ((d.val : ℕ) : ℤ)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) (by rw [Int.cast_natCast]) habs
  have h2 : rexp (-(2209 * β)) ≤ rexp (-β * (((d.val : ℕ) : ℤ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.2
    have h_step_hyp_13460 : (((d.val : ℕ) : ℤ) : ℝ) ≤ 47 := by
      rw [Int.cast_natCast]; exact_mod_cast (by omega : d.val ≤ 47)
    have h0 : (0 : ℝ) ≤ (((d.val : ℕ) : ℤ) : ℝ) := by positivity
    have hsq : (((d.val : ℕ) : ℤ) : ℝ) ^ 2 ≤ 2209 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hβ]
  have h_step_hyp_4904 : 0 ≤ rexp (-(2209 * β)) / 2 := by positivity
  have h3 : rexp (-(2209 * β)) / 2 ≤ ‖primeSumZmodDef_4 d τ ((d.val : ℕ) : ZMod p)‖ := by linarith
  calc (rexp (-(2209 * β)) / 2) ^ 2 ≤ ‖primeSumZmodDef_4 d τ ((d.val : ℕ) : ZMod p)‖ ^ 2 :=
        pow_le_pow_left₀ h_step_hyp_4904 h3 2
    _ ≤ _ := single_le_sum (f := fun x => ‖primeSumZmodDef_4 d τ x‖ ^ 2) (fun _ _ => by positivity)
        (mem_univ _)

theorem core_arithmetic_le_lem_284 : IsPrimeNormSumExistsPred := by
  intro p _ τ a hp _ hyL polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 hn c c' hc
  have h_le_hyp_2518 : 2 ^ 200 ≤ p := core_arithmetic_le_lem_3526.trans hp
  clear hp
  have h_lt_hyp_2134 : 48 < p := lt_of_lt_of_le (by norm_num) h_le_hyp_2518
  have hpp : p.Prime := Fact.out
  have hcop : Nat.Coprime 48 p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  obtain ⟨h_le_hyp_2956, h_lt_hyp_390, h_le_hyp_14232⟩ := convex_measure_le_lem_1982 p h_le_hyp_2518
  set S := Nat.sqrt (Nat.sqrt p) / 2
  have h_eq_hyp_7056 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h_le_hyp_2518
  have hp0 : (0 : ℝ) < p := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) 200]
  have hp1 : (1 : ℝ) ≤ p := by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := 200)]
  have h_le_hyp_11766 : (10 : ℝ) ^ 6 ≤ p := le_trans (by norm_num) h_eq_hyp_7056
  set L := Real.log p with h_log_abs_hyp_20
  have hL : 138 ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ 200) ≤ L := Real.log_le_log (by positivity) h_eq_hyp_7056
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hLp : L ≤ p := by have := Real.log_le_sub_one_of_pos hp0; linarith
  have h_le_hyp_4022 : 0 < L := by linarith
  set y := τ.im with h_step_hyp_12596
  have h_le_hyp_11852 : (138 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hy1 : 1 ≤ y := le_trans (by norm_num) (h_le_hyp_11852.trans hyL)
  have h_step_hyp_43868 : 16 * (S : ℝ) ^ 4 ≤ p := by exact_mod_cast h_le_hyp_2956
  have h_lt_hyp_1650 : (p : ℝ) < 256 * (S : ℝ) ^ 4 := by exact_mod_cast h_lt_hyp_390
  have hSR : (10 : ℝ) ^ 14 ≤ S := by exact_mod_cast h_le_hyp_14232
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) h_le_hyp_14232
  set β := π * y / (24 * p) with h_step_hyp_31898
  have hβ : 0 < β := by positivity
  set T := 3 * rexp (-(12 * π * p * y)) with h_step_hyp_60652
  have hT' : T ≤ 18 / (p : ℝ) ^ 3 * rexp (-(π * y)) := integral_le_lem_122 hp1 hy1
  have val_fld_2864 : 0 ≤ T := by positivity
  have h_step_hyp_55154 : rexp (-(π * y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := Real.pi_pos; nlinarith
  have hTs := convex_measure_le_lem_3694 h_le_hyp_11766 h_step_hyp_55154 val_fld_2864 hT'
  have hrep : ∀ (d : ZMod 48) (x : ZMod p), ∃ r : ℤ,
      (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p :=
    fun d x => core_arithmetic_exists_of_abs_lem hcop (by omega) d x
  choose rep h_step_hyp_31530 h_step_hyp_36162 h_step_hyp_32848 using hrep
  have hsub : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p →
        ‖primeSumZmodDef_4 d τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤ T :=
    fun d x m h1 h2 h3 => norm_le_of_coprime_abs_lem hcop (by omega) d τ hy1 x m h1 h2 h3
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (d : ZMod 48) (x : ZMod p),
      ‖primeSumZmodDef_4 d τ x‖ ≤ rexp (-β * (rep d x : ℝ) ^ 2) + T := by
    intro d x
    have h1 := hsub d x (rep d x) (h_step_hyp_31530 d x) (h_step_hyp_36162 d x) (h_step_hyp_32848 d x)
    have h2 := norm_sub_norm_le (primeSumZmodDef_4 d τ x)
      (Complex.exp (2 * π * Complex.I * τ * (rep d x : ℤ) ^ 2 / (48 * p)))
    rw [norm_eq_lem_190] at h2
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p → rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖primeSumZmodDef_4 d τ x‖ := by
    intro d x m h1 h2 h3
    have h4 := hsub d x m h1 h2 h3
    have h5 := norm_sub_norm_le (Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)))
      (primeSumZmodDef_4 d τ x)
    rw [norm_eq_lem_190, norm_sub_rev] at h5
    linarith
  have h_step_hyp_47216 : ∀ d : ℤ, |d| < S → 16 * d ^ 4 ≤ p := by
    intro d hd
    have h1 : |d| ^ 4 ≤ (S : ℤ) ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd.le 4
    rw [Even.pow_abs (by decide)] at h1
    have h2 : 16 * (S : ℤ) ^ 4 ≤ p := by exact_mod_cast h_le_hyp_2956
    linarith
  set m : ZMod p → ℤ := fun x => rep c (a * x) with h_step_hyp_22828
  set m' : ZMod p → ℤ := fun x => rep c' x with h_step_hyp_61666
  have h_step_hyp_18170 : ∀ x, ((m x : ℤ) : ZMod p) = a * (m' x : ℤ) := by
    intro x; simp only [h_step_hyp_22828, h_step_hyp_61666, h_step_hyp_36162]
  have hsep : ∀ x ∈ (univ : Finset (ZMod p)), ∀ x' ∈ (univ : Finset (ZMod p)),
      |m x - m x'| < S → |m' x - m' x'| < S → x = x' := by
    intro x _ x' _ h1 h2
    have hd : (((m x - m x' : ℤ)) : ZMod p) = a * ((m' x - m' x' : ℤ) : ZMod p) := by
      push_cast; rw [h_step_hyp_18170 x, h_step_hyp_18170 x']; ring
    obtain ⟨-, h⟩ := core_arithmetic_eq_zero_of_prime_zmod_lem_2 p a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 hn _ _ hd
      (h_step_hyp_47216 _ h1) (h_step_hyp_47216 _ h2)
    have : m' x = m' x' := by linarith
    rw [← h_step_hyp_36162 c' x, ← h_step_hyp_36162 c' x']
    exact congrArg (fun r : ℤ => (r : ZMod p)) this
  have h_norm_le_hyp_172 : ∀ x, (S : ℝ) ^ 2 ≤ (m x : ℝ) ^ 2 + (m' x : ℝ) ^ 2 := by
    intro x
    have : (S : ℤ) ^ 2 ≤ (m x) ^ 2 + (m' x) ^ 2 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      have h1 : |m x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m' x)]) (by positivity)
      have h2 : |m' x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m x)]) (by positivity)
      obtain ⟨h3, -⟩ := core_arithmetic_eq_zero_of_prime_zmod_lem_2 p a polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 hn _ _ (h_step_hyp_18170 x)
        (h_step_hyp_47216 _ h1) (h_step_hyp_47216 _ h2)
      apply hc
      rw [← h_step_hyp_31530 c (a * x)]
      have : rep c (a * x) = 0 := h3
      rw [this, Int.cast_zero]
    exact_mod_cast this
  have hN : ∀ x ∈ (univ : Finset (ZMod p)), (m x).natAbs ≤ 24 * p ∧ (m' x).natAbs ≤ 24 * p := by
    intro x _
    constructor
    · have := h_step_hyp_32848 c (a * x); rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · have := h_step_hyp_32848 c' x; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h_abs_le_hyp_180 := sum_le_of_abs_lem_14 univ m m' hS0 hβ (24 * p) hN hsep (fun x _ => h_norm_le_hyp_172 x)
  have hv1 : ∀ r : ℤ, rexp (-β * (r : ℝ) ^ 2) ≤ 1 := fun r => by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (r : ℝ); nlinarith
  have h_step_hyp_19300 : ∑ x : ZMod p, ‖primeSumZmodDef_4 c τ (a * x)‖ * ‖primeSumZmodDef_4 c' τ x‖ ≤
      ∑ x : ZMod p, rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * p * T := by
    have h : ∀ x : ZMod p, ‖primeSumZmodDef_4 c τ (a * x)‖ * ‖primeSumZmodDef_4 c' τ x‖ ≤
        rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T := by
      intro x
      have h1 := mvpoly_poly_ideal_exists_lem_42 c (a * x)
      have h2 := mvpoly_poly_ideal_exists_lem_42 c' x
      have e1 := hv1 (m x)
      have e2 := hv1 (m' x)
      have p1 := Real.exp_pos (-β * (m x : ℝ) ^ 2)
      have p2 := Real.exp_pos (-β * (m' x : ℝ) ^ 2)
      have val_fld_5822 := hTs.2
      calc ‖primeSumZmodDef_4 c τ (a * x)‖ * ‖primeSumZmodDef_4 c' τ x‖
          ≤ (rexp (-β * (m x : ℝ) ^ 2) + T) * (rexp (-β * (m' x : ℝ) ^ 2) + T) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    calc _ ≤ ∑ x : ZMod p, (rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T) :=
          sum_le_sum fun x _ => h x
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have h_step_hyp_34660 : β * (24 * p) = π * y := by rw [h_step_hyp_31898]; field_simp
  have h_lt_hyp_2038 : (0 : ℝ) < S := by exact_mod_cast hS0
  rcases le_or_gt β (1 / 10 ^ 4) with h_supp_hyp_2 | h_step_hyp_15570
  · obtain ⟨r, hr0, h_step_hyp_25118⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = β :=
      ⟨√β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩
    have hr : r ≤ 1 / 100 := by
      by_contra h
      have h1 : (1 / 100 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) two_ne_zero
      norm_num at h1 h_supp_hyp_2
      linarith
    have h_step_hyp_56624 : 100 ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hr0]; norm_num; linarith
    set K := ⌊r⁻¹⌋₊
    have hK1 : (K : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
    have hK2 : r⁻¹ - 1 < K := Nat.sub_one_lt_floor _
    set J := K / 48
    have hJK : 48 * J ≤ K := Nat.mul_div_le K 48
    have matrix_eq_zero_lem_168 : r⁻¹ / 96 ≤ (J : ℝ) := by
      have h1 : K < 48 * (J + 1) := by omega
      have h2 : (K : ℝ) < 48 * ((J : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have h_eq_hyp_2206 : r⁻¹ ≤ r⁻¹ ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h_step_hyp_50636 : β * r⁻¹ ^ 2 = 1 := by rw [← h_step_hyp_25118]; field_simp
    have h_deg_le_hyp_2 : β * (K : ℝ) ^ 2 ≤ 1 := by
      have : (K : ℝ) ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
      calc β * (K : ℝ) ^ 2 ≤ β * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left this hβ.le
        _ = 1 := h_step_hyp_50636
    have h_eq_hyp_3408 : K < p := by
      have h_step_hyp_40502 : (8 : ℝ) ≤ y := le_trans (by norm_num) (h_le_hyp_11852.trans hyL)
      have h1 : (K : ℝ) * β ≤ 1 := by
        calc (K : ℝ) * β ≤ r⁻¹ ^ 2 * β := mul_le_mul_of_nonneg_right (hK1.trans h_eq_hyp_2206) hβ.le
          _ = 1 := by rw [mul_comm]; exact h_step_hyp_50636
      have h2 : 1 < (p : ℝ) * β := by
        have h4 := mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith : (0 : ℝ) < y)
        have h5 : β * (24 * p) = 24 * ((p : ℝ) * β) := by ring
        linarith
      have h3 : (K : ℝ) < p := lt_of_mul_lt_mul_right (by linarith) hβ.le
      exact_mod_cast h3
    have hnum := convex_measure_le_lem_3408 h_le_hyp_11766 hL hLp hyL h_step_hyp_34660 hr0 h_step_hyp_25118 hr h_lt_hyp_2038 h_lt_hyp_1650 h_abs_le_hyp_180 val_fld_2864
      hTs.1 matrix_eq_zero_lem_168
    exact convex_measure_le_lem_500 h_le_hyp_4022 (by positivity)
      (norm_zmod_prop_of_prime_lem c τ J K hJK h_eq_hyp_3408 hβ.le h_deg_le_hyp_2 hTs.2 (polynomial_rings_le_of_mvpoly_poly_lem_152 c))
      (norm_zmod_prop_of_prime_lem c' τ J K hJK h_eq_hyp_3408 hβ.le h_deg_le_hyp_2 hTs.2 (polynomial_rings_le_of_mvpoly_poly_lem_152 c'))
      ((mul_le_mul_of_nonneg_right h_step_hyp_19300 h_le_hyp_4022.le).trans hnum)
  · obtain ⟨hfin, h_ne_zero_hyp_1558⟩ :=
      convex_measure_le_lem_1324 h_le_hyp_11766 (by linarith) hLp h_step_hyp_34660 h_step_hyp_15570 hSR h_lt_hyp_1650 h_abs_le_hyp_180 val_fld_2864 hT'
    exact convex_measure_le_lem_500 h_le_hyp_4022 (by positivity)
      (norm_zmod_prop_of_prime_lem_2 c τ h_lt_hyp_2134.le hβ.le h_ne_zero_hyp_1558 (polynomial_rings_le_of_mvpoly_poly_lem_152 c))
      (norm_zmod_prop_of_prime_lem_2 c' τ h_lt_hyp_2134.le hβ.le h_ne_zero_hyp_1558 (polynomial_rings_le_of_mvpoly_poly_lem_152 c'))
      ((mul_le_mul_of_nonneg_right h_step_hyp_19300 h_le_hyp_4022.le).trans hfin)

end Corollaries
