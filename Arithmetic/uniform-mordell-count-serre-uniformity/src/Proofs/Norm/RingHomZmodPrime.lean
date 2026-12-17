module

public import Proofs.Norm.ZmodPrimeComplex2
import Proofs.ZMod.ZmodPrimeFinsetEqZero
import Proofs.Measure.MeasureIntegralEventually

@[expose] public section

namespace AuxNs3019

open Real UpperHalfPlane Finset MeasureIntegralNs25

private lemma complex_norm_lem_5 {p : ℕ} (τ : ℍ) (m : ℤ) :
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

private lemma aux_lem_93 {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p) (d : ZMod 48)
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
    have h_step_17377 : 48 * p / 2 = 24 * p := by omega
    rw [h_step_17377] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

private lemma of_zmod_coprime_lem {p : ℕ} (hcop : Nat.Coprime 48 p) {k m : ℤ}
    (h_step_17377 : (k : ZMod 48) = m) (hp : (k : ZMod p) = m) : (48 * p : ℤ) ∣ m - k := by
  have a := (ZMod.intCast_eq_intCast_iff_dvd_sub k m 48).1 h_step_17377
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub k m p).1 hp
  have hc : IsCoprime (48 : ℤ) (p : ℤ) := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) by norm_num]
    exact Nat.isCoprime_iff_coprime.2 hcop
  exact_mod_cast hc.mul_dvd (by exact_mod_cast a) b

private lemma complex_norm_le_of_zmod_lem {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p)
    (c : ZMod 48) (τ : ℍ) (hy : 1 ≤ τ.im) (x : ZMod p) (m : ℤ) (h_step_10586 : (m : ZMod 48) = c)
    (hmp : (m : ZMod p) = x) (hm : |m| ≤ 24 * p) :
    ‖zmodComplexExpDef c τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤
      3 * rexp (-(12 * π * p * τ.im)) := by
  set β := π * τ.im / (24 * p) with h_step_28129
  have h_step_40546 : (0 : ℝ) < p := by exact_mod_cast hp
  have hβ : 0 < β := by positivity
  set e : ℤ → ℂ := fun k => Complex.exp (2 * π * Complex.I * τ * k ^ 2 / (48 * p)) with he
  set f : ℤ → ℂ := fun k => if (k : ZMod 48) = c ∧ (k : ZMod p) = x then e k else 0 with hf
  have hu : zmodComplexExpDef c τ x = ∑' k, f k := rfl
  have aux_sym_8036 : ∀ k, ‖e k‖ = rexp (-β * k ^ 2) := fun k => complex_norm_lem_5 τ k
  set ρ := rexp (-β)
  have h_step_36804 : ρ < 1 := by
    have := Real.exp_lt_exp.2 (show -β < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hD : Summable (fun k : ℤ => ρ ^ k.natAbs) := (aux_lem_19179 (by positivity) h_step_36804).summable
  have aux_sym_875 : ∀ k, ‖f k‖ ≤ ρ ^ k.natAbs := by
    intro k
    simp only [hf]
    split_ifs
    · rw [aux_sym_8036]; exact aux_le_lem_150 hβ.le k
    · simp only [norm_zero]; positivity
  have aux_sym_6822 : Summable f := Summable.of_norm_bounded hD aux_sym_875
  have hfm : f m = e m := by simp [hf, h_step_10586, hmp]
  rw [hu, aux_sym_6822.tsum_eq_add_tsum_ite m, hfm, add_sub_cancel_left]
  set r := rexp (-(π * τ.im / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have aux_sym_4352 : r ≤ 1 / 2 := by
    have h1 : π / 2 + 1 ≤ rexp (π / 2) := by have := Real.add_one_le_exp (π / 2); linarith
    have h2 : rexp (π * τ.im / 2) ≥ rexp (π / 2) := by
      apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
    have h3 : r * rexp (π * τ.im / 2) = 1 := by
      simp only [r]; rw [← Real.exp_add]; simp
    have := Real.pi_gt_three
    nlinarith [Real.exp_pos (π * τ.im / 2)]
  have hg : ∀ k : ℤ, ‖if k = m then (0 : ℂ) else f k‖ ≤ r ^ (24 * p) * r ^ k.natAbs := by
    intro k
    split_ifs with aux_sym_9143
    · simp only [norm_zero]; positivity
    simp only [hf]
    split_ifs with hk
    · rw [aux_sym_8036]
      obtain ⟨h_step_2434, hkp⟩ := hk
      have hdvd := of_zmod_coprime_lem hcop (k := k) (m := m) (by rw [h_step_2434, h_step_10586]) (by rw [hkp, hmp])
      obtain ⟨j, hj⟩ := hdvd
      have hj0 : j ≠ 0 := by rintro rfl; apply aux_sym_9143; linarith
      have h_step_2692 : (24 * p : ℤ) ≤ |k| := by
        rcases abs_le.1 hm with ⟨hm1, aux_sym_3668⟩
        rcases lt_or_gt_of_ne hj0 with h | h
        · have : j ≤ -1 := by omega
          have : (48 * p : ℤ) * j ≤ -(48 * p) := by nlinarith
          rw [abs_of_pos (by nlinarith)]; linarith
        · have : (48 * p : ℤ) * j ≥ 48 * p := by nlinarith
          rw [abs_of_neg (by nlinarith)]; linarith
      have h_step_18227 : (24 * p : ℝ) ≤ |(k : ℝ)| := by
        have : ((24 * p : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h_step_2692
        push_cast at this; exact this
      rw [← pow_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h4 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      push_cast
      rw [h4, h2, h_step_28129]
      have hy0 : 0 < τ.im := by linarith
      set t := |(k : ℝ)|
      have key : 12 * (p : ℝ) * (24 * p + t) ≤ t ^ 2 := by nlinarith
      have hc : 0 < π * τ.im / (24 * p) := by positivity
      calc -(π * τ.im / (24 * ↑p)) * t ^ 2
          ≤ -(π * τ.im / (24 * ↑p)) * (12 * p * (24 * p + t)) := by nlinarith
        _ = (24 * ↑p + t) * -(π * τ.im / 2) := by field_simp; ring
    · simp only [norm_zero]; positivity
  have hr1 : r < 1 := by linarith
  have hsum := (aux_lem_19179 hr0 hr1).mul_left (r ^ (24 * p))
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

private def auxDef_3291 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma aux_le_lem_10175 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ auxDef_3291 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma aux_eq_lem_523 : auxDef_5059 = auxDef_3291 160 := rfl

private lemma aux_le_lem_5373 : 2 ^ 200 ≤ auxDef_5059 :=
  aux_eq_lem_523 ▸ aux_le_lem_10175 160 (by norm_num)

private lemma zmod_norm_le_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ} (J K : ℕ)
    (hJK : 48 * J ≤ K) (h_step_19372 : K < p) (hβ : 0 ≤ β) (h_step_23312 : β * (K : ℝ) ^ 2 ≤ 1) (hT : T ≤ 1 / 100)
    (aux_sym_8976 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖zmodComplexExpDef d τ x‖) :
    (J : ℝ) / 9 ≤ ∑ x : ZMod p, ‖zmodComplexExpDef d τ x‖ ^ 2 := by
  set g : ℕ → ZMod p := fun j => ((d.val + 48 * j : ℕ) : ZMod p)
  have h_step_37899 : d.val < 48 := ZMod.val_lt d
  have h_step_13601 : ∀ j ∈ range J, d.val + 48 * j < K := by
    intro j hj; rw [mem_range] at hj; omega
  have hinj : Set.InjOn g (range J) := by
    intro i hi j hj hij
    simp only [g] at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi' := h_step_13601 i hi
    have hj' := h_step_13601 j hj
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    omega
  have h_step_17377 : ((48 : ℕ) : ZMod 48) = 0 := ZMod.natCast_self 48
  have h_step_12338 : ∀ j ∈ range J, (1 : ℝ) / 9 ≤ ‖zmodComplexExpDef d τ (g j)‖ ^ 2 := by
    intro j hj
    have hlt := h_step_13601 j hj
    have h_step_42291 : (((d.val + 48 * j : ℕ) : ℤ) : ZMod 48) = d := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h_step_17377, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hcp : (((d.val + 48 * j : ℕ) : ℤ) : ZMod p) = g j := by
      rw [Int.cast_natCast]
    have habs : |((d.val + 48 * j : ℕ) : ℤ)| ≤ 24 * p := by
      rw [abs_of_nonneg (by positivity)]
      have : d.val + 48 * j ≤ 24 * p := by omega
      exact_mod_cast this
    have h1 := aux_sym_8976 (g j) _ h_step_42291 hcp habs
    have h2 : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ≤ K := by
        rw [Int.cast_natCast]; exact_mod_cast hlt.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h3 : -1 ≤ -β * ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 := by nlinarith
    have h4 := Real.exp_le_exp.2 h3
    have h5 := Real.exp_neg_one_gt_d9
    have aux_sym_10106 : (1 : ℝ) / 3 ≤ ‖zmodComplexExpDef d τ (g j)‖ := by linarith
    nlinarith
  calc (J : ℝ) / 9 = ∑ j ∈ range J, (1 : ℝ) / 9 := by simp; ring
    _ ≤ ∑ j ∈ range J, ‖zmodComplexExpDef d τ (g j)‖ ^ 2 := sum_le_sum h_step_12338
    _ = ∑ x ∈ (range J).image g, ‖zmodComplexExpDef d τ x‖ ^ 2 :=
        (sum_image (f := fun x => ‖zmodComplexExpDef d τ x‖ ^ 2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private lemma zmod_norm_le_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ}
    (h_step_51919 : 48 ≤ p) (hβ : 0 ≤ β) (hT : T ≤ rexp (-(2209 * β)) / 2)
    (aux_sym_8976 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖zmodComplexExpDef d τ x‖) :
    (rexp (-(2209 * β)) / 2) ^ 2 ≤ ∑ x : ZMod p, ‖zmodComplexExpDef d τ x‖ ^ 2 := by
  have h_step_37899 := ZMod.val_lt d
  have habs : |((d.val : ℕ) : ℤ)| ≤ 24 * p := by
    rw [abs_of_nonneg (by positivity)]
    have : d.val ≤ 24 * p := by omega
    exact_mod_cast this
  have h1 := aux_sym_8976 ((d.val : ℕ) : ZMod p) ((d.val : ℕ) : ℤ)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) (by rw [Int.cast_natCast]) habs
  have h2 : rexp (-(2209 * β)) ≤ rexp (-β * (((d.val : ℕ) : ℤ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.2
    have h_step_11858 : (((d.val : ℕ) : ℤ) : ℝ) ≤ 47 := by
      rw [Int.cast_natCast]; exact_mod_cast (by omega : d.val ≤ 47)
    have h0 : (0 : ℝ) ≤ (((d.val : ℕ) : ℤ) : ℝ) := by positivity
    have hsq : (((d.val : ℕ) : ℤ) : ℝ) ^ 2 ≤ 2209 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hβ]
  have h_step_4308 : 0 ≤ rexp (-(2209 * β)) / 2 := by positivity
  have h3 : rexp (-(2209 * β)) / 2 ≤ ‖zmodComplexExpDef d τ ((d.val : ℕ) : ZMod p)‖ := by linarith
  calc (rexp (-(2209 * β)) / 2) ^ 2 ≤ ‖zmodComplexExpDef d τ ((d.val : ℕ) : ZMod p)‖ ^ 2 :=
        pow_le_pow_left₀ h_step_4308 h3 2
    _ ≤ _ := single_le_sum (f := fun x => ‖zmodComplexExpDef d τ x‖ ^ 2) (fun _ _ => by positivity)
        (mem_univ _)

theorem aux_lem_1279 : zmodPrimeNormDef := by
  intro p _ τ a hp _ hyL aux_sym_4153 aux_sym_2090 hn c c' hc
  have h_step_9178 : 2 ^ 200 ≤ p := aux_le_lem_5373.trans hp
  clear hp
  have h_step_51919 : 48 < p := lt_of_lt_of_le (by norm_num) h_step_9178
  have hpp : p.Prime := Fact.out
  have hcop : Nat.Coprime 48 p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  obtain ⟨h_step_10886, h_step_10130, h_step_51472⟩ := sqrt_le_lem_54 p h_step_9178
  set S := Nat.sqrt (Nat.sqrt p) / 2
  have h_step_40546 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast h_step_9178
  have hp0 : (0 : ℝ) < p := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) 200]
  have hp1 : (1 : ℝ) ≤ p := by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := 200)]
  have h_step_42252 : (10 : ℝ) ^ 6 ≤ p := le_trans (by norm_num) h_step_40546
  set L := Real.log p with h_step_47527
  have hL : 138 ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ 200) ≤ L := Real.log_le_log (by positivity) h_step_40546
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hLp : L ≤ p := by have := Real.log_le_sub_one_of_pos hp0; linarith
  have h_step_14704 : 0 < L := by linarith
  set y := τ.im with h_step_11123
  have h_step_42570 : (138 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hy1 : 1 ≤ y := le_trans (by norm_num) (h_step_42570.trans hyL)
  have h_step_38758 : 16 * (S : ℝ) ^ 4 ≤ p := by exact_mod_cast h_step_10886
  have h_step_39900 : (p : ℝ) < 256 * (S : ℝ) ^ 4 := by exact_mod_cast h_step_10130
  have hSR : (10 : ℝ) ^ 14 ≤ S := by exact_mod_cast h_step_51472
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) h_step_51472
  set β := π * y / (24 * p) with h_step_28129
  have hβ : 0 < β := by positivity
  set T := 3 * rexp (-(12 * π * p * y)) with h_step_53689
  have hT' : T ≤ 18 / (p : ℝ) ^ 3 * rexp (-(π * y)) := aux_le_lem_8554 hp1 hy1
  have aux_sym_4786 : 0 ≤ T := by positivity
  have h_step_48826 : rexp (-(π * y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := Real.pi_pos; nlinarith
  have hTs := aux_le_lem_9003 h_step_42252 h_step_48826 aux_sym_4786 hT'
  have hrep : ∀ (d : ZMod 48) (x : ZMod p), ∃ r : ℤ,
      (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p :=
    fun d x => aux_lem_93 hcop (by omega) d x
  choose rep h_step_27809 h_step_31893 h_step_28958 using hrep
  have hsub : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p →
        ‖zmodComplexExpDef d τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤ T :=
    fun d x m h1 h2 h3 => complex_norm_le_of_zmod_lem hcop (by omega) d τ hy1 x m h1 h2 h3
  have aux_sym_10764 : ∀ (d : ZMod 48) (x : ZMod p),
      ‖zmodComplexExpDef d τ x‖ ≤ rexp (-β * (rep d x : ℝ) ^ 2) + T := by
    intro d x
    have h1 := hsub d x (rep d x) (h_step_27809 d x) (h_step_31893 d x) (h_step_28958 d x)
    have h2 := norm_sub_norm_le (zmodComplexExpDef d τ x)
      (Complex.exp (2 * π * Complex.I * τ * (rep d x : ℤ) ^ 2 / (48 * p)))
    rw [complex_norm_lem_5] at h2
    linarith
  have aux_sym_8976 : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p → rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖zmodComplexExpDef d τ x‖ := by
    intro d x m h1 h2 h3
    have h4 := hsub d x m h1 h2 h3
    have h5 := norm_sub_norm_le (Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)))
      (zmodComplexExpDef d τ x)
    rw [complex_norm_lem_5, norm_sub_rev] at h5
    linarith
  have h_step_41736 : ∀ d : ℤ, |d| < S → 16 * d ^ 4 ≤ p := by
    intro d hd
    have h1 : |d| ^ 4 ≤ (S : ℤ) ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd.le 4
    rw [Even.pow_abs (by decide)] at h1
    have h2 : 16 * (S : ℤ) ^ 4 ≤ p := by exact_mod_cast h_step_10886
    linarith
  set m : ZMod p → ℤ := fun x => rep c (a * x) with h_step_20199
  set m' : ZMod p → ℤ := fun x => rep c' x with h_step_54571
  have h_step_16059 : ∀ x, ((m x : ℤ) : ZMod p) = a * (m' x : ℤ) := by
    intro x; simp only [h_step_20199, h_step_54571, h_step_31893]
  have hsep : ∀ x ∈ (univ : Finset (ZMod p)), ∀ x' ∈ (univ : Finset (ZMod p)),
      |m x - m x'| < S → |m' x - m' x'| < S → x = x' := by
    intro x _ x' _ h1 h2
    have hd : (((m x - m x' : ℤ)) : ZMod p) = a * ((m' x - m' x' : ℤ) : ZMod p) := by
      push_cast; rw [h_step_16059 x, h_step_16059 x']; ring
    obtain ⟨-, h⟩ := eq_zero_of_zmod_prime_lem_2 p a aux_sym_4153 aux_sym_2090 hn _ _ hd
      (h_step_41736 _ h1) (h_step_41736 _ h2)
    have : m' x = m' x' := by linarith
    rw [← h_step_31893 c' x, ← h_step_31893 c' x']
    exact congrArg (fun r : ℤ => (r : ZMod p)) this
  have h_step_54295 : ∀ x, (S : ℝ) ^ 2 ≤ (m x : ℝ) ^ 2 + (m' x : ℝ) ^ 2 := by
    intro x
    have : (S : ℤ) ^ 2 ≤ (m x) ^ 2 + (m' x) ^ 2 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      have h1 : |m x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m' x)]) (by positivity)
      have h2 : |m' x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m x)]) (by positivity)
      obtain ⟨h3, -⟩ := eq_zero_of_zmod_prime_lem_2 p a aux_sym_4153 aux_sym_2090 hn _ _ (h_step_16059 x)
        (h_step_41736 _ h1) (h_step_41736 _ h2)
      apply hc
      rw [← h_step_27809 c (a * x)]
      have : rep c (a * x) = 0 := h3
      rw [this, Int.cast_zero]
    exact_mod_cast this
  have hN : ∀ x ∈ (univ : Finset (ZMod p)), (m x).natAbs ≤ 24 * p ∧ (m' x).natAbs ≤ 24 * p := by
    intro x _
    constructor
    · have := h_step_28958 c (a * x); rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · have := h_step_28958 c' x; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have h_step_37676 := sum_le_of_finset_lem_87 univ m m' hS0 hβ (24 * p) hN hsep (fun x _ => h_step_54295 x)
  have hv1 : ∀ r : ℤ, rexp (-β * (r : ℝ) ^ 2) ≤ 1 := fun r => by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (r : ℝ); nlinarith
  have h_step_17066 : ∑ x : ZMod p, ‖zmodComplexExpDef c τ (a * x)‖ * ‖zmodComplexExpDef c' τ x‖ ≤
      ∑ x : ZMod p, rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * p * T := by
    have h : ∀ x : ZMod p, ‖zmodComplexExpDef c τ (a * x)‖ * ‖zmodComplexExpDef c' τ x‖ ≤
        rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T := by
      intro x
      have h1 := aux_sym_10764 c (a * x)
      have h2 := aux_sym_10764 c' x
      have e1 := hv1 (m x)
      have e2 := hv1 (m' x)
      have p1 := Real.exp_pos (-β * (m x : ℝ) ^ 2)
      have p2 := Real.exp_pos (-β * (m' x : ℝ) ^ 2)
      have aux_sym_9572 := hTs.2
      calc ‖zmodComplexExpDef c τ (a * x)‖ * ‖zmodComplexExpDef c' τ x‖
          ≤ (rexp (-β * (m x : ℝ) ^ 2) + T) * (rexp (-β * (m' x : ℝ) ^ 2) + T) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    calc _ ≤ ∑ x : ZMod p, (rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T) :=
          sum_le_sum fun x _ => h x
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have h_step_30547 : β * (24 * p) = π * y := by rw [h_step_28129]; field_simp
  have h_step_49122 : (0 : ℝ) < S := by exact_mod_cast hS0
  rcases le_or_gt β (1 / 10 ^ 4) with h_step_9443 | h_step_13748
  · obtain ⟨r, hr0, h_step_22231⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = β :=
      ⟨√β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩
    have hr : r ≤ 1 / 100 := by
      by_contra h
      have h1 : (1 / 100 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) two_ne_zero
      norm_num at h1 h_step_9443
      linarith
    have h_step_50125 : 100 ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hr0]; norm_num; linarith
    set K := ⌊r⁻¹⌋₊
    have hK1 : (K : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
    have hK2 : r⁻¹ - 1 < K := Nat.sub_one_lt_floor _
    set J := K / 48
    have hJK : 48 * J ≤ K := Nat.mul_div_le K 48
    have aux_sym_5952 : r⁻¹ / 96 ≤ (J : ℝ) := by
      have h1 : K < 48 * (J + 1) := by omega
      have h2 : (K : ℝ) < 48 * ((J : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have h_step_12771 : r⁻¹ ≤ r⁻¹ ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have h_step_44835 : β * r⁻¹ ^ 2 = 1 := by rw [← h_step_22231]; field_simp
    have h_step_23312 : β * (K : ℝ) ^ 2 ≤ 1 := by
      have : (K : ℝ) ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
      calc β * (K : ℝ) ^ 2 ≤ β * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left this hβ.le
        _ = 1 := h_step_44835
    have h_step_19372 : K < p := by
      have h_step_35764 : (8 : ℝ) ≤ y := le_trans (by norm_num) (h_step_42570.trans hyL)
      have h1 : (K : ℝ) * β ≤ 1 := by
        calc (K : ℝ) * β ≤ r⁻¹ ^ 2 * β := mul_le_mul_of_nonneg_right (hK1.trans h_step_12771) hβ.le
          _ = 1 := by rw [mul_comm]; exact h_step_44835
      have h2 : 1 < (p : ℝ) * β := by
        have h4 := mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith : (0 : ℝ) < y)
        have h5 : β * (24 * p) = 24 * ((p : ℝ) * β) := by ring
        linarith
      have h3 : (K : ℝ) < p := lt_of_mul_lt_mul_right (by linarith) hβ.le
      exact_mod_cast h3
    have hnum := aux_le_lem_8398 h_step_42252 hL hLp hyL h_step_30547 hr0 h_step_22231 hr h_step_49122 h_step_39900 h_step_37676 aux_sym_4786
      hTs.1 aux_sym_5952
    exact aux_le_lem_1213 h_step_14704 (by positivity)
      (zmod_norm_le_of_prime_lem_5 c τ J K hJK h_step_19372 hβ.le h_step_23312 hTs.2 (aux_sym_8976 c))
      (zmod_norm_le_of_prime_lem_5 c' τ J K hJK h_step_19372 hβ.le h_step_23312 hTs.2 (aux_sym_8976 c'))
      ((mul_le_mul_of_nonneg_right h_step_17066 h_step_14704.le).trans hnum)
  · obtain ⟨hfin, h_step_42701⟩ :=
      aux_le_lem_3294 h_step_42252 (by linarith) hLp h_step_30547 h_step_13748 hSR h_step_39900 h_step_37676 aux_sym_4786 hT'
    exact aux_le_lem_1213 h_step_14704 (by positivity)
      (zmod_norm_le_of_prime_lem_6 c τ h_step_51919.le hβ.le h_step_42701 (aux_sym_8976 c))
      (zmod_norm_le_of_prime_lem_6 c' τ h_step_51919.le hβ.le h_step_42701 (aux_sym_8976 c'))
      ((mul_le_mul_of_nonneg_right h_step_17066 h_step_14704.le).trans hfin)

end AuxNs3019
