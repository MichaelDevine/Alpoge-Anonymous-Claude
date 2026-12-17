module
public import Proofs.Norm.ZmodPrimeComplex3

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real UpperHalfPlane AuxNs3019
open scoped Classical

namespace AuxNs2312

private lemma exp_le_lem_74 {x : ℝ} (hx : 1 ≤ x) : exp (-x) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
  linarith

private lemma exp_le_lem_273 (κ : ℝ) (hκ : 0 < κ) (N : ℕ) (hr : exp (-(κ * N / 2)) ≤ 1 / 2) :
    Summable (fun m : ℤ => if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ∧
      ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ 4 * exp (-(κ * N ^ 2 / 2)) := by
  set r := exp (-(κ * N / 2)) with h_step_7004
  set C := exp (-(κ * N ^ 2 / 2)) with h_step_18410
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by linarith
  have aux_sym_9176 : 0 ≤ C := (Real.exp_pos _).le
  have h_step_39632 : Summable (fun n : ℕ => C * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have h_step_54884 : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
    (h_step_39632.comp_injective (add_left_injective 1) : _)
  have hh : Summable (fun m : ℤ => C * r ^ m.natAbs) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa using h_step_39632
    · refine h_step_54884.congr (fun n => ?_)
      congr 2
  have hle : ∀ m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ C * r ^ m.natAbs := by
    intro m
    split_ifs with hm
    · rw [h_step_7004, h_step_18410, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have ha : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [ha]
      have hN : (N : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
      have hsq : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
      have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [hsq]
      nlinarith [mul_le_mul_of_nonneg_left hN hκ.le, mul_le_mul_of_nonneg_left hN aux_sym_6804,
        mul_le_mul_of_nonneg_left hN (abs_nonneg (m : ℝ))]
    · exact mul_nonneg aux_sym_9176 (pow_nonneg hr0 _)
  have aux_sym_2555 : ∀ m : ℤ, 0 ≤ (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) := by
    intro m; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hs := Summable.of_nonneg_of_le aux_sym_2555 hle hh
  refine ⟨hs, ?_⟩
  calc ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0)
      ≤ ∑' m : ℤ, C * r ^ m.natAbs := hs.tsum_le_tsum hle hh
    _ = ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ (n + 1) := by
        rw [tsum_of_nat_of_neg_add_one]
        · congr 1
        · simpa using h_step_39632
        · exact h_step_54884.congr (fun n => by congr 2)
    _ ≤ ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ n := by
        refine add_le_add le_rfl ?_
        exact h_step_54884.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)) aux_sym_9176) h_step_39632
    _ = 2 * (C * (1 - r)⁻¹) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
    _ ≤ 4 * C := by
        have h1 : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith


private lemma norm_lem_20 (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma aux_sym_6208 {p : ℕ} (hp : p.Prime) (h_step_40367 : 100 ≤ p) {m m' : ℤ}
    (h_step_17377 : (m : ZMod 48) = m') (aux_sym_6094 : (m : ZMod p) = m') : m = m' ∨ 48 * (p : ℤ) ≤ |m - m'| := by
  have hcop : IsCoprime (48 : ℤ) p := by
    have h : Nat.Coprime 48 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega))
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h
  have h_step_46363 : (48 : ℤ) ∣ m' - m := by exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub m m' 48).1 h_step_17377
  have dp : (p : ℤ) ∣ m' - m := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' p).1 aux_sym_6094
  obtain ⟨k, hk⟩ := hcop.mul_dvd h_step_46363 dp
  rcases eq_or_ne k 0 with rfl | aux_sym_6142
  · left; linarith
  · right
    have h1 : 1 ≤ |k| := Int.one_le_abs aux_sym_6142
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rw [show m - m' = -(48 * p * k) by linarith, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 48 * p)]
    nlinarith

private lemma zmod_norm_le_of_prime_lem {p : ℕ} [hpf : Fact p.Prime] (h_step_40367 : 100 ≤ p) (c : ZMod 48) (τ : ℍ)
    (hy : 4 / 5 ≤ τ.im) (m₀ : ℤ) (hc : (m₀ : ZMod 48) = c) (hm : |m₀| ≤ 12 * p) :
    9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m₀ ^ 2) ≤ ‖zmodComplexExpDef c τ (m₀ : ZMod p)‖ := by
  set β := 2 * π * τ.im / (48 * p) with hβ
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast h_step_40367
  have h_step_45916 : 0 < β := by rw [hβ]; have := Real.pi_pos; positivity
  have h_step_42089 : β * p = π * τ.im / 24 := by rw [hβ]; field_simp; ring
  set f : ℤ → ℂ := fun m => if (m : ZMod 48) = c ∧ (m : ZMod p) = (m₀ : ZMod p) then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0 with hf
  have hθ : zmodComplexExpDef c τ (m₀ : ZMod p) = ∑' m, f m := rfl
  set g : ℤ → ℝ := fun m => if ((36 * p : ℕ) : ℤ) ≤ |m| then exp (-β * m ^ 2) else 0 with hg
  have hr : exp (-(β * ((36 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply exp_le_lem_74
    push_cast
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := exp_le_lem_273 β h_step_45916 (36 * p) hr
  have hbound : ∀ m, ‖(if m = m₀ then 0 else f m)‖ ≤ g m := by
    intro m
    have hg0 : 0 ≤ g m := by
      rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    by_cases hmm : m = m₀
    · simpa [hmm] using hg0
    simp only [hmm, ↓reduceIte]
    rw [hf]
    dsimp only
    split_ifs with h_step_28198
    · rcases aux_sym_6208 hpf.out h_step_40367 (h_step_28198.1.trans hc.symm) h_step_28198.2 with h | h
      · exact absurd h hmm
      · have h_step_48463 : ((36 * p : ℕ) : ℤ) ≤ |m| := by
          push_cast
          have h3 := abs_sub_le m 0 m₀
          simp only [sub_zero, zero_sub, abs_neg] at h3
          linarith
        rw [hg]
        dsimp only
        simp only [h_step_48463, ↓reduceIte]
        rw [norm_lem_20]
    · simpa using hg0
  have aux_sym_10045 : Summable (Function.update f m₀ 0) := by
    refine Summable.of_norm_bounded hgs (fun m => ?_)
    rw [Function.update_apply]
    exact hbound m
  have hsplit := aux_sym_10045.tsum_eq_add_tsum_ite' m₀
  have hfm : f m₀ = Complex.exp (2 * π * Complex.I * τ * m₀ ^ 2 / (48 * p)) := by
    rw [hf]; dsimp only; simp only [hc, and_self, ↓reduceIte]
  have h_step_6275 : ‖∑' m, (if m = m₀ then 0 else f m)‖ ≤ 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) := by
    have hsn : Summable (fun m => ‖(if m = m₀ then 0 else f m)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
    calc _ ≤ ∑' m, ‖(if m = m₀ then 0 else f m)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m, g m := hsn.tsum_le_tsum hbound hgs
      _ ≤ _ := hgt
  have h_step_7688 : ‖f m₀‖ = exp (-β * m₀ ^ 2) := by rw [hfm, norm_lem_20]
  have aux_sym_3668 : (m₀ : ℝ) ^ 2 ≤ 144 * (p : ℝ) ^ 2 := by
    have h' : |(m₀ : ℝ)| ≤ 12 * p := by exact_mod_cast hm
    have := sq_abs (m₀ : ℝ)
    nlinarith [abs_nonneg (m₀ : ℝ)]
  have htail : 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) ≤ 1 / 10 * exp (-β * m₀ ^ 2) := by
    push_cast
    set X := β * (p : ℝ) ^ 2 with hX
    have h_step_27857 : 10 ≤ X := by
      rw [hX, show β * (p : ℝ) ^ 2 = (β * p) * p by ring, h_step_42089,
        show π * τ.im / 24 * p = π * (τ.im * p) / 24 by ring]
      have h1 : 80 ≤ τ.im * p := by nlinarith
      have h2 : 240 ≤ π * (τ.im * p) := by nlinarith [Real.pi_gt_three]
      linarith
    have e1 : exp (-(β * (36 * (p : ℝ)) ^ 2 / 2)) = exp (-(648 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-(144 * X)) ≤ exp (-β * m₀ ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have aux_sym_7858 : exp (-(144 * X)) = exp (504 * X) * exp (-(648 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have aux_sym_755 := Real.add_one_le_exp (504 * X)
    have aux_sym_6595 := Real.exp_pos (-(648 * X))
    rw [e1]
    nlinarith
  rw [hθ, hsplit, ← h_step_7688]
  have h_step_35581 : ‖f m₀‖ ≤ ‖f m₀ + ∑' m, (if m = m₀ then 0 else f m)‖ +
      ‖∑' m, (if m = m₀ then 0 else f m)‖ := by
    simpa using norm_add_le (f m₀ + ∑' m, (if m = m₀ then 0 else f m))
      (-∑' m, (if m = m₀ then 0 else f m))
  rw [h_step_7688] at h_step_35581 ⊢
  linarith

end AuxNs2312

open AuxNs2312 in
theorem aux_lem_19666 : AuxNs2312 := by
  intro p hpf c τ h_step_40367 hτ
  have hy : 4 / 5 ≤ τ.im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have h0 := τ.im_pos
    nlinarith
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast h_step_40367
  set β' := 4 * π * τ.im / (48 * p) with hβ'
  have h_step_28917 : 0 < β' := by rw [hβ']; have := Real.pi_pos; have := τ.im_pos; positivity
  have h_step_31507 : β' * p = π * τ.im / 12 := by rw [hβ']; field_simp; ring
  have hpy : 240 ≤ π * (τ.im * p) := by
    have h1 : 80 ≤ τ.im * p := by nlinarith
    nlinarith [Real.pi_gt_three]
  set S : Finset ℤ := (Finset.Icc (-(12 * p : ℤ)) (12 * p)).filter (fun m => (m : ZMod 48) = c)
    with hS
  set g : ℤ → ℝ := fun m => if ((12 * p : ℕ) : ℤ) ≤ |m| then exp (-β' * m ^ 2) else 0 with hg
  have hr : exp (-(β' * ((12 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply exp_le_lem_74
    push_cast
    rw [show β' * (12 * p) / 2 = 6 * (β' * p) by ring, h_step_31507]
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := exp_le_lem_273 β' h_step_28917 (12 * p) hr
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  set F : ℤ → ℝ := fun m => (if m ∈ S then exp (-β' * m ^ 2) else 0) + g m with hF
  have h_step_53374 : Summable (fun m : ℤ => if m ∈ S then exp (-β' * m ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hm])
  have hFs : Summable F := h_step_53374.add hgs
  have hF0 : ∀ m, 0 ≤ F m := fun m => by
    rw [hF]; dsimp only
    have := hg0 m
    split_ifs <;> [have := Real.exp_pos (-β' * m ^ 2); skip] <;> linarith
  set i : ℤ → ℤ := fun k => (c.val : ℤ) + 48 * k with hi
  have hinj : Function.Injective i := fun a b h => by simp only [hi] at h; omega
  have aux_sym_2202 : ∀ k : ℤ, exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2) ≤ F (i k) := by
    intro k
    have hcast : ((i k : ℤ) : ℝ) = (c.val : ℝ) + 48 * k := by simp [hi]
    have aux_sym_3024 : ((i k : ℤ) : ZMod 48) = c := by
      have h1 : ((i k : ℤ) : ZMod 48) = ((c.val : ℤ) : ZMod 48) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 48).2 ⟨-k, by simp only [hi]; push_cast; ring⟩
      rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hF]
    dsimp only
    rw [← hcast]
    by_cases hk : |i k| ≤ 12 * p
    · have hmem : i k ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨abs_le.1 hk, aux_sym_3024⟩
      simp only [hmem, ↓reduceIte]
      linarith [hg0 (i k)]
    · have h_step_33970 : ((12 * p : ℕ) : ℤ) ≤ |i k| := by push_cast; linarith
      have hgi : g (i k) = exp (-β' * ((i k : ℤ) : ℝ)  ^ 2) := by
        rw [hg]; dsimp only; simp only [h_step_33970, ↓reduceIte]
      rw [hgi]
      split_ifs <;> [have := Real.exp_pos (-β' * ((i   k : ℤ) : ℝ) ^ 2); skip] <;> linarith
  have aux_sym_1427 : Summable (fun k : ℤ => exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) aux_sym_2202 (hFs.comp_injective hinj)
  have hG : zmodExpSumDef c β' ≤ ∑ m ∈ S, exp (-β' * m ^ 2) + ∑' m, g m := by
    have h1 : zmodExpSumDef c β' ≤ ∑' m, F m :=
      Summable.tsum_le_tsum_of_inj i hinj (fun m _ => hF0 m) aux_sym_2202 aux_sym_1427 hFs
    have h2 : (∑ m ∈ S, if m ∈ S then exp (-β' * (m : ℝ) ^ 2) else 0) =
        ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun m hm => by simp only [hm, ↓reduceIte])
    rw [hF, h_step_53374.tsum_add hgs, tsum_eq_sum (s := S) (fun m hm => by simp [hm]), h2] at h1
    exact h1
  have h_step_13127 : (c.val : ℤ) ∈ S := by
    have := ZMod.val_lt c
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h_step_37854 : ∀ m ∈ S, 0 ≤ exp (-β' * (m : ℝ) ^ 2) := fun m _ => (Real.exp_pos _).le
  have hcle : exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) ≤ ∑ m ∈ S, exp (-β' * m ^ 2) :=
    Finset.single_le_sum h_step_37854 h_step_13127
  have htail : ∑' m, g m ≤ 1 / 10 * exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) := by
    refine hgt.trans ?_
    push_cast
    set X := β' * (p : ℝ) ^ 2 with hX
    have h_step_38394 : 20 ≤ X := by
      rw [hX, show β' * (p : ℝ) ^ 2 = (β' * p) * p by ring, h_step_31507,
        show π * τ.im / 12 * p = π * (τ.im * p) / 12 by ring]
      linarith
    have h_step_8070 : ((c.val : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have := ZMod.val_lt c
      have h' : ((c.val : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : c.val ≤ p)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
    have e1 : exp (-(β' * (12 * (p : ℝ)) ^ 2 / 2)) = exp (-(72 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-X) ≤ exp (-β' * ((c.val : ℕ) : ℝ) ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have aux_sym_7858 : exp (-X) = exp (71 * X) * exp (-(72 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have aux_sym_755 := Real.add_one_le_exp (71 * X)
    have aux_sym_6595 := Real.exp_pos (-(72 * X))
    rw [e1]
    nlinarith
  have h_step_12338 : ∀ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2) ≤
      ‖zmodComplexExpDef c τ ((m : ℤ) : ZMod p)‖ ^ 2 := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    have h := zmod_norm_le_of_prime_lem h_step_40367 c τ hy m hm.2 (abs_le.2 hm.1)
    have hsq : 81 / 100 * exp (-β' * (m : ℝ) ^ 2) =
        (9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m ^ 2)) ^ 2 := by
      rw [mul_pow, sq (exp _), ← Real.exp_add, hβ']
      congr 1 <;> [norm_num; ring_nf]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) h 2
  have h_step_20251 : Set.InjOn (fun m : ℤ => (m : ZMod p)) S := by
    intro x hx y hy' hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy'
    rcases aux_sym_6208 hpf.out h_step_40367 (hx.2.trans hy'.2.symm) hxy with h | h
    · exact h
    · exfalso
      rcases le_abs'.1 h with h' | h' <;> omega
  have hA : 81 / 100 * ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) ≤
      ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2)
        ≤ ∑ m ∈ S, ‖zmodComplexExpDef c τ ((m : ℤ) : ZMod p)‖ ^ 2 := Finset.sum_le_sum h_step_12338
      _ = ∑ x ∈ S.image (fun m : ℤ => (m : ZMod p)), ‖zmodComplexExpDef c τ x‖ ^ 2 :=
          (Finset.sum_image (f := fun x => ‖zmodComplexExpDef c τ x‖ ^ 2) h_step_20251).symm
      _ ≤ ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
  have hsum : 0 ≤ ∑ x : ZMod p, ‖zmodComplexExpDef c τ x‖ ^ 2 := by positivity
  linarith


end aux_sym_5167.AuxNs105.aux_sym_66
