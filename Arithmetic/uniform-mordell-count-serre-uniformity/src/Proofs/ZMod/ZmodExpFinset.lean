module
public import Proofs.Norm.ZmodPrimeComplex3

public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Real Finset

private lemma exp_lem_48 {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 < β) :
    Summable (fun n : ℕ => exp (-β * (x + 48 * n) ^ 2)) := by
  have aux_sym_1386 : exp (-(48 * β)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (exp_pos _).le aux_sym_1386)
  rw [← Real.exp_nat_mul]
  apply exp_le_exp.mpr
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hx aux_sym_1930, mul_nonneg hβ.le (mul_nonneg hx aux_sym_1930), mul_nonneg hβ.le hx,
    mul_nonneg hβ.le (sq_nonneg x), mul_le_mul_of_nonneg_left hn hβ.le]

private lemma exp_sum_le_lem_11 {y : ℝ} (hy : 0 < y) :
    Summable (fun u : ℤ => exp (-(y ^ 2) * (u : ℝ) ^ 2)) ∧
      ∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2) ≤ 1 + 6 / y := by
  have aux_sym_2439 : 0 ≤ exp (-y) := (exp_pos _).le
  have aux_sym_1386 : exp (-y) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have aux_sym_2202 : ∀ n : ℕ, exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) ≤ exp (1 / 4) * exp (-y) * exp (-y) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (y * ((n : ℝ) + 1) - 1 / 2)]
  have h_step_16894 : Summable (fun n : ℕ => exp (1 / 4) * exp (-y) * exp (-y) ^ n) :=
    (summable_geometric_of_lt_one aux_sym_2439 aux_sym_1386).mul_left _
  have hs : Summable (fun n : ℕ => exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) aux_sym_2202 h_step_16894
  have hT : ∑' n : ℕ, exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) ≤ 3 / y := by
    calc ∑' n : ℕ, exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2)
        ≤ ∑' n : ℕ, exp (1 / 4) * exp (-y) * exp (-y) ^ n := Summable.tsum_le_tsum aux_sym_2202 hs h_step_16894
      _ = exp (1 / 4) * (exp (-y) / (1 - exp (-y))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one aux_sym_2439 aux_sym_1386, div_eq_mul_inv (exp (-y)), mul_assoc]
      _ ≤ 3 * (1 / y) := by
          have h1 : y + 1 ≤ exp y := by linarith [Real.add_one_le_exp y]
          have h2 : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
          have h3 : exp (-y) / (1 - exp (-y)) ≤ 1 / y := by
            rw [div_le_div_iff₀ (by linarith) hy]
            nlinarith [mul_le_mul_of_nonneg_right h1 aux_sym_2439]
          have h4 : exp (1 / 4) ≤ 3 := by
            have := Real.exp_one_lt_d9
            have : exp (1 / 4) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
            linarith
          exact mul_le_mul h4 h3 (div_nonneg aux_sym_2439 (by linarith)) (by norm_num)
      _ = 3 / y := by ring
  have aux_sym_1276 : Summable (fun n : ℕ => exp (-(y ^ 2) * (((n : ℤ) : ℝ)) ^ 2)) := by
    refine (summable_nat_add_iff 1).mp ?_
    have e : (fun n : ℕ => exp (-(y ^ 2) * ((((n + 1 : ℕ) : ℤ) : ℝ)) ^ 2)) =
        fun n : ℕ => exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) := by
      funext n; push_cast; rfl
    rw [e]; exact hs
  have hneg : Summable (fun n : ℕ => exp (-(y ^ 2) * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2)) := by
    have e : (fun n : ℕ => exp (-(y ^ 2) * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2)) =
        fun n : ℕ => exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) := by
      funext n; push_cast; rw [neg_sq]
    rw [e]; exact hs
  refine ⟨Summable.of_nat_of_neg_add_one aux_sym_1276 hneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun u : ℤ => exp (-(y ^ 2) * (u : ℝ) ^ 2)) aux_sym_1276 hneg,
    aux_sym_1276.tsum_eq_zero_add]
  have e1 : ∑' n : ℕ, exp (-(y ^ 2) * ((((n + 1 : ℕ) : ℤ) : ℝ)) ^ 2) =
      ∑' n : ℕ, exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) :=
    tsum_congr fun n => by push_cast; rfl
  have e2 : ∑' n : ℕ, exp (-(y ^ 2) * (((-((n : ℤ) + 1)) : ℤ) : ℝ) ^ 2) =
      ∑' n : ℕ, exp (-(y ^ 2) * ((n : ℝ) + 1) ^ 2) :=
    tsum_congr fun n => by push_cast; rw [neg_sq]
  have e0 : exp (-(y ^ 2) * ((((0 : ℕ) : ℤ) : ℝ)) ^ 2) = 1 := by simp
  rw [e1, e2, e0]
  have : (6 : ℝ) / y = 2 * (3 / y) := by ring
  linarith

private lemma aux_le_lem_1871 {x β y : ℝ} (hx : 0 ≤ x) (hβ : 0 < β) (hy : y ^ 2 = 2304 * β) (s t : ℕ) :
    exp (-β * (x + 48 * s) ^ 2) * exp (-β * (x + 48 * t) ^ 2) ≤
      (exp (-(2 * β) * (x + 48 * s) ^ 2) + exp (-(2 * β) * (x + 48 * t) ^ 2)) *
        exp (-(y ^ 2) * ((t : ℝ) - s) ^ 2) := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hgs := exp_pos (-(2 * β) * (x + 48 * s) ^ 2)
  have hgt := exp_pos (-(2 * β) * (x + 48 * t) ^ 2)
  rw [← exp_add, hy]
  rcases le_total (s : ℝ) t with hst | hst
  · calc exp (-β * (x + 48 * s) ^ 2 + -β * (x + 48 * t) ^ 2)
        ≤ exp (-(2 * β) * (x + 48 * s) ^ 2 + -(2304 * β) * ((t : ℝ) - s) ^ 2) := by
          apply exp_le_exp.mpr
          nlinarith [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hst)) (by positivity : 0 ≤ x + 48 * s)]
      _ = exp (-(2 * β) * (x + 48 * s) ^ 2) * exp (-(2304 * β) * ((t : ℝ) - s) ^ 2) := exp_add _ _
      _ ≤ _ := by gcongr; linarith
  · calc exp (-β * (x + 48 * s) ^ 2 + -β * (x + 48 * t) ^ 2)
        ≤ exp (-(2 * β) * (x + 48 * t) ^ 2 + -(2304 * β) * ((t : ℝ) - s) ^ 2) := by
          apply exp_le_exp.mpr
          nlinarith [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr hst)) (by positivity : 0 ≤ x + 48 * t)]
      _ = exp (-(2 * β) * (x + 48 * t) ^ 2) * exp (-(2304 * β) * ((t : ℝ) - s) ^ 2) := exp_add _ _
      _ ≤ _ := by gcongr; linarith

private lemma sum_le_lem_90 {y : ℝ} (hW : Summable (fun u : ℤ => exp (-(y ^ 2) * (u : ℝ) ^ 2)))
    (N s : ℕ) :
    ∑ t ∈ range N, exp (-(y ^ 2) * ((t : ℝ) - s) ^ 2) ≤ ∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2) := by
  have hinj : Set.InjOn (fun t : ℕ => (t : ℤ) - s) ↑(range N) := by
    intro a _ b _ h
    simpa using h
  calc ∑ t ∈ range N, exp (-(y ^ 2) * ((t : ℝ) - s) ^ 2)
      = ∑ u ∈ (range N).image (fun t : ℕ => (t : ℤ) - s), exp (-(y ^ 2) * (u : ℝ) ^ 2) := by
        rw [sum_image hinj]
        push_cast
        rfl
    _ ≤ _ := Summable.sum_le_tsum _ (fun _ _ => (exp_pos _).le) hW

private lemma exp_sum_le_lem_17 {x β y : ℝ} (hx : 0 ≤ x) (hβ : 0 < β) (hy : y ^ 2 = 2304 * β)
    (hW : Summable (fun u : ℤ => exp (-(y ^ 2) * (u : ℝ) ^ 2))) :
    (∑' n : ℕ, exp (-β * (x + 48 * n) ^ 2)) ^ 2 ≤
      2 * (∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2)) *
        ∑' n : ℕ, exp (-(2 * β) * (x + 48 * n) ^ 2) := by
  have h_step_30850 : 0 ≤ ∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2) := tsum_nonneg fun _ => (exp_pos _).le
  have hg := exp_lem_48 hx (by linarith : 0 < 2 * β)
  have hfin : ∀ N : ℕ, (∑ s ∈ range N, exp (-β * (x + 48 * s) ^ 2)) ^ 2 ≤
      2 * (∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2)) *
        ∑ s ∈ range N, exp (-(2 * β) * (x + 48 * s) ^ 2) := by
    intro N
    rw [sq, sum_mul_sum]
    calc ∑ s ∈ range N, ∑ t ∈ range N, exp (-β * (x + 48 * s) ^ 2) * exp (-β * (x + 48 * t) ^ 2)
        ≤ ∑ s ∈ range N, ∑ t ∈ range N, (exp (-(2 * β) * (x + 48 * s) ^ 2) +
            exp (-(2 * β) * (x + 48 * t) ^ 2)) * exp (-(y ^ 2) * ((t : ℝ) - s) ^ 2) :=
          sum_le_sum fun s _ => sum_le_sum fun t _ => aux_le_lem_1871 hx hβ hy s t
      _ = ∑ s ∈ range N, exp (-(2 * β) * (x + 48 * s) ^ 2) *
              ∑ t ∈ range N, exp (-(y ^ 2) * ((t : ℝ) - s) ^ 2) +
            ∑ t ∈ range N, exp (-(2 * β) * (x + 48 * t) ^ 2) *
              ∑ s ∈ range N, exp (-(y ^ 2) * ((s : ℝ) - t) ^ 2) := by
          simp only [add_mul, sum_add_distrib, mul_sum]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
          rw [show ((t : ℝ) - s) ^ 2 = ((s : ℝ) - t) ^ 2 by ring]
      _ ≤ ∑ s ∈ range N, exp (-(2 * β) * (x + 48 * s) ^ 2) *
              ∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2) +
            ∑ t ∈ range N, exp (-(2 * β) * (x + 48 * t) ^ 2) *
              ∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2) := by
          gcongr with s _ t _
          · exact sum_le_lem_90 hW N s
          · exact sum_le_lem_90 hW N t
      _ = _ := by rw [← sum_mul]; ring
  have hS : ∑' n : ℕ, exp (-β * (x + 48 * n) ^ 2) ≤
      √(2 * (∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2)) *
        ∑' n : ℕ, exp (-(2 * β) * (x + 48 * n) ^ 2)) := by
    refine Real.tsum_le_of_sum_range_le (fun _ => (exp_pos _).le) fun N => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ((hfin N).trans ?_))
    gcongr
    exact Summable.sum_le_tsum _ (fun _ _ => (exp_pos _).le) hg
  calc (∑' n : ℕ, exp (-β * (x + 48 * n) ^ 2)) ^ 2
      ≤ (√(2 * (∑' u : ℤ, exp (-(y ^ 2) * (u : ℝ) ^ 2)) *
          ∑' n : ℕ, exp (-(2 * β) * (x + 48 * n) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (tsum_nonneg fun _ => (exp_pos _).le) hS 2
    _ = _ := Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two h_step_30850)
        (tsum_nonneg fun _ => (exp_pos _).le))

private lemma exp_sum_eq_of_zmod_lem (c : ZMod 48) {β : ℝ} (hβ : 0 < β) :
    zmodExpSumDef c β = ∑' n : ℕ, exp (-β * ((c.val : ℝ) + 48 * n) ^ 2) +
      ∑' n : ℕ, exp (-β * ((48 - c.val : ℝ) + 48 * n) ^ 2) := by
  have hc : (c.val : ℝ) < 48 := by exact_mod_cast ZMod.val_lt c
  have h1 := exp_lem_48 (Nat.cast_nonneg c.val) hβ
  have h2 := exp_lem_48 (x := 48 - (c.val : ℝ)) (by linarith) hβ
  have e1 : (fun n : ℕ => exp (-β * ((c.val : ℝ) + 48 * ((n : ℤ) : ℝ)) ^ 2)) =
      fun n : ℕ => exp (-β * ((c.val : ℝ) + 48 * n) ^ 2) := by
    funext n; push_cast; rfl
  have e2 : (fun n : ℕ => exp (-β * ((c.val : ℝ) + 48 * (((-((n : ℤ) + 1)) : ℤ) : ℝ)) ^ 2)) =
      fun n : ℕ => exp (-β * ((48 - c.val : ℝ) + 48 * n) ^ 2) := by
    funext n; push_cast; congr 1; ring
  unfold zmodExpSumDef
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => exp (-β * ((c.val : ℝ) + 48 * k) ^ 2))
    (by rw [e1]; exact h1) (by rw [e2]; exact h2)]
  simp only [e1, e2]

theorem aux_lem_17636 : zmodDef_239 := by
  intro c β hβ
  have hc : (c.val : ℝ) < 48 := by exact_mod_cast ZMod.val_lt c
  have hx1 : (0 : ℝ) ≤ c.val := Nat.cast_nonneg _
  have hx2 : (0 : ℝ) ≤ 48 - c.val := by linarith
  have aux_sym_8090 : 0 < √β := Real.sqrt_pos.mpr hβ
  have hy0 : 0 < 48 * √β := by positivity
  have hy : (48 * √β) ^ 2 = 2304 * β := by rw [mul_pow, Real.sq_sqrt hβ.le]; norm_num
  obtain ⟨hW, h_step_32225⟩ := exp_sum_le_lem_11 hy0
  have aux_sym_6200 : ∑' u : ℤ, exp (-((48 * √β) ^ 2) * (u : ℝ) ^ 2) ≤ 1 + 1 / √β := by
    refine h_step_32225.trans ?_
    have : 6 / (48 * √β) ≤ 1 / √β := by
      rw [div_le_div_iff₀ hy0 aux_sym_8090]
      nlinarith
    linarith
  have hA := exp_sum_le_lem_17 hx1 hβ hy hW
  have hB := exp_sum_le_lem_17 hx2 hβ hy hW
  have h_step_37854 : 0 ≤ ∑' n : ℕ, exp (-(2 * β) * ((c.val : ℝ) + 48 * n) ^ 2) :=
    tsum_nonneg fun _ => (exp_pos _).le
  have hB0 : 0 ≤ ∑' n : ℕ, exp (-(2 * β) * ((48 - c.val : ℝ) + 48 * n) ^ 2) :=
    tsum_nonneg fun _ => (exp_pos _).le
  rw [exp_sum_eq_of_zmod_lem c hβ, exp_sum_eq_of_zmod_lem c (by linarith : 0 < 2 * β)]
  nlinarith [sq_nonneg (∑' n : ℕ, exp (-β * ((c.val : ℝ) + 48 * n) ^ 2) -
      ∑' n : ℕ, exp (-β * ((48 - c.val : ℝ) + 48 * n) ^ 2)),
    mul_le_mul_of_nonneg_right aux_sym_6200 (add_nonneg h_step_37854 hB0)]

end aux_sym_5167.AuxNs105.aux_sym_66
