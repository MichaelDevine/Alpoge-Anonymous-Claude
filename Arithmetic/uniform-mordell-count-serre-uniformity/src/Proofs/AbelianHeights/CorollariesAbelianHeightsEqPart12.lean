module

public import Proofs.AbelianHeights.CorollariesAbelianHeights466

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine Finset

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma abelian_heights_eq_lem_2810 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} (h : v b < v a) :
    v (a + b) = v a :=
  core_arithmetic_eq_lem_15176.add_eq_left_of_lt v.map_neg h

private lemma abelian_heights_lt_lem_112 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a < c)
    (hb : v b < c) : v (a + b) < c :=
  (core_arithmetic_eq_lem_15176 a b).trans_lt (max_lt ha hb)

private lemma abelian_heights_le_lem_184 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)

private lemma abelian_heights_le_lem_520 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) (a : K) : v (n * a) ≤ v a := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg a) (abelian_heights_le_lem_184 core_arithmetic_eq_lem_15176 n)

private lemma abelian_heights_eq_lem_98 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K} (hW : IsAbelianHeightsNeZeroPred68 v W) :
    v W.Δ = v W.b₈ := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos hb
  have e : W.Δ = -(W.b₂ ^ 2 * W.b₈) + ((9 : ℕ) * (W.b₂ * W.b₄ * W.b₆) +
      -((8 : ℕ) * W.b₄ ^ 3) + -((27 : ℕ) * W.b₆ ^ 2)) := by
    rw [Δ]
    push_cast
    ring
  have h4 : v W.b₄ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₄]
  have core_arithmetic_eq_lem_23628 : v W.b₆ ^ 2 < v W.b₈ := by nlinarith [v.nonneg W.b₆]
  rw [e, abelian_heights_eq_lem_2810 core_arithmetic_eq_lem_15176] <;> simp only [v.map_neg, map_mul, map_pow, h₂, one_pow, one_mul]
  refine abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 ((abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_) ?_) ?_
  · rw [map_mul, map_mul, h₂, one_mul]
    nlinarith [v.nonneg W.b₄, v.nonneg W.b₆]
  · rw [v.map_neg]
    refine (abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_
    rw [map_pow]
    nlinarith [v.nonneg W.b₄]
  · rw [v.map_neg]
    refine (abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_
    rwa [map_pow]

private lemma abelian_heights_eq_lem_636 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : IsAbelianHeightsNeZeroPred68 v W) {x : K} (hlo : √(v W.b₈) < v x) (hhi : v x < 1) :
    v (twoCubic W x) = v x ^ 2 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have hx : 0 < v x := (Real.sqrt_nonneg _).trans_lt hlo
  have hsq : v W.b₈ < v x ^ 2 := by
    have := pow_lt_pow_left₀ hlo (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (v.nonneg _)] at this
  have e : twoCubic W x = W.b₂ * x ^ 2 + ((4 : ℕ) * x ^ 3 + (2 : ℕ) * (W.b₄ * x) + W.b₆) := by
    unfold twoCubic
    push_cast
    ring
  rw [e, abelian_heights_eq_lem_2810 core_arithmetic_eq_lem_15176] <;> simp only [map_mul, map_pow, h₂, one_mul]
  refine abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 ((abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_)
    ((abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_)) (h₆.trans_lt hsq)
  · rw [map_pow]
    nlinarith [pow_pos hx 2]
  · rw [map_mul]
    nlinarith [v.nonneg W.b₄]

private lemma abelian_heights_eq_lem_1434 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {W : WeierstrassCurve K}
    (hW : IsAbelianHeightsNeZeroPred68 v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨h₂, h₄, h₆, h₈, hb⟩ := hW
  have h1 : 1 ≤ v x ^ 2 := one_le_pow₀ hx
  have e : x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) + -((2 : ℕ) * (W.b₆ * x)) + -W.b₈) := by
    push_cast
    ring
  rw [e, abelian_heights_eq_lem_2810 core_arithmetic_eq_lem_15176] <;> simp only [map_pow]
  refine abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 (abelian_heights_lt_lem_112 core_arithmetic_eq_lem_15176 ?_ ?_) ?_ <;> rw [v.map_neg]
  · rw [map_mul, map_pow]
    nlinarith [v.nonneg W.b₄]
  · refine (abelian_heights_le_lem_520 core_arithmetic_eq_lem_15176 _ _).trans_lt ?_
    rw [map_mul]
    nlinarith [v.nonneg W.b₆]
  · nlinarith

private lemma abelian_heights_eq_lem_3136 [DecidableEq K] (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {W : WeierstrassCurve K} (hW : IsAbelianHeightsNeZeroPred68 v W) {P : W.toAffine.Point} (hP : P ≠ 0)
    (h_ne_zero_hyp_630 : P + P ≠ 0) (hx : 1 ≤ v (P.xRep 0)) :
    v (twoCubic W (P.xRep 0)) * v ((P + P).xRep 0) = v (P.xRep 0) ^ 4 := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy ↦ h_ne_zero_hyp_630 (Point.add_self_of_Y_eq hy)
    have hψ : twoCubic W x ≠ 0 := (den_duplication_eq_zero_iff h.1).not.mpr hy
    simp only [Point.xRep_add_self_of_Y_ne h hy, Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [← abelian_heights_eq_lem_1434 core_arithmetic_eq_lem_15176 hW hx, ← map_mul]
    congr 1
    exact mul_div_cancel₀ _ hψ

private lemma abelian_heights_le_lem_504 {W : WeierstrassCurve K} (hW : IsAbelianHeightsNeZeroPred68 v W)
    {P : W.toAffine.Point} (h : abelianHeightsDef_714 v W P = 1) : 1 ≤ v (P.xRep 0) := by
  have hs : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hW.2.2.2.1)
  by_contra hlt
  rw [not_le] at hlt
  have : abelianHeightsDef_714 v W P < 1 := max_lt (min_lt_of_left_lt hlt) hs
  exact this.ne h

private lemma abelian_heights_eq_lem_520 {W : WeierstrassCurve K} {P : W.toAffine.Point}
    (hlo : √(v W.b₈) < abelianHeightsDef_714 v W P) (hhi : abelianHeightsDef_714 v W P < 1) :
    v (P.xRep 0) = abelianHeightsDef_714 v W P := by
  unfold abelianHeightsDef_714 at hlo hhi ⊢
  rw [max_eq_left (le_of_lt (lt_max_iff.mp hlo |>.resolve_right (lt_irrefl _)))] at hhi ⊢
  rw [min_eq_left (by by_contra h; rw [min_eq_right (not_le.mp h).le] at hhi; exact hhi.false)]

private lemma abelian_heights_mem_of_prime_lem_16 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {k : ℕ} (hk : k ∈ Ico 1 p) :
    2 * k % p ∈ Ico 1 p := by
  rw [mem_Ico] at hk ⊢
  refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, Nat.mod_lt _ hp.pos⟩
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h2 | hk'
  · exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) hk') (by omega)

private lemma abelian_heights_prop_of_prime_lem_10 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Set.InjOn (fun k ↦ 2 * k % p) (Ico 1 p) := by
  intro a ha b hb hab
  simp only [coe_Ico, Set.mem_Ico] at ha hb
  have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have := Nat.ModEq.cancel_left_of_coprime hc hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this

private lemma prod_mem_of_prime_lem_22 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (g : ℕ → ℝ) :
    ∏ k ∈ Ico 1 p, g (2 * k % p) = ∏ k ∈ Ico 1 p, g k := by
  rw [← prod_image (abelian_heights_prop_of_prime_lem_10 hp hp3)]
  congr 1
  refine eq_of_subset_of_card_le (fun j hj ↦ ?_) (card_image_of_injOn (abelian_heights_prop_of_prime_lem_10 hp hp3)).ge
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  exact abelian_heights_mem_of_prime_lem_16 hp hp3 hk

theorem abelian_heights_eq_lem_1910 : IsAbelianHeightsEqPred1142 := by
  intro h_eq_hyp_7568 h_step_hyp_62030 K _ v W core_arithmetic_eq_lem_15176 hW p T hp hp3 hT
  classical
  set β := v W.b₈
  have h_ne_zero_hyp_1696 : 0 < β := v.pos hW.2.2.2.2
  have h_le_hyp_2972 : β < 1 := hW.2.2.2.1
  have hs1 : √β ≤ 1 := Real.sqrt_le_one.mpr h_le_hyp_2972.le
  set f : ℕ → ℝ := fun k ↦ abelianHeightsDef_714 v W (k • T) with hf
  have core_arithmetic_eq_zero_lem_604 : f 0 = 1 := by simp [hf, abelianHeightsDef_714, hW.2.2.2.1.le]
  have f_p : f p = 1 := by simp [hf, ← hT, addOrderOf_nsmul_eq_zero, abelianHeightsDef_714, hW.2.2.2.1.le]
  have h_le_hyp_12156 : ∀ k, √β ≤ f k ∧ f k ≤ 1 := fun k ↦
    ⟨le_max_right _ _, max_le (min_le_right _ _) hs1⟩
  have h_step_hyp_17936 : ∀ k, ({f (k + 2), f k} : Multiset ℝ) =
      {min (f (k + 1)) (f 1) / max (f (k + 1)) (f 1),
        max (f (k + 1) * f 1) (β / (f (k + 1) * f 1))} := by
    intro k
    have h := h_eq_hyp_7568 K v W core_arithmetic_eq_lem_15176 hW ((k + 1) • T) T (f (k + 1)) (f 1) rfl (by simp [hf])
    rw [succ_nsmul T k, add_sub_cancel_right, ← succ_nsmul, ← succ_nsmul] at h
    exact h
  have h_ne_zero_hyp_1700 : ∀ k ∈ Ico 1 p, k • T ≠ 0 := fun k hk ↦
    nsmul_ne_zero_of_lt_addOrderOf (by have := (mem_Ico.mp hk).1; omega) (hT ▸ (mem_Ico.mp hk).2)
  have hΔ : v W.Δ = β := abelian_heights_eq_lem_98 core_arithmetic_eq_lem_15176 hW
  have h_eq_hyp_4880 : v (abelianHeightsDef_502 W p T) =
      (∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0))) ^ 2 / β ^ (p - 1) := by
    rw [abelianHeightsDef_502, map_div₀, map_pow, map_pow, map_prod, hΔ]
  rcases h_step_hyp_62030 β p f h_ne_zero_hyp_1696 h_le_hyp_2972 hp hp3 core_arithmetic_eq_zero_lem_604 f_p h_le_hyp_12156 h_step_hyp_17936 with core_arithmetic_eq_lem_7230 | ⟨core_arithmetic_prop_lem_2620, mvpoly_poly_tot_deg_le_lem_206⟩
  · left
    set g : ℕ → ℝ := fun k ↦ v ((k • T).xRep 0)
    have hg : ∀ k ∈ Ico 1 p, 1 ≤ g k := fun k _ ↦ abelian_heights_le_lem_504 hW (core_arithmetic_eq_lem_7230 k)
    have key : ∀ k ∈ Ico 1 p,
        v (twoCubic W ((k • T).xRep 0)) * g (2 * k % p) = g k ^ 4 := by
      intro k hk
      have h2 : k • T + k • T = (2 * k % p) • T := by
        rw [← add_nsmul, ← two_mul, ← hT, mod_addOrderOf_nsmul]
      have := abelian_heights_eq_lem_3136 core_arithmetic_eq_lem_15176 hW (h_ne_zero_hyp_1700 k hk)
        (h2 ▸ h_ne_zero_hyp_1700 _ (abelian_heights_mem_of_prime_lem_16 hp hp3 hk)) (hg k hk)
      rwa [h2] at this
    have mvpoly_poly_tot_deg_le_lem_206 := prod_congr rfl key
    rw [prod_mul_distrib, prod_pow, prod_mem_of_prime_lem_22 hp hp3] at mvpoly_poly_tot_deg_le_lem_206
    set M := ∏ k ∈ Ico 1 p, g k
    have hM : 1 ≤ M := one_le_prod₀ hg
    have hD : 1 ≤ ∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) := by
      have hD' : ∏ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) = M ^ 3 := by
        refine mul_right_cancel₀ (by positivity : M ≠ 0) ?_
        rw [mvpoly_poly_tot_deg_le_lem_206]
        ring
      rw [hD']
      exact one_le_pow₀ hM
    rw [h_eq_hyp_4880, div_mul_cancel₀ _ (by positivity)]
    exact one_le_pow₀ hD
  · right
    have hψ : ∀ k ∈ Ico 1 p, v (twoCubic W ((k • T).xRep 0)) = f k ^ 2 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := core_arithmetic_prop_lem_2620 k hk
      have hx := abelian_heights_eq_lem_520 hlo hhi
      rw [abelian_heights_eq_lem_636 core_arithmetic_eq_lem_15176 hW (hx ▸ hlo) (hx ▸ hhi), hx]
    have matrix_linear_eq_lem_5150 : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [add_tsub_cancel_right]
      ring_nf
      omega
    rw [h_eq_hyp_4880, prod_congr rfl hψ, prod_pow, div_pow, ← pow_mul, ← pow_mul,
      show 2 * (2 * p) = 4 * p by ring, mvpoly_poly_tot_deg_le_lem_206, div_eq_iff (by positivity), ← pow_mul, ← pow_add,
      matrix_linear_eq_lem_5150, mul_comm (p - 1) p, add_comm]

end Corollaries
