import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.Finset.FinsetSumMem

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9
open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

theorem aux_sym_7656 : auxDef_5768 := by
  intro pl aux_sym_1403 ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩
  refine ⟨fun p => c₂ (p.1, p.2.2) * (∑ s ∈ Finset.range (p.2.1 + 1), c₁ (p.1, s) + 1), .aux_lem_9962 (by fun_prop)
    ((FinsetSumNs8.aux_lem_29 (f := fun q : (ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.1, q.2)) (by fun_prop) (by fun_prop)).aux_lem_30031
      (.const _)), fun d N₀ J => ?_⟩
  obtain ⟨A, eA, hA, hce⟩ := hc₂ d J
  choose Cb aux_sym_2158 h_step_8670 h_step_21078 using fun s => hc₁ d s
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s := Finset.sum_nonneg fun s _ => h_step_8670 s
  refine ⟨A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1), by simp only [eA, aux_sym_2158], by positivity, ?_⟩
  clear eA aux_sym_2158 hc₁ hc₂
  intro F K _ _ _ _ _ _ n C hd P X s r g n₀ n₁ b u η B e R h_step_52623 hmo hgen hg h₀ h₁ hodd aux_sym_8683 h_step_55425 hR
  obtain ⟨S₀, h_step_11691, h_step_51652⟩ := h_step_21078 s F hd b h_step_52623.points
  have hν : ∀ l, ∃ κ : AuxNs75 g J, R l < 2 * g - 2 → auxDef_4647 C X g l κ.ν κ.m ∧ κ.aux_sym_2102 ≤ R l := fun l =>
    (hR l).elim (fun h => ⟨0, fun h' => (h'.not_ge h).elim⟩) fun ⟨κ, h⟩ => ⟨κ, fun _ => h⟩
  choose ν hν using hν
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_step_35614⟩ := hce F K n C hd P X s r N₀ g n₀ n₁ b u η B e
    (S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) ν h_step_52623 hmo hgen hg h₀ h₁ hodd aux_sym_8683 h_step_55425
    fun l hl => ⟨(Finset.mem_filter.1 hl).2.2, (hν l (Finset.mem_filter.1 hl).2.1).1⟩
  have hh : A * (B + ∑ l ∈ S₀.filter fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1, aux_sym_225 l + aux_decl_142 F + 1) ≤
      A * (∑ s ∈ Finset.range (N₀ + 1), Cb s + 1) * (B + ht b + aux_decl_142 F + 1) := by
    have aux_sym_989 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
    have hL := (pl.plain F).2.2.2.1
    have hB : 0 ≤ B := by obtain ⟨κ, _, h, _⟩ := h_step_55425; simpa using h ∅
    have aux_sym_2778 : Cb s ≤ ∑ s ∈ Finset.range (N₀ + 1), Cb s :=
      Finset.single_le_sum (fun s _ => h_step_8670 s) (Finset.mem_range.2 (by have := h_step_52623.le; omega))
    have y2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun l => R l < 2 * g - 2 ∧ l N₀.factorial = 1) S₀) fun l _ _ => (P.aux_lem_9971 l).le).trans h_step_11691
    have h_step_28263 : Cb s * (ht b + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), Cb s) * (B + ht b + aux_decl_142 F + 1) :=
      mul_le_mul aux_sym_2778 (by linarith) (by positivity) hS
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hA
  refine ⟨c, q, ⟨hq, hq'.trans hh, fun k w hw => ⟨(hc k w hw).1, fun i => ((hc k w hw).2 i).trans hh⟩⟩, ?_⟩
  clear hh hc hq' hce h_step_21078
  intro v l t aux_sym_6589 ht e
  have ha : AuxNs4698 v l := ⟨aux_sym_6589, t, ht, e⟩
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨-, p1, p2⟩ := aux_sym_1403.pole v s r b u
  obtain ⟨p2, aux_sym_838⟩ := p2 aux_sym_6589 _ (P.prime l).ne_zero (hmo.fin v aux_sym_6589 _ (P.prime l) (ha.aux_lt_lem_25 (P.lt l)))
  have hn := P.aux_lem_9971 l
  have hr := P.le_of_place_lem_34 l
  have aux_sym_6804 : 0 < l (N₀.factorial : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 N₀.factorial_ne_zero)
  have hN1 : l (N₀.factorial : F) ≤ 1 := (ha.aux_lem_507 _).1 (by simpa using aux_le_lem_4886 aux_sym_6589 N₀.factorial)
  have hN := Real.log_nonpos aux_sym_6804.le hN1
  have h_step_12408 : 0 ≤ R l * aux_sym_225 l := mul_nonneg ((hR l).elim hχ.trans fun ⟨κ, _, h⟩ => le_trans (add_nonneg
    (mul_nonneg hχ (sub_nonneg.2 κ.aux_sym_2839)) (mul_nonneg zero_le_three κ.aux_le_lem_7300)) h) hn.le
  have e1 : v (up (P.π l / P.p l)) = Real.exp (t * P.aux_sym_5212 l) := by
    rw [e, AuxNs72.aux_sym_5212, Real.rpow_def_of_pos (by rw [map_div₀]; exact div_pos (P.aux_sym_233 l) (P.aux_lt_lem_18 l)), mul_comm]
  have all : aux_sym_308 v b u 1 ≤ t * (P.aux_sym_5212 l + aux_sym_225 l) := by
    refine p1 _ (by positivity) fun a π => ?_
    have e2 : v (P.p l) = Real.exp (-(t * (P.aux_sym_5212 l + aux_sym_225 l))) := by
      have := e (P.p l)
      rw [Real.rpow_def_of_pos (P.aux_lt_lem_18 l), up, map_natCast (algebraMap F aux_sym_7787)] at this
      rw [this, P.aux_eq_lem_11458]; congr 1; ring
    have := aux_sym_838 a π
    rw [map_mul, e2, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at this
    exact this
  have all' := mul_le_mul_of_nonneg_left (p2.trans all) hχ
  have aux_sym_7014 := mul_nonneg ht.le (mul_nonneg hχ (neg_nonneg.2 hN))
  have aux_sym_619 := mul_nonneg ht.le h_step_12408
  by_cases c1 : R l < 2 * g - 2
  swap
  · have := not_lt.1 c1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn.le) ht.le
    exact .inl (by nlinarith)
  by_cases c2 : l (N₀.factorial : F) = 1
  swap
  · have h1 := Real.log_le_log aux_sym_6804 (P.top l _ (hN1.lt_of_ne c2))
    rw [P.size, Real.log_exp] at h1
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hχ) ht.le
    exact .inl (by nlinarith)
  by_cases aux_sym_10146 : l ∈ S₀
  swap
  · have h1 := h_step_51652 l aux_sym_10146 v ha
    have h2 := aux_sym_1403.unit F P s r b u η v l h_step_52623.points hmo ha h1
    have h3 : aux_sym_308 v b u r ≤ t * P.aux_sym_5212 l := p2.trans (p1 _ (by positivity) fun a π => by
      by_cases hπ : π.1 = π.2
      · simp [aux_sym_326, hπ, (Real.exp_pos _).le]
      · rw [aux_sym_326, map_div₀, h1.2 _ _ hπ, div_one, ← e1, sub_eq_add_neg]
        exact (aux_sym_6589 _ _).trans (max_le (h2 a _) (by rw [v.map_neg]; exact h2 a _)))
    have := mul_le_mul_of_nonneg_left h3 hχ
    exact .inl (by nlinarith)
  obtain ⟨h1, h2⟩ := h_step_35614 l (Finset.mem_filter.2 ⟨aux_sym_10146, c1, c2⟩)
  obtain ⟨h3, h_step_54981⟩ := h2 v ha ⟨0, by omega⟩
  rw [e1, Real.log_exp] at h3
  refine .inr ⟨ha.aux_eq_lem_14 c2, _, ν l, _, by positivity, h3, h_step_54981, ?_⟩
  have h4 : aux_sym_358 v (up q) = t * aux_sym_225 l := by
    rw [aux_sym_358, e, h1, P.size, Real.log_rpow (Real.exp_pos _), Real.log_exp, mul_neg, neg_neg]
    exact max_eq_right (by positivity)
  have h5 := mul_le_mul_of_nonneg_right (hν l c1).2 (mul_pos ht hn).le
  have aux_sym_10106 := mul_nonneg (sub_nonneg.2 (ν l).aux_sym_2839) (mul_pos ht hn).le
  have h7 := mul_le_mul_of_nonneg_left p2 hχ
  have h_step_21241 : max (t * P.aux_sym_5212 l) (aux_sym_308 v b u 1 - (ν l).α * (t * aux_sym_225 l)) ≤ t * P.aux_sym_5212 l + (1 - (ν l).α) * (t * aux_sym_225 l) :=
    max_le (by linarith) (by linarith)
  have h_step_256 := mul_le_mul_of_nonneg_left h_step_21241 hχ
  rw [AuxNs75.aux_sym_2102] at h5
  rw [h4]
  linarith

end aux_sym_5167.aux_sym_7037
