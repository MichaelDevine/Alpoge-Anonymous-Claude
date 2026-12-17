module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.NumberField.NumberFieldFinrankIdealEq2

@[expose] public section

namespace AuxNs3019.NumberFieldPlaceNs20

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module

section AuxNs6470

variable {K : Type} [Field K] [NumberField K]

theorem exp_eq_lem_13 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-aux_sym_7900 v x) := by
  rw [aux_sym_7900, neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr hx

theorem aux_eq_lem_4329 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x * y) = aux_sym_7900 v x + aux_sym_7900 v y := by
  rw [aux_sym_7900, aux_sym_7900, aux_sym_7900, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy)]
  ring

theorem aux_eq_lem_12585 (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    aux_sym_7900 v x⁻¹ = -aux_sym_7900 v x := by
  rw [aux_sym_7900, aux_sym_7900, map_inv₀, WithZero.log_inv]

theorem aux_eq_lem_766 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 v (x / y) = aux_sym_7900 v x - aux_sym_7900 v y := by
  rw [div_eq_mul_inv, aux_eq_lem_4329 v hx (inv_ne_zero hy), aux_eq_lem_12585]
  ring

theorem aux_eq_lem_16337 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    aux_sym_7900 v (x ^ n) = n * aux_sym_7900 v x := by
  induction n with
  | zero => simp [aux_sym_7900]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_4329 v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_iff_lem_38 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x = 1 ↔ aux_sym_7900 v x = 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem aux_iff_lem_41 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    v.valuation K x ≤ 1 ↔ 0 ≤ aux_sym_7900 v x := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem aux_iff_lem_1389 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    1 < v.valuation K x ↔ aux_sym_7900 v x < 0 := by
  rw [exp_eq_lem_13 v hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_pos]

theorem aux_le_lem_1106 (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ aux_sym_7900 v (n : K) := by
  rw [← aux_iff_lem_41 v (Nat.cast_ne_zero.mpr hn)]
  have := v.valuation_le_one (K := K) (n : 𝓞 K)
  simpa using this

theorem aux_le_lem_7125 (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x - y ≠ 0) : min (aux_sym_7900 v x) (aux_sym_7900 v y) ≤ aux_sym_7900 v (x - y) := by
  have h := Valuation.map_sub (v.valuation K) x y
  rw [exp_eq_lem_13 v hx, exp_eq_lem_13 v hy, exp_eq_lem_13 v hxy] at h
  rcases le_max_iff.mp h with h | h <;> rw [WithZero.exp_le_exp] at h <;> omega


theorem place_ideal_eq_lem (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', exp_eq_lem_13 v hx,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, zpow_neg]
  push_cast
  rfl

theorem ideal_log_lt_lem_2 (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem place_ideal_eq_lem_15 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    posLog (FinitePlace.mk v x) = max 0 (-(aux_sym_7900 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [place_ideal_eq_lem v hx, Real.posLog, Real.log_zpow,
    max_mul_of_nonneg _ _ (ideal_log_lt_lem_2 v).le, zero_mul]
  push_cast
  rfl

theorem place_ideal_eq_lem_10 (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    log (FinitePlace.mk v x) = -(aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [place_ideal_eq_lem v hx, Real.log_zpow]
  push_cast
  ring

theorem place_eq_lem (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0)
    (h : v.valuation K x = 1) : FinitePlace.mk v x = 1 := by
  rw [place_ideal_eq_lem v hx, (aux_iff_lem_38 v hx).mp h, neg_zero, zpow_zero]

theorem place_sum_lem (f : ℝ → ℝ) (hf : f 1 = 0) {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ᶠ w : FinitePlace K, f (w x) = ∑ v ∈ T, f (FinitePlace.mk v x) := by
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
  by_contra h
  exact aux_sym_6589 (by
    change f (FinitePlace.mk v x) = 0
    rw [place_eq_lem v hx (by by_contra h'; exact h (hT v h')), hf])

theorem place_prod_eq_of_finset_lem {x : K} (hx : x ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∏ᶠ w : FinitePlace K, w x = ∏ v ∈ T, FinitePlace.mk v x := by
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v aux_sym_6589 => ?_
  by_contra h
  exact aux_sym_6589 (by
    change FinitePlace.mk v x = 1
    exact place_eq_lem v hx (by by_contra h'; exact h (hT v h')))

theorem place_ring_hom_eq_lem_2 (f : ℝ → ℝ) (x : K) :
    ∑ σ : K →+* ℂ, f ‖σ x‖ = ∑ w : InfinitePlace K, (w.mult : ℝ) * f (w x) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f (w x)), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro σ hσ
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

theorem ideal_ring_hom_eq_of_finset_lem {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    Height.logHeight₁ x = ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(aux_sym_7900 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [NumberField.logHeight₁_eq, place_ring_hom_eq_lem_2,
    place_sum_lem posLog Real.posLog_one hx T hT]
  congr 1
  exact Finset.sum_congr rfl fun v _ => place_ideal_eq_lem_15 v hx

theorem finrank_ideal_le_of_finset_lem {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, max 0 (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) ≤
      finrank ℚ K * ht x := by
  have hT' : ∀ v, v.valuation K x⁻¹ ≠ 1 → v ∈ T := fun v h =>
    hT v (by rwa [map_inv₀, ne_eq, inv_eq_one] at h)
  have h := ideal_ring_hom_eq_of_finset_lem (inv_ne_zero hx) T hT'
  rw [Height.logHeight₁_inv] at h
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', h]
  simp only [aux_eq_lem_12585, Int.cast_neg, neg_neg]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (σ : K →+* ℂ) _ =>
    Real.posLog_nonneg (x := ‖σ x⁻¹‖)]

theorem finrank_ideal_mem_of_finset_lem {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ σ : K →+* ℂ, posLog ‖σ x‖ +
      ∑ v ∈ T, max 0 (-(aux_sym_7900 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) =
      finrank ℚ K * ht x := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hd.ne', ideal_ring_hom_eq_of_finset_lem hx T hT]

theorem ideal_ring_hom_mem_of_finset_lem {x : K} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ v, v.valuation K x ≠ 1 → v ∈ T) :
    ∑ v ∈ T, (aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : K →+* ℂ, log ‖σ x‖ := by
  have h := prod_abs_eq_one (K := K) hx
  rw [place_prod_eq_of_finset_lem hx T hT] at h
  have hw : ∀ w : InfinitePlace K, 0 < w x := fun w => w.pos_iff.mpr hx
  have hm : ∀ v ∈ T, 0 < FinitePlace.mk v x := fun v _ => FinitePlace.pos_iff.mpr hx
  have h2 := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun w _ => pow_pos (hw w) _).ne'
    (Finset.prod_pos hm).ne', Real.log_prod (fun w _ => (pow_pos (hw w) _).ne'),
    Real.log_prod (fun v aux_sym_6589 => (hm v aux_sym_6589).ne')] at h2
  simp only [Real.log_pow] at h2
  rw [place_ring_hom_eq_lem_2]
  rw [Finset.sum_congr rfl fun v aux_sym_6589 => place_ideal_eq_lem_10 v hx] at h2
  simp only [neg_mul, Finset.sum_neg_distrib] at h2
  linarith


theorem ideal_log_mem_of_finset_lem_2 (P : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred P]
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hT : ∀ v, P v → v ∈ T) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : P v), log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ T, if P v then log (Ideal.absNorm v.asIdeal : ℝ) else 0 := by
  rw [finsum_cond_eq_sum_of_cond_iff _ (t := T.filter P) fun {v} _ =>
    ⟨fun h => Finset.mem_filter.mpr ⟨hT v h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩,
    Finset.sum_filter]

theorem aux_lem_21960 (n : ℕ) (hn : n ≠ 0) : ht (n : K) = log n := by
  have h := log_lem_44 (F := K) (n : ℤ)
  push_cast at h
  rw [h, abs_of_nonneg (Nat.cast_nonneg _),
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)]

theorem aux_eq_zero_lem_619 (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p ≠ 0)
    (h : aux_sym_7900 v (6 * p : K) = 0) : aux_sym_7900 v (1728 : K) = 0 ∧ aux_sym_7900 v (p : K) = 0 := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have e1 : (6 * p : K) ^ 6 = ((1728 : ℕ) : K) * ((27 * p ^ 6 : ℕ) : K) := by push_cast; ring
  have e2 : (6 * p : K) = ((6 : ℕ) : K) * (p : K) := by push_cast; ring
  have aux_sym_10106 : (6 * p : K) ≠ 0 := mul_ne_zero (by norm_num) hp'
  have h1 := aux_eq_lem_16337 v aux_sym_10106 6
  rw [e1, aux_eq_lem_4329 v (by norm_num) (Nat.cast_ne_zero.mpr (by positivity)), h] at h1
  have h2 := aux_eq_lem_4329 v (K := K) (x := ((6 : ℕ) : K)) (y := (p : K)) (by norm_num) hp'
  rw [← e2, h] at h2
  have a := aux_le_lem_1106 v (K := K) (n := 1728) (by norm_num)
  have b := aux_le_lem_1106 v (K := K) (n := 27 * p ^ 6) (by positivity)
  have c := aux_le_lem_1106 v (K := K) (n := 6) (by norm_num)
  have d := aux_le_lem_1106 v (K := K) (n := p) hp
  push_cast at a b c d h1 h2
  constructor <;> omega

end AuxNs6470

section AuxNs6593

variable {K : Type} [Field K] [NumberField K]

theorem log_le_lem_701 {a b : ℝ} {p : ℕ} (hp : p ≠ 0) (ha : 0 < a) (hb : 0 ≤ b)
    (h : a ≤ (p : ℝ) ^ 300 * max 1 b ^ 3) : log a ≤ 300 * log p + 3 * posLog b := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hm : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    ← Real.posLog_eq_log_max_one hb] at h1
  push_cast at h1
  linarith

theorem aux_le_lem_2765 (k a b n y : ℤ) (hk : k = 2 ∨ k = 10) (t s c : ℤ)
    (ht : t = 3 * a - n) (hs : s = 2 * b - n) (hc : c = 24 * y - 2 * k * n) (aux_sym_9449 : 0 ≤ t)
    (hs0 : 0 ≤ s) (hc0 : 0 ≤ c) (hpos : t ≠ 0 ∨ s ≠ 0)
    (h_step_42554 : k = 10 → 3 ∣ n) : 24 ≤ 8 * t + 12 * s + c := by
  rcases hk with rfl | rfl
  · omega
  · have := h_step_42554 rfl
    omega

theorem sum_le_lem_220 (c₄ c₆ D y J : K) (k p : ℕ) (hp : p.Prime) (hk : k = 2 ∨ k = 10)
    (hD : D ≠ 0) (hc₄ : c₄ ≠ 0) (h_step_48336 : c₆ ≠ 0) (hy : y ≠ 0) (aux_sym_5952 : J = c₄ ^ 3 / D)
    (hJ1 : J - 1728 = c₆ ^ 2 / D)
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K),
      3 * min 0 (aux_sym_7900 w J) - 144 * aux_sym_7900 w (p : K) ≤ aux_sym_7900 w (y ^ 24 / D ^ (2 * k)))
    (h_step_4221 : ∀ σ : K →+* ℂ, ‖σ (y ^ 24 / D ^ (2 * k))‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ J‖ ^ 3)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ w ∈ S, aux_sym_7900 w (6 * p : K) = 0 ∧ 0 ≤ aux_sym_7900 w J ∧
      (aux_sym_7900 w J ≠ 0 ∨ aux_sym_7900 w (J - 1728) ≠ 0) ∧ (k = 10 → (3 : ℤ) ∣ aux_sym_7900 w D)) :
    24 * ∑ w ∈ S, log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank ℚ K * (23 * ht J + 12 * (log 1728 + log 2) + 444 * log p) := by
  classical
  have h_step_35628 : J ≠ 0 := by rw [aux_sym_5952]; exact div_ne_zero (pow_ne_zero 3 hc₄) hD
  have h_step_20615 : J - 1728 ≠ 0 := by rw [hJ1]; exact div_ne_zero (pow_ne_zero 2 h_step_48336) hD
  have hz : y ^ 24 / D ^ (2 * k) ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hD)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  set z := y ^ 24 / D ^ (2 * k) with h_step_4499
  set T := S ∪ finsetDef_122 z ∪ finsetDef_122 J ∪ finsetDef_122 (J - 1728) ∪
    finsetDef_122 (p : K) with hT
  have aux_sym_5924 : ∀ w, (w ∈ S ∨ aux_sym_7900 w z ≠ 0 ∨ aux_sym_7900 w J ≠ 0 ∨ aux_sym_7900 w (J - 1728) ≠ 0 ∨
      aux_sym_7900 w (p : K) ≠ 0) → w ∈ T := by
    intro w h
    simp only [hT, Finset.mem_union, aux_iff_lem_416 hz, aux_iff_lem_416 h_step_35628,
      aux_iff_lem_416 h_step_20615, aux_iff_lem_416 hp0, ne_eq, aux_iff_lem_38 w hz,
      aux_iff_lem_38 w h_step_35628, aux_iff_lem_38 w h_step_20615, aux_iff_lem_38 w hp0]
    tauto
  set l : HeightOneSpectrum (𝓞 K) → ℝ := fun w => log (Ideal.absNorm w.asIdeal : ℝ) with hl
  have h_step_17229 : ∀ w, 0 ≤ l w := fun w => (ideal_log_lt_lem_2 w).le
  have key : ∀ w ∈ T, 24 * (if w ∈ S then l w else 0) ≤
      8 * (max 0 (aux_sym_7900 w J : ℝ) * l w) + 12 * (max 0 (aux_sym_7900 w (J - 1728) : ℝ) * l w) +
      (aux_sym_7900 w z : ℝ) * l w + 3 * (max 0 (-(aux_sym_7900 w J : ℝ)) * l w) +
      144 * ((aux_sym_7900 w (p : K) : ℝ) * l w) := by
    intro w _
    have hl' := h_step_17229 w
    have hf := hfin w
    have hpn := aux_le_lem_1106 w (K := K) hp.ne_zero
    have aux_sym_2099 : (3 * min 0 (aux_sym_7900 w J) : ℤ) = -3 * max 0 (-aux_sym_7900 w J) := by
      rcases le_total 0 (aux_sym_7900 w J) with h | h
      · rw [min_eq_left h, max_eq_left (by omega)]; ring
      · rw [min_eq_right h, max_eq_right (by omega)]; ring
    have hbase : (0 : ℝ) ≤ (aux_sym_7900 w z : ℝ) + 3 * max 0 (-(aux_sym_7900 w J : ℝ)) +
        144 * (aux_sym_7900 w (p : K) : ℝ) := by
      have : (0 : ℤ) ≤ aux_sym_7900 w z + 3 * max 0 (-aux_sym_7900 w J) + 144 * aux_sym_7900 w (p : K) := by
        rw [aux_sym_2099] at hf; omega
      exact_mod_cast this
    have m1 : (0 : ℝ) ≤ max 0 (aux_sym_7900 w J : ℝ) := le_max_left _ _
    have aux_sym_1112 : (0 : ℝ) ≤ max 0 (aux_sym_7900 w (J - 1728) : ℝ) := le_max_left _ _
    split_ifs with hw
    · obtain ⟨aux_sym_10106, hj0, aux_sym_8036, h_step_42554⟩ := hS w hw
      obtain ⟨h_step_18033, op⟩ := aux_eq_zero_lem_619 w hp.ne_zero aux_sym_10106
      have hs := aux_le_lem_7125 w h_step_35628 h1728 h_step_20615
      rw [h_step_18033] at hs
      have aux_sym_2487 : aux_sym_7900 w J = 3 * aux_sym_7900 w c₄ - aux_sym_7900 w D := by
        rw [aux_sym_5952, aux_eq_lem_766 w (pow_ne_zero 3 hc₄) hD, aux_eq_lem_16337 w hc₄]; push_cast; ring
      have h_step_22284 : aux_sym_7900 w (J - 1728) = 2 * aux_sym_7900 w c₆ - aux_sym_7900 w D := by
        rw [hJ1, aux_eq_lem_766 w (pow_ne_zero 2 h_step_48336) hD, aux_eq_lem_16337 w h_step_48336]; push_cast; ring
      have aux_sym_5163 : aux_sym_7900 w z = 24 * aux_sym_7900 w y - 2 * (k : ℤ) * aux_sym_7900 w D := by
        rw [h_step_4499, aux_eq_lem_766 w (pow_ne_zero _ hy) (pow_ne_zero _ hD), aux_eq_lem_16337 w hy,
          aux_eq_lem_16337 w hD]
        push_cast; ring
      have h_step_18726 : 0 ≤ aux_sym_7900 w z := by
        rw [op, min_eq_left hj0] at hf; omega
      have hs0 : 0 ≤ aux_sym_7900 w (J - 1728) := le_trans (le_min hj0 le_rfl) hs
      have g := aux_le_lem_2765 (k : ℤ) (aux_sym_7900 w c₄) (aux_sym_7900 w c₆) (aux_sym_7900 w D) (aux_sym_7900 w y)
        (by rcases hk with h | h <;> simp [h]) (aux_sym_7900 w J) (aux_sym_7900 w (J - 1728)) (aux_sym_7900 w z)
        aux_sym_2487 h_step_22284 aux_sym_5163 hj0 hs0 h_step_18726 aux_sym_8036 (fun h => h_step_42554 (by exact_mod_cast h))
      have aux_sym_8744 : (24 : ℝ) ≤ 8 * (aux_sym_7900 w J : ℝ) + 12 * (aux_sym_7900 w (J - 1728) : ℝ) +
          (aux_sym_7900 w z : ℝ) := by exact_mod_cast g
      have e1 : max 0 (aux_sym_7900 w J : ℝ) = aux_sym_7900 w J := max_eq_right (by exact_mod_cast hj0)
      have e2 : max 0 (aux_sym_7900 w (J - 1728) : ℝ) = aux_sym_7900 w (J - 1728) :=
        max_eq_right (by exact_mod_cast hs0)
      have aux_sym_755 : max 0 (-(aux_sym_7900 w J : ℝ)) = 0 :=
        max_eq_left (by have : (0 : ℝ) ≤ aux_sym_7900 w J := by exact_mod_cast hj0
                        linarith)
      have aux_sym_6595 : (aux_sym_7900 w (p : K) : ℝ) = 0 := by exact_mod_cast op
      rw [e1, e2, aux_sym_755, aux_sym_6595]
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_8744 hl']
    · nlinarith [mul_nonneg hbase hl', mul_nonneg m1 hl', mul_nonneg aux_sym_1112 hl']
  have hsum := Finset.sum_le_sum key
  have hST : S ⊆ T := fun w hw => aux_sym_5924 w (Or.inl hw)
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST] at hsum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h_step_29777 := finrank_ideal_le_of_finset_lem h_step_35628 T fun w h => aux_sym_5924 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 w h_step_35628] at h))))
  have h_step_52034 := finrank_ideal_le_of_finset_lem h_step_20615 T fun w h => aux_sym_5924 w (Or.inr (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 w h_step_20615] at h)))))
  have aux_sym_8803 := finrank_ideal_mem_of_finset_lem h_step_35628 T fun w h => aux_sym_5924 w (Or.inr (Or.inr (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 w h_step_35628] at h))))
  have sZ := ideal_ring_hom_mem_of_finset_lem hz T fun w h => aux_sym_5924 w (Or.inr (Or.inl
    (by rwa [ne_eq, aux_iff_lem_38 w hz] at h)))
  have sp := ideal_ring_hom_mem_of_finset_lem hp0 T fun w h => aux_sym_5924 w (Or.inr (Or.inr (Or.inr (Or.inr
    (by rwa [ne_eq, aux_iff_lem_38 w hp0] at h)))))
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have h_step_34343 : ∑ σ : K →+* ℂ, log ‖σ (p : K)‖ = finrank ℚ K * log p := by
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard]
  have h_step_46960 : ∑ σ : K →+* ℂ, log ‖σ z‖ ≤
      finrank ℚ K * (300 * log p) + 3 * ∑ σ : K →+* ℂ, posLog ‖σ J‖ := by
    have := Finset.sum_le_sum fun (σ : K →+* ℂ) (_ : σ ∈ Finset.univ) =>
      log_le_lem_701 hp.ne_zero (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz)) (norm_nonneg _)
        (h_step_4221 σ)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at this
    linarith
  have hsub := log_le_lem_657 J (1728 : K)
  have h_step_31307 : ht (1728 : K) = log 1728 := by
    have := aux_lem_21960 (K := K) 1728 (by norm_num); push_cast at this; exact this
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h_step_6494 : finrank ℚ K * ht (J - 1728) ≤ finrank ℚ K * (ht J + log 1728 + log 2) := by
    rw [h_step_31307] at hsub; exact mul_le_mul_of_nonneg_left hsub hd.le
  nlinarith [hsum, h_step_29777, h_step_52034, aux_sym_8803, sZ, sp, h_step_34343, h_step_46960, h_step_6494]

end AuxNs6593

section aux_sym_2892

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Polynomial in
theorem aux_mem_lem_2220 {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L] :
    (p : 𝓞 L) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := IsCyclotomicExtension.zeta_spec p F L
  set z : 𝓞 L := ⟨IsCyclotomicExtension.zeta p F L, hζ.isIntegral hp⟩
  have h_step_45742 : algebraMap (𝓞 L) L z = IsCyclotomicExtension.zeta p F L := rfl
  have h_step_2415 : z ^ p = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow, h_step_45742, map_one]
    exact hζ.pow_eq_one
  have hint : IsIntegral (𝓞 F) z := IsIntegralClosure.isIntegral (𝓞 F) L z
  have hdvd : minpoly (𝓞 F) z ∣ X ^ p - 1 :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [h_step_2415])
  obtain ⟨g, hg⟩ := hdvd
  have hmem : aeval z (derivative (minpoly (𝓞 F) z)) ∈ differentIdeal (𝓞 F) (𝓞 L) :=
    aeval_derivative_mem_differentIdeal (𝓞 F) F L z
      (by rw [h_step_45742]; exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have aux_sym_2511 := congrArg (fun q => aeval z (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero] at aux_sym_2511
  have h1 : (p : 𝓞 L) * z ^ (p - 1) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have : aeval z (C (p : 𝓞 F) * X ^ (p - 1)) = (p : 𝓞 L) * z ^ (p - 1) := by simp
    rw [← this, map_mul, aux_sym_2511]
    exact Ideal.mul_mem_right _ _ hmem
  have h2 : (p : 𝓞 L) = (p : 𝓞 L) * z ^ (p - 1) * z := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, h_step_2415, mul_one]
  rw [h2]
  exact Ideal.mul_mem_right _ _ h1

open Polynomial in
theorem eq_of_ideal_prime_lem_6 {p : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p} F L] (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : (p : 𝓞 F) ∉ v.asIdeal)
    {P : Ideal (𝓞 L)} (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) : P.ramificationIdx (𝓞 F) = 1 := by
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hpos := Ideal.ramificationIdx_pos P (𝓞 F)
  have h_step_2958 : P ^ P.ramificationIdx (𝓞 F) ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hP)
  by_contra aux_sym_8036
  have h2 : 1 ≤ P.ramificationIdx (𝓞 F) - 1 := by omega
  have hd := pow_sub_one_dvd_differentIdeal_aux (𝓞 F) F L P hpos.ne' v.ne_bot h_step_2958
  have hle : differentIdeal (𝓞 F) (𝓞 L) ≤ P :=
    Ideal.le_of_dvd ((pow_one P ▸ pow_dvd_pow P h2).trans hd)
  have hpP : (p : 𝓞 L) ∈ P := hle aux_mem_lem_2220
  apply aux_sym_6589
  rw [Ideal.mem_of_liesOver P v.asIdeal]
  simpa using hpP

theorem finrank_ideal_mem_of_prime_lem {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} F L]
    (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : v.valuation F (p : F) = 1) :
    ∑ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, Real.log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hv' : (p : 𝓞 F) ∉ v.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_eq_one_iff,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    simpa using aux_sym_6589
  have aux_sym_5060 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) = ∏ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, w.asIdeal := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (S := 𝓞 F) (R := 𝓞 L) v.ne_bot]
    symm
    apply Finset.prod_nbij (fun w => w.asIdeal)
    · intro w hw
      obtain ⟨v', hv'', h⟩ := alg_hom_comap_iff_of_finset_lem.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      have hw' : w.asIdeal ∈ v'.asIdeal.primesOver (𝓞 L) := ⟨w.isPrime, ⟨h.symm⟩⟩
      exact Set.mem_toFinset.mpr hw'
    · intro a _ b _ h
      exact HeightOneSpectrum.ext h
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      refine ⟨⟨P, hP'.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot hP'⟩, ?_, rfl⟩
      exact alg_hom_comap_iff_of_finset_lem.mpr ⟨v, Finset.mem_singleton_self v, hP'.2.over.symm⟩
    · intro w hw
      obtain ⟨v', hv'', h⟩ := alg_hom_comap_iff_of_finset_lem.mp hw
      rw [Finset.mem_singleton] at hv''
      subst hv''
      rw [eq_of_ideal_prime_lem_6 v' hv' ⟨w.isPrime, ⟨h.symm⟩⟩, pow_one]
  have hnorm : Ideal.absNorm v.asIdeal ^ finrank F L =
      ∏ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, Ideal.absNorm w.asIdeal := by
    rw [← map_prod, ← aux_sym_5060, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hpos : ∀ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have h_step_42136 : (Ideal.absNorm v.asIdeal : ℝ) ^ finrank F L =
      ∏ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast hnorm
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow, h_step_42136]


theorem aux_sym_1832 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) {x : F} (hx : x ≠ 0) :
    aux_sym_7900 w (algebraMap F L x) = (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * aux_sym_7900 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have e := HeightOneSpectrum.valuation_liesOver L v w x
  rw [exp_eq_lem_13 v hx, exp_eq_lem_13 w ((map_ne_zero _).mpr hx), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at e
  linarith

omit [NumberField F] in
theorem ne_zero_of_alg_hom_comap_lem (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    v.asIdeal.ramificationIdx' w.asIdeal ≠ 0 := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot

omit [NumberField F] in
theorem sum_eq_of_finset_lem_72 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f : HeightOneSpectrum (𝓞 L) → ℝ) :
    ∑ w ∈ numberFieldAlgHomFinsetDef_2 L S, f w = ∑ v ∈ S, ∑ w ∈ numberFieldAlgHomFinsetDef_2 L {v}, f w := by
  classical
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, alg_hom_comap_iff_of_finset_lem, Finset.mem_singleton]
    constructor
    · rintro ⟨v, aux_sym_6589, h⟩; exact ⟨v, aux_sym_6589, v, rfl, h⟩
    · rintro ⟨v, aux_sym_6589, v', rfl, h⟩; exact ⟨v', aux_sym_6589, h⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w ha hb
    simp only [alg_hom_comap_iff_of_finset_lem, Finset.mem_singleton, exists_eq_left] at ha hb
    exact hab (HeightOneSpectrum.ext (ha.symm.trans hb))

end aux_sym_2892

end AuxNs3019.NumberFieldPlaceNs20
