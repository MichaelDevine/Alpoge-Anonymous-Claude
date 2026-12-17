import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 AuxNs211)

theorem aux_sym_9206 {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ} (hn : O.valuation (n : F) = 1) {a b : F}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (h : O.valuation (a - b) < 1) : a = b := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have vb : O.valuation b = 1 := by
    have := congrArg O.valuation hb
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have aux_sym_3389 : b ≠ 0 := by rintro rfl; simp at vb
  by_contra aux_sym_8036
  set η := a / b with hη
  have h_step_17050 : η ≠ 1 := fun e => aux_sym_8036 (by rwa [hη, div_eq_one_iff_eq aux_sym_3389] at e)
  have aux_sym_5835 : η ^ n = 1 := by rw [hη, div_pow, ha, hb, div_one]
  have h_step_16335 : O.valuation η = 1 := by rw [hη, map_div₀, va, vb, div_one]
  have v1 : O.valuation (η - 1) < 1 := by
    have : η - 1 = (a - b) / b := by rw [hη]; field_simp
    rw [this, map_div₀, vb, div_one]; exact h
  have aux_sym_6371 : ∀ i : ℕ, O.valuation (η ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ v1
      rw [map_mul, h_step_16335, one_mul]; exact ih
  have s0 : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [aux_sym_5835, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h_step_17050)
  have : ∑ i ∈ Finset.range n, (η ^ i - 1) = -(n : F) := by
    rw [Finset.sum_sub_distrib, s0]; simp
  have h2 := O.valuation.map_sum_lt (s := Finset.range n) (f := fun i => η ^ i - 1) one_ne_zero fun i _ => aux_sym_6371 i
  rw [this, Valuation.map_neg, hn] at h2
  exact lt_irrefl _ h2

theorem eq_of_coprime_lem_5 {F : Type} [Field F] (O : ValuationSubring F) {p n : ℕ} (hp : O.valuation (p : F) < 1)
    (h : p.Coprime n) : O.valuation (n : F) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n)) (not_lt.1 fun hn => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e' : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 : ∀ (c : ℤ) (x : F), O.valuation x < 1 → O.valuation ((c : F) * x) < 1 := fun c x hx => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O c))) hx
  have := O.valuation.map_add_lt (h1 a _ hp) (h1 b _ hn)
  rw [e', map_one] at this
  exact lt_irrefl _ this

theorem aux_eq_lem_9488 {n : ℕ} (hn : n ≠ 0) : ex (1 / (n : ℂ)) ^ n = 1 := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [ex, ← Complex.exp_nat_mul]
  have e : (n : ℂ) * (2 * Real.pi * I * (1 / n)) = 2 * Real.pi * I := by field_simp
  rw [e, Complex.exp_two_pi_mul_I]

theorem AuxNs3849.aux_sym_35 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : AuxNs3849 O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1) {a : ℂ}
    (ha : a ^ n = 1) : σ a = a := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  refine aux_sym_9206 O hn (by rw [← map_pow, ha, map_one]) ha (h a ?_ ((O.valuation_le_one_iff _).1 va.le))
  exact (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [ha]; exact isIntegral_one)).isAlgebraic

theorem aux_le_lem_4266 {h aux_sym_2105 D1 D2 C aux_sym_8100 A s : ℝ} (h0 : 0 ≤ h) (h_step_37854 : 0 ≤ aux_sym_2105) (d1 : 1 ≤ D1) (d2 : 1 ≤ D2) (hC : 0 ≤ C) (hP : 0 ≤ aux_sym_8100)
    (hA : A = 2 * (aux_sym_2105 + 1) * (D1 * D2)) (h1 : h ≤ aux_sym_2105 * D1 * (1 + D2 * s)) (hs : s ≤ C + (h / A + aux_sym_8100)) :
    h ≤ A * (1 + C + aux_sym_8100) := by
  have aux_sym_4684 : 0 < D1 * D2 := by positivity
  have Apos : 0 < A := by rw [hA]; positivity
  have e : A * (h / A) = h := by field_simp
  have q0 : 0 ≤ h / A := by positivity
  have a1 : aux_sym_2105 * D1 * (1 + D2 * s) ≤ aux_sym_2105 * D1 * (D2 * (1 + C + (h / A + aux_sym_8100))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ D2)]
  have a2 : 2 * (aux_sym_2105 * D1 * (D2 * (1 + C + (h / A + aux_sym_8100)))) ≤ A * (1 + C + (h / A + aux_sym_8100)) := by
    have : 0 ≤ D1 * D2 * (1 + C + (h / A + aux_sym_8100)) := by positivity
    calc _ = 2 * aux_sym_2105 * (D1 * D2 * (1 + C + (h / A + aux_sym_8100))) := by ring
      _ ≤ 2 * (aux_sym_2105 + 1) * (D1 * D2 * (1 + C + (h / A + aux_sym_8100))) := by nlinarith
      _ = 2 * (aux_sym_2105 + 1) * (D1 * D2) * (1 + C + (h / A + aux_sym_8100)) := by ring
      _ = _ := by rw [← hA]
  nlinarith

theorem aux_lem_17594 : auxDef_3133 := by
  intro hQ hG hE hS hD h_step_36433 h_step_27543 hF hL g
  obtain ⟨aux_sym_1090, p1, hQ⟩ := hQ g
  obtain ⟨M2, p2, hG⟩ := hG g
  obtain ⟨aux_sym_7414, aux_sym_838, hE⟩ := hE g
  obtain ⟨aux_sym_9823, aux_sym_2364, hS⟩ := hS g
  refine ⟨16 * aux_sym_1090 * M2 * aux_sym_7414 * aux_sym_9823, by positivity, fun M M0 hM => ?_⟩
  have h_step_6684 : 16 ∣ M := Dvd.dvd.trans ⟨aux_sym_1090 * M2 * aux_sym_7414 * aux_sym_9823, by ring⟩ hM
  have hQ := hQ M M0 (Dvd.dvd.trans ⟨16 * M2 * aux_sym_7414 * aux_sym_9823, by ring⟩ hM)
  have lv : AuxNs34 g M := ⟨h_step_6684, hQ, hG M M0 (Dvd.dvd.trans ⟨16 * aux_sym_1090 * aux_sym_7414 * aux_sym_9823, by ring⟩ hM),
    hE M M0 (Dvd.dvd.trans ⟨16 * aux_sym_1090 * M2 * aux_sym_9823, by ring⟩ hM)⟩
  obtain ⟨aux_sym_2105, B, hS⟩ := hS M M0 (Dvd.dvd.trans ⟨16 * aux_sym_1090 * M2 * aux_sym_7414, by ring⟩ hM)
  obtain ⟨aux_sym_10316, hD⟩ := hD
  obtain ⟨c, h_step_27543⟩ := h_step_27543 g M lv
  obtain ⟨C, hC⟩ := exists_nat_ge (∑ p ∈ Finset.range (M + 1), Real.log p)
  refine ⟨2 * ((aux_sym_2105 + 2 + (B + aux_sym_10316)) * (c + C + 2)), fun τ k N aux_sym_7472 ⟨𝔥, aux_sym_5150, hden⟩ => ?_⟩
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.aux_sym_4076 τ aux_sym_7472.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : aux_sym_9136 M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : AuxStruct297 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (aux_sym_177 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [aux_sym_7472.2.2.1, aux_sym_7472.2.2.2 _ _])
  haveI := aux_sym_7472.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have aux_sym_5441 : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have aux_sym_3184 : ∀ i, aux_sym_177 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have h_step_5343 : AuxStruct101 M k₀ τ := ⟨aux_sym_7472.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : aux_sym_177 M c' τ i = aux_sym_177 M c₀ τ i / aux_sym_177 M c₀ τ c' := by
      simp only [aux_sym_177]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (aux_sym_3184 _) (aux_sym_3184 _)⟩
  set y : aux_sym_6119 g M → k₀ := fun i => ⟨_, aux_sym_3184 i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have aux_sym_10678 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have aux_sym_6987 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans aux_sym_5441
  have aux_sym_4170 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have aux_sym_10278 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have h_step_46635 : W ≤ n := Nat.le_ceil W
  have h_step_12962 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have aux_sym_6544 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have aux_sym_9054 : d ≤ n := aux_sym_5441.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (aux_sym_2105 + 2 + (B + aux_sym_10316)) with hP
  have aux_sym_8061 : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_3199 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (aux_sym_2105 + 1) * (d ^ B * d ^ aux_sym_10316) ≤ P := by
    rw [hP, pow_add n (aux_sym_2105 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left aux_sym_9054 _)
    have := Nat.lt_two_pow_self (n := aux_sym_2105 + 1)
    calc 2 * (aux_sym_2105 + 1) ≤ 2 ^ (aux_sym_2105 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left aux_sym_6544 _
  have aux_sym_3900 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) aux_sym_3199)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have aux_sym_2937 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((aux_sym_2105 + 2 + (B + aux_sym_10316)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) h_step_12962 _
  classical
  rcases h_step_27543 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) h_step_5343 n0
    (fun _ => rfl) aux_sym_5150 hden (by omega) (by positivity) AP (by omega) aux_sym_3900 (fun p hp => by
      obtain ⟨hp, h_step_41104⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, aux_sym_8036⟩ := h_step_36433 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, h_step_41104, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have aux_sym_3979 : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 h_step_41104
      have aux_sym_4986 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (aux_sym_3979.coprime_dvd_right (Dvd.dvd.trans (by norm_num) h_step_6684)) (aux_sym_3979.pow_right 2)
      have hz := hI.aux_sym_35 (eq_of_coprime_lem_5 O hO aux_sym_4986) (aux_eq_lem_9488 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine aux_sym_8036 (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, aux_sym_8036, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, aux_sym_8036, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have aux_sym_2682 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y h_step_5343 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := aux_le_lem_4266 (Height.logHeight_nonneg y) (Nat.cast_nonneg aux_sym_2105) (one_le_pow₀ aux_sym_2682) (one_le_pow₀ aux_sym_2682)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (aux_sym_2105 + 1) * (d ^ B * d ^ aux_sym_10316) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have aux_sym_8407 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have aux_sym_6691 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have aux_sym_3389 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have aux_sym_3129 : y ≠ 0 := fun e => by
      have := congrArg (fun f : aux_sym_6119 g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, aux_sym_177, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y aux_sym_3129
    refine ⟨by positivity, s / aux_sym_9136 M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / aux_sym_9136 M τ c₀ * aux_sym_9136 M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, aux_sym_177, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end aux_sym_9078.aux_sym_6091
