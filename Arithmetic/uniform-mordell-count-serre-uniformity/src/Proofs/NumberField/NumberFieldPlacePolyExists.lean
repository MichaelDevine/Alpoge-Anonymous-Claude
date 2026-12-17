module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

private lemma prime_exists_of_place_lem (w : FinitePlace ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), w.val.IsEquiv (Rat.AbsoluteValue.padic p) := by
  have hna : IsNonarchimedean w.val := fun x y => FinitePlace.add_le w x y
  have bdd : ∀ n : ℕ, w.val n ≤ 1 := fun n =>
    hna.apply_natCast_le_one (by simp) (by simp)
  have hnt : w.val.IsNontrivial := by
    obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (FinitePlace.maximalIdeal w).ne_bot
    have h := (FinitePlace.norm_lt_one_iff_mem ℚ (FinitePlace.maximalIdeal w) x).2 hx
    rw [FinitePlace.norm_embedding_eq] at h
    refine ⟨algebraMap (𝓞 ℚ) ℚ x, ?_, h.ne⟩
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ)).2 hx0
  exact (Rat.AbsoluteValue.equiv_padic_of_bounded hnt bdd).exists

private lemma eq_of_prime_lem_30 (p : ℕ) [Fact p.Prime] (q : ℚ) (n : ℕ) :
    padicNorm p (q ^ n) = padicNorm p q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

private lemma le_of_prime_lem_41 (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (h_step_23599 : ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) (aux_sym_10106 : padicNorm p 6 = 1) {x u : ℚ}
    (hx : p ∣ x.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2))
    (ha : padicNorm p (u ^ 4 * a) ≤ 1) (hb : padicNorm p (u ^ 6 * b) ≤ 1)
    (hD : padicNorm p (u ^ 12 * ((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℚ)) = 1) :
    padicNorm p (u ^ 2 * x) ≤ 1 := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hD
  set D : ℤ := 4 * a ^ 3 + 27 * b ^ 2 with h_step_7547
  obtain ⟨k, hk⟩ := padicNorm.values_discrete (p := p) hu
  have h_step_12390 : 0 < padicNorm p u := lt_of_le_of_ne (padicNorm.nonneg u) (padicNorm.nonzero hu).symm
  obtain ⟨ν, hν⟩ : ∃ ν, padicNorm p u = ν := ⟨_, rfl⟩
  rw [padicNorm.mul, eq_of_prime_lem_30] at ha hb hD ⊢
  rw [hν] at ha hb hD hk h_step_12390 ⊢
  have h_step_25156 := padicNorm.of_int (p := p) D
  rcases lt_trichotomy ν 1 with hlt | heq | hgt
  ·
    have h12 : ν ^ 12 < 1 := pow_lt_one₀ h_step_12390.le hlt (by norm_num)
    have : ν ^ 12 * padicNorm p D < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h_step_25156) h12
    exact absurd hD this.ne
  ·
    rw [heq, one_pow, one_mul] at hD ⊢
    rw [← Rat.num_div_den x, padicNorm.div]
    by_cases hd : p ∣ x.den
    · have h_step_182 := (padicNorm.int_lt_one_iff (p := p) (6 * D)).2 (hx hd)
      push_cast at h_step_182
      rw [padicNorm.mul, aux_sym_10106, hD, one_mul] at h_step_182
      exact absurd h_step_182 (lt_irrefl 1)
    · rw [(padicNorm.nat_eq_one_iff x.den).2 hd, div_one]
      exact padicNorm.of_int x.num
  ·
    exfalso
    have aux_sym_6640 : 1 ≤ -k := by
      by_contra h
      have : (p : ℚ) ^ (-k) ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)
      rw [hk] at hgt
      exact absurd hgt (not_lt.2 this)
    have h_step_3017 : (p : ℚ) ≤ ν := by
      rw [hk]
      simpa using zpow_le_zpow_right₀ hp1.le aux_sym_6640
    have aux_sym_2075 : ∀ (n : ℕ) (z : ℤ), ν ^ n * padicNorm p z ≤ 1 → ((p ^ n : ℕ) : ℤ) ∣ z := by
      intro n z h
      rw [padicNorm.dvd_iff_norm_le, zpow_neg, zpow_natCast]
      have hpos : (0 : ℚ) < (p : ℚ) ^ n := by positivity
      have h_step_47822 : (0 : ℚ) < ν ^ n := by positivity
      have hpn : (p : ℚ) ^ n ≤ ν ^ n := pow_le_pow_left₀ (by positivity) h_step_3017 n
      calc padicNorm p z = (ν ^ n)⁻¹ * (ν ^ n * padicNorm p z) := by field_simp
        _ ≤ (ν ^ n)⁻¹ := by simpa using mul_le_mul_of_nonneg_left h (inv_nonneg.2 h_step_47822.le)
        _ ≤ ((p : ℚ) ^ n)⁻¹ := inv_anti₀ hpos hpn
    apply h_step_23599
    exact ⟨by exact_mod_cast aux_sym_2075 4 a ha, by exact_mod_cast aux_sym_2075 6 b hb⟩

theorem prime_eq_lem {a b : ℤ}
    (h_step_23599 : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ ((p : ℤ) ^ 4 ∣ a ∧ (p : ℤ) ^ 6 ∣ b)) :
    {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b ∧
      ∀ p : ℕ, p.Prime → p ∣ P.1.den → (p : ℤ) ∣ 6 * (4 * a ^ 3 + 27 * b ^ 2)} ⊆
      auxDef_13824 (a : ℚ) (b : ℚ) 1 := by
  rintro ⟨x, y⟩ ⟨hxy, hden⟩
  refine ⟨hxy, fun w u aux_sym_10106 _ ha hb hD => ?_⟩
  obtain ⟨p, _, hw⟩ := prime_exists_of_place_lem w
  have hle (r : ℚ) : w r ≤ 1 ↔ padicNorm p r ≤ 1 := by
    rw [FinitePlace.coe_apply, hw.le_one_iff, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast Iff.rfl
  have heq (r : ℚ) : w r = 1 ↔ padicNorm p r = 1 := by
    rw [FinitePlace.coe_apply, hw.eq_one_iff, Rat.AbsoluteValue.padic_eq_padicNorm]
    exact_mod_cast Iff.rfl
  rw [heq] at aux_sym_10106
  have h_step_25839 : ¬ p ∣ 6 := (padicNorm.nat_eq_one_iff 6).1 (by exact_mod_cast aux_sym_10106)
  have aux_sym_8215 : 5 ≤ p := by
    have hp := (Fact.out : p.Prime)
    by_contra h
    interval_cases p <;> simp_all +decide
  refine (hle _).2 (le_of_prime_lem_41 p (h_step_23599 p Fact.out aux_sym_8215) aux_sym_10106 (hden p Fact.out)
    ((hle _).1 ha) ((hle _).1 hb) ?_)
  push_cast
  exact (heq _).1 hD

theorem aux_lem_31679 : auxDef_3793 := by
  rintro ⟨N, hN⟩
  refine ⟨N, fun a b hΔ h_step_23599 => ?_⟩
  have h_step_23918 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  exact le_trans (Set.encard_le_encard (prime_eq_lem h_step_23599)) (hN a b h_step_23918)

end AuxNs3019.Integral
