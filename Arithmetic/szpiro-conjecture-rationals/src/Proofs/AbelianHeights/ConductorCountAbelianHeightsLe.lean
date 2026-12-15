module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

section h_step_hyp_29752

variable {R : Type*} [CommRing R] {q x y c : R} {k l m : ℕ}

private lemma abelian_heights_le_lem_292 (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma abelian_heights_dvd_lem_114 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (abelian_heights_le_lem_292 hx hy)

private lemma abelian_heights_dvd_lem_108 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma abelian_heights_iff_lem_88 (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma abelian_heights_iff_lem_74 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma prime_iff_lem_14 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma abelian_heights_dvd_of_prime_lem_2 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, core_arithmetic_eq_lem_15176⟩ := hy
  rw [prime_iff_lem_14 hq] at hu core_arithmetic_eq_lem_15176
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    prime_iff_lem_14 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu core_arithmetic_eq_lem_15176⟩

end h_step_hyp_29752

variable {p : ℕ} [Fact p.Prime]

private lemma witt_prop_of_prime_lem_10 {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h ↦ ha ((PadicInt.norm_int_lt_one_iff_dvd a).1 h))

private lemma val_eq_lem_32 {x : ℤ_[p]} {m : ℕ}
    (hx : (p : ℤ_[p]) ^ m ∣ x ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ x) : x.valuation = m := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  rw [prime_iff_lem_14 PadicInt.prime_p] at hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (dvd_zero _)
  suffices u.valuation = 0 by rw [PadicInt.valuation_p_pow_mul _ _ hu0, this, add_zero]
  by_contra h
  have hmem := (PadicInt.mem_span_pow_iff_le_valuation u hu0 1).2 (by omega)
  exact hu (by simpa using Ideal.mem_span_singleton.1 hmem)

theorem prime_eq_lem_184 : IsPrimeValNeZeroPred12 := by
  intro p _ hp W n hn _ ⟨⟨h1, h2, h3, h4, core_arithmetic_eq_lem_23628⟩, h2'⟩ h_eq_hyp_1274
  have hq : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have h_step_hyp_22974 : IsUnit (4 : ℤ_[p]) := by
    simpa using witt_prop_of_prime_lem_10 (p := p) (a := 4) fun h ↦ by
      have := Int.le_of_dvd (by norm_num) h
      omega
  have hb2 : (p : ℤ_[p]) ^ 1 ∣ W.b₂ ∧ ¬ (p : ℤ_[p]) ^ (1 + 1) ∣ W.b₂ := by
    rw [b₂, add_comm]
    exact abelian_heights_dvd_lem_108 ((abelian_heights_iff_lem_88 h_step_hyp_22974).2 ⟨h2, h2'⟩)
      (by simpa using pow_dvd_pow_of_dvd h1 2)
  have h_step_hyp_38566 : (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h4 2) (abelian_heights_dvd_lem_114 (by omega) h1 h3)
  have h_step_hyp_34224 : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆, sq]
    exact dvd_add (abelian_heights_dvd_lem_114 (by omega) h3 h3) (dvd_mul_of_dvd_right core_arithmetic_eq_lem_23628 4)
  have h_eq_hyp_462 : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ := by
    rcases Nat.even_or_odd n with he | ho
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
        simpa [SatisfiesStarCondition, Nat.not_odd_iff_even.2 he] using h_eq_hyp_1274
      obtain ⟨k, rfl⟩ := he
      have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
        dvd_sub (sq W.a₄ ▸ abelian_heights_dvd_lem_114 (by omega) h4 h4)
          (abelian_heights_dvd_lem_114 (by omega) (dvd_mul_of_dvd_right h2 4) core_arithmetic_eq_lem_23628)
      rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
          (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
      refine abelian_heights_dvd_lem_108 (abelian_heights_iff_lem_74.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
      · exact abelian_heights_dvd_lem_114 (by omega) (abelian_heights_le_lem_292 h1 h1) core_arithmetic_eq_lem_23628
      · exact abelian_heights_dvd_lem_114 (by omega) (abelian_heights_le_lem_292 h1 h3) h4
      · exact abelian_heights_dvd_lem_114 (by omega) h2 (abelian_heights_le_lem_292 h3 h3)
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
        simpa [SatisfiesStarCondition, ho] using h_eq_hyp_1274
      have hsq : (p : ℤ_[p]) ^ (1 + (n + 3) + 1) ∣ W.b₄ ^ 2 := by
        rw [sq]
        exact abelian_heights_dvd_lem_114 (by obtain ⟨k, rfl⟩ := ho; omega) h_step_hyp_38566 h_step_hyp_38566
      have h := abelian_heights_dvd_lem_108 (abelian_heights_dvd_of_prime_lem_2 hq hb2 ⟨h_step_hyp_34224, ht⟩) (dvd_neg.2 hsq)
      rw [← sub_eq_add_neg, ← b_relation, abelian_heights_iff_lem_88 h_step_hyp_22974] at h
      rwa [show 1 + (n + 3) = n + 4 by omega] at h
  refine ⟨?_, val_eq_lem_32 (m := n + 6) ?_⟩
  · rw [c₄, sq]
    exact dvd_sub (dvd_mul_of_dvd_left (by simpa using hb2.1) _)
      (dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans h_step_hyp_38566) 24)
  have h_eq_hyp_1326 := abelian_heights_dvd_of_prime_lem_2 hq (abelian_heights_dvd_of_prime_lem_2 hq hb2 hb2) h_eq_hyp_462
  rw [show 1 + 1 + (n + 4) = n + 6 by omega] at h_eq_hyp_1326
  rw [show W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
      (9 * (W.b₂ * W.b₄ * W.b₆) - 8 * (W.b₄ * (W.b₄ * W.b₄)) - 27 * (W.b₆ * W.b₆)) by
    rw [Δ]; ring]
  refine abelian_heights_dvd_lem_108 (abelian_heights_iff_lem_74.2 h_eq_hyp_1326) (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) (abelian_heights_le_lem_292 hb2.1 h_step_hyp_38566) h_step_hyp_34224) 9
  · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) h_step_hyp_38566 (abelian_heights_le_lem_292 h_step_hyp_38566 h_step_hyp_38566)) 8
  · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) h_step_hyp_34224 h_step_hyp_34224) 27

end Corollaries.ConductorCount
