module
public import Proofs.LinearRecurrence.CorollariesCoprimeLePred20

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_le_lem_4814 (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma prod_le_of_prime_lem_8 {m N g : ℕ} (hN : N ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ N ∨ p ≤ g) :
    naturalRadical m ≤ naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x := by
  classical
  have hsub : m.primeFactors ⊆ N.primeFactors ∪ Finset.Icc 1 g := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases h p hpp (Nat.dvd_of_mem_primeFactors hp) with h1 | h1
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, h1, hN⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hpp.one_lt.le, h1⟩)
  have hpos : 0 < naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x :=
    Nat.mul_pos (core_arithmetic_le_lem_4814 N) (Finset.prod_pos fun x hx => (Finset.mem_Icc.mp hx).1)
  refine Nat.le_of_dvd hpos ?_
  calc ∏ p ∈ m.primeFactors, p ∣ ∏ p ∈ N.primeFactors ∪ Finset.Icc 1 g, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub
    _ ∣ (∏ p ∈ N.primeFactors, p) * ∏ x ∈ Finset.Icc 1 g, x :=
        Dvd.intro _ (Finset.prod_union_inter (f := fun p => p))

private lemma combinatorics_graph_prop_of_sum_lem_54 {n : ℕ} (a : Fin (n + 1) → ℤ)
    (hsum : ∑ i, a i = 0) (hpos : ∀ t : Fin n, 0 < a t.succ) : IsSumNeZeroPred34 a := by
  classical
  have key : ∀ s : Finset (Fin (n + 1)), s.Nonempty → 0 ∉ s → 0 < ∑ i ∈ s, a i := by
    intro s hs h0
    refine Finset.sum_pos (fun i hi => ?_) hs
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_mem_of_not_mem hi h0)
    exact hpos t
  intro s hs coeff_ne_zero_of_val_lem h
  have hc : ∑ i ∈ s, a i + ∑ i ∈ sᶜ, a i = 0 := by rw [Finset.sum_add_sum_compl, hsum]
  by_cases h0 : (0 : Fin (n + 1)) ∈ s
  · have h_ne_zero_hyp_144 : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      exact coeff_ne_zero_of_val_lem
    have := key sᶜ h_ne_zero_hyp_144 (by simpa using h0)
    linarith
  · have := key s hs h0
    linarith

private lemma prod_le_of_coprime_sum_lem {g j N : ℕ} (hg : 2 ≤ g) (hj : 1 ≤ j) (hN : N ≠ 0)
    (hcop : N.Coprime g) (d e : Fin j → ℕ) (hd : ∀ t, 0 < d t ∧ d t < g)
    (hsum : N = ∑ t, d t * g ^ e t) {κ C K C' : ℝ} (hK : κ ≤ K) (hK0 : 0 ≤ K)
    (hC : C ≤ C') (val_fld_5594 : 0 ≤ C') (habc : IsAbsSumProdEqZeroPred (j + 1) κ C) :
    (N : ℝ) ≤ g * C' * ((naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K := by
  classical
  let a : Fin (j + 1) → ℤ := Fin.cons (-(N : ℤ)) fun t => ((d t * g ^ e t : ℕ) : ℤ)
  have ha0 : a 0 = -(N : ℤ) := rfl
  have convex_measure_prop_lem_1812 : ∀ t, a t.succ = ((d t * g ^ e t : ℕ) : ℤ) := fun _ => rfl
  have h_step_hyp_1454 : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_succ, ha0]
    simp only [convex_measure_prop_lem_1812]
    rw [hsum]
    push_cast
    ring
  have hpos : ∀ t : Fin j, 0 < a t.succ := fun t => by
    rw [convex_measure_prop_lem_1812]
    exact_mod_cast Nat.mul_pos (hd t).1 (pow_pos (by omega) _)
  have h_eq_hyp_8556 := combinatorics_graph_prop_of_sum_lem_54 a h_step_hyp_1454 hpos
  obtain ⟨b, hb, hb1⟩ := Finset.extract_gcd a Finset.univ_nonempty
  have hab : ∀ i, a i = Finset.univ.gcd a * b i := fun i => hb i (Finset.mem_univ i)
  have h_le_hyp_4812 : 0 ≤ Finset.univ.gcd a := by
    exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have h_ne_zero_hyp_1506 : Finset.univ.gcd a ≠ 0 := by
    intro h
    have h' := hab 0
    rw [h, zero_mul, ha0] at h'
    omega
  have h_sum_hyp_84 : ∑ i, b i = 0 := by
    have h : Finset.univ.gcd a * ∑ i, b i = 0 := by
      rw [Finset.mul_sum]
      simp_rw [← hab]
      exact h_step_hyp_1454
    exact (mul_eq_zero.mp h).resolve_left h_ne_zero_hyp_1506
  have h_step_hyp_56106 : IsSumNeZeroPred34 b := by
    intro s hs coeff_ne_zero_of_val_lem h
    apply h_eq_hyp_8556 s hs coeff_ne_zero_of_val_lem
    rw [Finset.sum_congr rfl fun i _ => hab i, ← Finset.mul_sum, h, mul_zero]
  have hbound := habc b h_sum_hyp_84 hb1 h_step_hyp_56106 0
  have h_le_hyp_14222 : ((Finset.univ.gcd a : ℤ) : ℝ) ≤ g := by
    let t : Fin j := ⟨0, hj⟩
    have h1 : (Finset.univ.gcd a).natAbs ∣ d t * g ^ e t := by
      have h : Finset.univ.gcd a ∣ a t.succ := ⟨b t.succ, hab _⟩
      rw [convex_measure_prop_lem_1812] at h
      exact Int.natAbs_dvd_natAbs.mpr h
    have h2 : (Finset.univ.gcd a).natAbs ∣ N := by
      have h : Finset.univ.gcd a ∣ a 0 := ⟨b 0, hab 0⟩
      rw [ha0] at h
      simpa using Int.natAbs_dvd_natAbs.mpr h
    have h_coprime_hyp_24 : (Finset.univ.gcd a).natAbs.Coprime (g ^ e t) :=
      (Nat.Coprime.coprime_dvd_left h2 hcop).pow_right _
    have h4 : (Finset.univ.gcd a).natAbs ≤ g :=
      (Nat.le_of_dvd (hd t).1 (h_coprime_hyp_24.dvd_of_dvd_mul_right h1)).trans (hd t).2.le
    rw [← Int.natAbs_of_nonneg h_le_hyp_4812]
    exact_mod_cast h4
  have h_le_hyp_4398 : (N : ℝ) ≤ ((Finset.univ.gcd a : ℤ) : ℝ) * |(b 0 : ℝ)| := by
    have h := hab 0
    rw [ha0] at h
    have h' : ((-(N : ℤ) : ℤ) : ℝ) = ((Finset.univ.gcd a * b 0 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    have hG : (0 : ℝ) ≤ ((Finset.univ.gcd a : ℤ) : ℝ) := by exact_mod_cast h_le_hyp_4812
    nlinarith [neg_abs_le (b 0 : ℝ), mul_le_mul_of_nonneg_left (neg_abs_le (b 0 : ℝ)) hG]
  have h_integral_hyp_2 : naturalRadical (∏ i, b i).natAbs ≤ naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x := by
    refine prod_le_of_prime_lem_8 hN fun p hp hpd => ?_
    have hpz : (p : ℤ) ∣ ∏ i, b i := Int.natCast_dvd.mpr hpd
    obtain ⟨i, -, hi⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp hpz
    have hia : (p : ℤ) ∣ a i := by
      rw [hab i]
      exact dvd_mul_of_dvd_right hi _
    cases i using Fin.cases with
    | zero =>
      left
      rw [ha0, Int.dvd_neg] at hia
      exact_mod_cast hia
    | succ t =>
      right
      rw [convex_measure_prop_lem_1812] at hia
      have hn : p ∣ d t * g ^ e t := by exact_mod_cast hia
      rcases (Nat.Prime.dvd_mul hp).mp hn with h | h
      · exact (Nat.le_of_dvd (hd t).1 h).trans (hd t).2.le
      · exact Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h)
  have hr1 : (1 : ℝ) ≤ (naturalRadical (∏ i, b i).natAbs : ℝ) := by
    exact_mod_cast core_arithmetic_le_lem_4814 _
  have hrR : (naturalRadical (∏ i, b i).natAbs : ℝ) ≤
      ((naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) := by
    exact_mod_cast h_integral_hyp_2
  have deriv_coeff_nat_deg_le_lem_6 : (naturalRadical (∏ i, b i).natAbs : ℝ) ^ κ ≤
      ((naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K :=
    (Real.rpow_le_rpow_of_exponent_le hr1 hK).trans
      (Real.rpow_le_rpow (by positivity) hrR hK0)
  have polynomial_rings_eq_lem_496 : |(b 0 : ℝ)| ≤ C' * ((naturalRadical N * ∏ x ∈ Finset.Icc 1 g, x : ℕ) : ℝ) ^ K := by
    have hnn : (0 : ℝ) ≤ (naturalRadical (∏ i, b i).natAbs : ℝ) ^ κ := by positivity
    calc |(b 0 : ℝ)| ≤ C * (naturalRadical (∏ i, b i).natAbs : ℝ) ^ κ := hbound
      _ ≤ C' * (naturalRadical (∏ i, b i).natAbs : ℝ) ^ κ := mul_le_mul_of_nonneg_right hC hnn
      _ ≤ _ := mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 val_fld_5594
  rw [mul_assoc]
  exact h_le_hyp_4398.trans (mul_le_mul h_le_hyp_14222 polynomial_rings_eq_lem_496 (abs_nonneg _) (Nat.cast_nonneg _))
private lemma prod_mem_lem_198 (g : ℕ) : ∏ x ∈ Finset.Icc 1 g, x = g.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  rw [Finset.Ico_add_one_right_eq_Icc]

theorem combinatorics_graph_eq_lem_4010 : IsLinearRecurrenceLePred12 := by
  intro κ C hf hD g hg k N val_fld_4070 hcop h_card_hyp_132
  set K : ℕ := sumDef_268 κ k with h_step_hyp_26958
  set C' : ℕ := ∑ n ∈ Finset.range (k + 2), C n with h_step_hyp_33144
  have hconst : ((sumDef_310 C κ g k : ℕ) : ℝ) =
      (g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g := by
    simp only [sumDef_310, ← h_step_hyp_26958, ← h_step_hyp_33144]
    push_cast
    ring
  change (N : ℝ) ≤ ((sumDef_310 C κ g k : ℕ) : ℝ) * (naturalRadical N : ℝ) ^ K
  rw [hconst]
  obtain ⟨E, d, hcard, hd, h_step_hyp_8094⟩ := hD g hg N
  have hr1 : (1 : ℝ) ≤ (naturalRadical N : ℝ) ^ K :=
    one_le_pow₀ (by exact_mod_cast core_arithmetic_le_lem_4814 N)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_prod_mem_hyp_4 : 0 ≤ (g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K * (naturalRadical N : ℝ) ^ K := by
    positivity
  rcases Nat.lt_or_ge E.card 2 with hE | hE
  · rcases Nat.lt_or_ge E.card 1 with val_fld_2826 | val_fld_2826
    · have h_step_hyp_4904 : E = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [h_step_hyp_4904, Finset.sum_empty] at h_step_hyp_8094
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : E.card = 1)
    rw [hx, Finset.sum_singleton] at h_step_hyp_8094
    have hdx := hd x (by simp [hx])
    have hx0 : x = 0 := by
      by_contra hx0
      have hdvd : g ∣ N := h_step_hyp_8094 ▸ Dvd.dvd.mul_left (dvd_pow_self g hx0) _
      have hgg := Nat.Coprime.coprime_dvd_left hdvd hcop
      rw [Nat.coprime_self] at hgg
      omega
    subst hx0
    rw [pow_zero, mul_one] at h_step_hyp_8094
    have h_ne_zero_hyp_1574 : (N : ℝ) ≤ g := by exact_mod_cast (h_step_hyp_8094 ▸ hdx.2).le
    calc (N : ℝ) ≤ g := h_ne_zero_hyp_1574
      _ ≤ g * (naturalRadical N : ℝ) ^ K := le_mul_of_one_le_right hg0 hr1
      _ ≤ ((g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g) * (naturalRadical N : ℝ) ^ K := by
        rw [add_mul]; linarith
  · let ι := E.equivFin.symm
    have h_step_hyp_11682 : N = ∑ t : Fin E.card, d (ι t) * g ^ (ι t : ℕ) := by
      rw [h_step_hyp_8094, ← Finset.sum_coe_sort E]
      exact (Equiv.sum_comp ι (fun x : E ↦ d x * g ^ (x : ℕ))).symm
    have hmem : E.card + 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have hκ : ((κ (E.card + 1) : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := κ) (fun i _ ↦ Nat.zero_le _) hmem
    have hC : ((C (E.card + 1) : ℕ) : ℝ) ≤ ((C' : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := C) (fun i _ ↦ Nat.zero_le _) hmem
    have h := prod_le_of_coprime_sum_lem hg (by omega) (by omega) hcop (fun t ↦ d (ι t))
      (fun t ↦ (ι t : ℕ)) (fun t ↦ hd _ (ι t).2) h_step_hyp_11682 hκ (Nat.cast_nonneg _) hC
      (Nat.cast_nonneg _) (hf _ (by omega))
    rw [prod_mem_lem_198, Real.rpow_natCast, Nat.cast_mul, mul_pow] at h
    have h2 : 0 ≤ (g : ℝ) * (naturalRadical N : ℝ) ^ K := by positivity
    calc (N : ℝ) ≤ g * C' * ((naturalRadical N : ℝ) ^ K * ((g.factorial : ℕ) : ℝ) ^ K) := h
      _ = g * C' * ((g.factorial : ℕ) : ℝ) ^ K * (naturalRadical N : ℝ) ^ K := by ring
      _ ≤ ((g : ℝ) * (C' : ℝ) * ((g.factorial : ℕ) : ℝ) ^ K + g) * (naturalRadical N : ℝ) ^ K := by
        rw [add_mul]; linarith

end Corollaries
