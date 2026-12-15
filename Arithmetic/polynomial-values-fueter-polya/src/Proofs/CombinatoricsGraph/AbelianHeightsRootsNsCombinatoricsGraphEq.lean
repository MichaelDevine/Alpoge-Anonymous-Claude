module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank
public import Proofs.CoreArithmetic.AbelianHeightsNs152Eq308
public import Proofs.CoreArithmetic.AbelianHeightsNs152CoreArithmeticEq
public import Proofs.AbelianHeights.AbelianHeightsNs152AbelianHeightsLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField IsDedekindDomain Arithmetic2.AbelianHeightsNs152

private theorem combinatorics_graph_eq_zero_of_prime_spectrum_lem {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) :
    valPrimeSpectrumDef_6 v (1 : L) = 0 := by
  simp [valPrimeSpectrumDef_6]

private theorem sum_prod_mem_lem_44 {L ι : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))
    (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    valPrimeSpectrumDef_6 v (∏ i ∈ s, f i) = ∑ i ∈ s, valPrimeSpectrumDef_6 v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      val_eq_lem_308 L v _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem val_iff_lem_470 {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) {z : L}
    (hz : z ≠ 0) (n : ℕ) : valPrimeSpectrumDef_6 v (z ^ n) = n * valPrimeSpectrumDef_6 v z := by
  induction n with
  | zero => simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
  | succ n ih =>
    rw [pow_succ, val_eq_lem_308 L v _ _ (pow_ne_zero n hz) hz, ih]
    push_cast
    ring

private theorem sum_lt_lem_138 {k : ℕ} (g : Fin (k + 2) → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), (g p.1 + g p.2) =
      ((k : ℤ) + 1) * ∑ a, g a := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ a b : Fin (k + 2), (if a < b then g a + g b else 0) =
      (if a < b then g a else 0) + (if a < b then g b else 0) := by
    intro a b
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if a < b then g b else 0), ← Finset.sum_add_distrib]
  have matrix_linear_exists_lem_288 : ∀ a : Fin (k + 2), ∑ b, ((if a < b then g a else 0) + (if b < a then g a else 0)) =
      ((k : ℤ) + 1) * g a := by
    intro a
    have h1 : ∀ b : Fin (k + 2), (if a < b then g a else 0) + (if b < a then g a else 0) =
        if b ≠ a then g a else 0 := by
      intro b
      rcases lt_trichotomy a b with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, matrix_linear_exists_lem_288]

private theorem combinatorics_graph_lt_lem_218 {N r n : ℕ} (hr : 0 < r) (h : N ∣ r * n) : N / Nat.gcd N r ∣ n := by
  have hg : 0 < Nat.gcd N r := Nat.gcd_pos_of_pos_right N hr
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  refine hcop.dvd_of_dvd_mul_left ?_
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right N r), ← mul_assoc, mul_comm (Nat.gcd N r),
    Nat.div_mul_cancel (Nat.gcd_dvd_left N r), hc]

private theorem combinatorics_graph_eq_lem_4654 (k : ℕ) :
    2 * ((k + 2).choose 2 : ℤ) = (k + 2) * (k + 1) ∧
      ((k + 3).choose 2 : ℤ) = (k + 2).choose 2 + (k + 2) := by
  have h1 : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at h2
  constructor
  · have := h1 (k + 1)
    have h3 : ((2 * (k + 2).choose 2 : ℕ) : ℤ) = ((k + 2) * (k + 1) : ℕ) := by exact_mod_cast this
    push_cast at h3
    exact h3
  · rw [h2]
    push_cast
    ring

theorem inj_eq_lem_144 : PrimeSpectrumStruct2 := by
  intro L _ _ N k ρ x x₀ z v hnorm hx hx₀ hz h_step_hyp_23802 h_step_hyp_55078 h_step_hyp_35970 m hm
  have hinj : Function.Injective (InjMvpolyPolyStruct ρ) := hnorm.2
  have hd : ∀ a, x - InjMvpolyPolyStruct ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a)
  have hd₀ : ∀ a, x₀ - InjMvpolyPolyStruct ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
  have h_ideal_norm_ideal_lt_hyp : ∀ a b, a ≠ b → valPrimeSpectrumDef_6 v (InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b) = 0 := by
    intro a b hab
    by_contra h
    exact h_step_hyp_23802 ⟨a, b, hab, h⟩
  have h_step_hyp_9220 : ∀ a, valPrimeSpectrumDef_6 v (x₀ - InjMvpolyPolyStruct ρ a) = 0 := by
    intro a
    by_contra h
    exact h_step_hyp_55078 ⟨a, h⟩
  obtain ⟨a₁, ha₁⟩ := h_step_hyp_35970
  set o : Fin (k + 2) → ℤ := fun a => valPrimeSpectrumDef_6 v (x - InjMvpolyPolyStruct ρ a) with ho
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a b, a ≠ b → min (o a) (o b) ≤ 0 ∧ (o a ≠ o b → min (o a) (o b) = 0) := by
    intro a b hab
    have hsub : (x - InjMvpolyPolyStruct ρ a) - (x - InjMvpolyPolyStruct ρ b) = InjMvpolyPolyStruct ρ b - InjMvpolyPolyStruct ρ a := by ring
    have coeff_ne_zero_of_val_lem : x - InjMvpolyPolyStruct ρ a ≠ x - InjMvpolyPolyStruct ρ b := fun h => hab (hinj (by linear_combination -h))
    have h := abelian_heights_ne_zero_lem_100 L v _ _ (hd a) (hd b) coeff_ne_zero_of_val_lem
    rw [hsub, h_ideal_norm_ideal_lt_hyp b a hab.symm] at h
    exact ⟨h.1, fun h' => (h.2 h').symm⟩
  have h_step_hyp_18170 : ∀ a b, a ≠ b → (x - InjMvpolyPolyStruct ρ a)⁻¹ - (x - InjMvpolyPolyStruct ρ b)⁻¹ ≠ 0 ∧
      valPrimeSpectrumDef_6 v ((x - InjMvpolyPolyStruct ρ a)⁻¹ - (x - InjMvpolyPolyStruct ρ b)⁻¹) = -(o a + o b) := by
    intro a b hab
    have hab' : InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b ≠ 0 := sub_ne_zero.mpr (hinj.ne hab)
    have heq : (x - InjMvpolyPolyStruct ρ a)⁻¹ - (x - InjMvpolyPolyStruct ρ b)⁻¹ =
        (InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b) * ((x - InjMvpolyPolyStruct ρ a)⁻¹ * (x - InjMvpolyPolyStruct ρ b)⁻¹) := by
      field_simp [hd a, hd b]
      ring
    have hi : (x - InjMvpolyPolyStruct ρ a)⁻¹ * (x - InjMvpolyPolyStruct ρ b)⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hd a)) (inv_ne_zero (hd b))
    rw [heq]
    refine ⟨mul_ne_zero hab' hi, ?_⟩
    rw [val_eq_lem_308 L v _ _ hab' hi, val_eq_lem_308 L v _ _ (inv_ne_zero (hd a)) (inv_ne_zero (hd b)),
      core_arithmetic_eq_lem_6854 L v, core_arithmetic_eq_lem_6854 L v, h_ideal_norm_ideal_lt_hyp a b hab]
    ring
  have hQ : valPrimeSpectrumDef_6 v (IsProdLtPred6 ρ x) = -((k + 2 : ℤ) * ∑ a, o a) := by
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin (k + 2))), (x - InjMvpolyPolyStruct ρ a)⁻¹ ≠ 0 :=
      fun a _ => inv_ne_zero (hd a)
    have h2 : ∀ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        (x - InjMvpolyPolyStruct ρ p.1)⁻¹ - (x - InjMvpolyPolyStruct ρ p.2)⁻¹ ≠ 0 :=
      fun p hp => (h_step_hyp_18170 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).1
    have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
        valPrimeSpectrumDef_6 v ((x - InjMvpolyPolyStruct ρ p.1)⁻¹ - (x - InjMvpolyPolyStruct ρ p.2)⁻¹) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2), -(o p.1 + o p.2) :=
      Finset.sum_congr rfl fun p hp => (h_step_hyp_18170 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).2
    unfold IsProdLtPred6
    rw [val_eq_lem_308 L v _ _ (Finset.prod_ne_zero_iff.mpr h1) (Finset.prod_ne_zero_iff.mpr h2),
      sum_prod_mem_lem_44 v _ _ h1, sum_prod_mem_lem_44 v _ _ h2, h3]
    simp only [core_arithmetic_eq_lem_6854 L v, Finset.sum_neg_distrib]
    rw [sum_lt_lem_138 o]
    ring
  have hS : (N : ℤ) ∣ ∑ a, o a := by
    have hf₀ : valPrimeSpectrumDef_6 v (prodDef_158 ρ x₀) = 0 := by
      unfold prodDef_158
      rw [sum_prod_mem_lem_44 v _ _ fun a _ => hd₀ a]
      simp [h_step_hyp_9220]
    have hf : valPrimeSpectrumDef_6 v (prodDef_158 ρ x) = ∑ a, o a := by
      unfold prodDef_158
      rw [sum_prod_mem_lem_44 v _ _ fun a _ => hd a]
    have h_le_hyp_13008 : z ^ N ≠ 0 := left_ne_zero_of_mul (hz ▸ hx)
    rw [← hf, ← hz, val_eq_lem_308 L v _ _ h_le_hyp_13008 hx₀, hf₀, add_zero]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [combinatorics_graph_eq_zero_of_prime_spectrum_lem]
    · rw [val_iff_lem_470 v (fun h => h_le_hyp_13008 (by rw [h, zero_pow hN.ne'])) N]
      exact Dvd.intro _ rfl
  obtain ⟨norm_le_lem_26, hE⟩ := combinatorics_graph_eq_lem_4654 k
  have hc0 : (0 : ℤ) ≤ ((k + 2).choose 2 : ℕ) := by positivity
  have hm' : ∀ a, m ≤ -o a := fun a => (hm a).trans_eq (core_arithmetic_eq_lem_6854 L v _)
  rw [hQ, Nat.cast_mul, hE]
  set μ := N / Nat.gcd N (k + 2) with hμ
  set c : ℤ := (((k + 2).choose 2 : ℕ) : ℤ)
  by_cases hneg : ∃ a₂, o a₂ < 0
  ·
    obtain ⟨a₂, ha₂⟩ := hneg
    have core_arithmetic_eq_lem_7230 : ∀ b, o b = o a₂ := by
      intro b
      by_cases hb : b = a₂
      · rw [hb]
      · by_contra coeff_ne_zero_of_val_lem
        have h := (artin_galois_exists_of_submodule_matrix_lem b a₂ hb).2 coeff_ne_zero_of_val_lem
        have : min (o b) (o a₂) ≤ o a₂ := min_le_right _ _
        omega
    have hsum : ∑ a, o a = (k + 2) * o a₂ := by
      rw [Finset.sum_congr rfl fun b _ => core_arithmetic_eq_lem_7230 b, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsum] at hS ⊢
    have hdvd : N ∣ (k + 2) * (o a₂).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hS
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hμt : μ ≤ (o a₂).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ha₂.ne) (combinatorics_graph_lt_lem_218 (by omega) hdvd)
    have h_le_hyp_10928 : (μ : ℤ) ≤ -o a₂ := by omega
    have h1 : (μ : ℤ) * c ≤ -o a₂ * c := mul_le_mul_of_nonneg_right h_le_hyp_10928 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₂ :=
      mul_le_mul_of_nonneg_left (hm' a₂) (by positivity)
    nlinarith
  ·
    push Not at hneg
    have hu : 0 < o a₁ := lt_of_le_of_ne (hneg a₁) (Ne.symm ha₁)
    have h_norm_ne_hyp : ∀ b, b ≠ a₁ → o b = 0 := by
      intro b hb
      have h := (artin_galois_exists_of_submodule_matrix_lem b a₁ hb).1
      have := hneg b
      omega
    have hsum : ∑ a, o a = o a₁ :=
      Finset.sum_eq_single a₁ (fun b _ hb => h_norm_ne_hyp b hb) (fun h => absurd (Finset.mem_univ a₁) h)
    rw [hsum] at hS ⊢
    have h_ne_zero_hyp_122 : (μ : ℤ) ≤ o a₁ := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · simp [hμ, hN]
        omega
      · have h_le_hyp_1094 : (N : ℤ) ≤ o a₁ := Int.le_of_dvd hu hS
        have : μ ≤ N := Nat.div_le_self _ _
        omega
    have h1 : (μ : ℤ) * c ≤ o a₁ * c := mul_le_mul_of_nonneg_right h_ne_zero_hyp_122 hc0
    have h2 : (c + (k + 2)) * m ≤ (c + (k + 2)) * -o a₁ :=
      mul_le_mul_of_nonneg_left (hm' a₁) (by positivity)
    nlinarith

end Arithmetic2.AbelianHeightsRootsNs
