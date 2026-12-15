module

public import Proofs.TensorLiouville.AbelianHeightsRootsNsMvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module Arithmetic2.AbelianHeightsNs152

namespace WittSubspaceNs850

variable {L : Type} [Field L] [NumberField L]

theorem prime_spectrum_log_le_lem (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ sumPrimeSpectrumDef_2 S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem abelian_heights_le_of_prime_spectrum_lem_24 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    sumPrimeSpectrumDef_2 (S₁ ∪ S₂) ≤ sumPrimeSpectrumDef_2 S₁ + sumPrimeSpectrumDef_2 S₂ := by
  have h := finsum_mem_union_inter (f := logNorm) h₁ h₂
  have h0 := prime_spectrum_log_le_lem (S₁ ∩ S₂)
  unfold sumPrimeSpectrumDef_2 at *
  linarith

theorem abelian_heights_le_of_prime_spectrum_lem_22 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    sumPrimeSpectrumDef_2 S₁ ≤ sumPrimeSpectrumDef_2 S₂ := by
  have hu := finsum_mem_union (f := logNorm) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := prime_spectrum_log_le_lem (S₂ \ S₁)
  unfold sumPrimeSpectrumDef_2 at *
  linarith

theorem sum_le_of_prime_spectrum_lem {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : sumPrimeSpectrumDef_2 (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, sumPrimeSpectrumDef_2 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumPrimeSpectrumDef_2]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := abelian_heights_le_of_prime_spectrum_lem_24 (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem abelian_heights_finite_lem_6 (hF : PrimeSpectrumAbsStruct6) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : prodDef_158 ρ x ≠ 0) : (IsPrimeSpectrumAbsExistsPred8 ρ x).Finite := by
  have h : IsPrimeSpectrumAbsExistsPred8 ρ x = ⋃ a, {v | valPrimeSpectrumDef_6 v (x - InjMvpolyPolyStruct ρ a) ≠ 0} := by
    ext v
    simp [IsPrimeSpectrumAbsExistsPred8]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem abelian_heights_finite_lem_10 (hF : PrimeSpectrumAbsStruct6) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : IsInjEqPred ρ) :
    (IsPrimeSpectrumAbsExistsPred6 ρ).Finite := by
  have h : IsPrimeSpectrumAbsExistsPred6 ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ valPrimeSpectrumDef_6 v (InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, core_arithmetic_eq_lem_15176⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, core_arithmetic_eq_lem_15176⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2

theorem sum_le_lem_194 (hF : PrimeSpectrumAbsStruct6) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : IsInjEqPred ρ)
    {x₀ : L} (hx₀ : prodDef_158 ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, prodDef_158 ρ (x i) ≠ 0) :
    sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i)) ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀) +
      ∑ i, sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀)) := by
  set S := IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀
  have hS : S.Finite := (abelian_heights_finite_lem_10 hF ρ hρ).union (abelian_heights_finite_lem_6 hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ S).Finite :=
    fun i _ => (abelian_heights_finite_lem_6 hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ S := by
    rintro v (core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176)
    · exact Or.inl (Or.inl core_arithmetic_eq_lem_15176)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp core_arithmetic_eq_lem_15176
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := abelian_heights_le_of_prime_spectrum_lem_22 (hS.union hU) hsub
  have h2 := abelian_heights_le_of_prime_spectrum_lem_24 hS hU
  have h3 := sum_le_of_prime_spectrum_lem Finset.univ _ hP
  linarith

theorem log_height_sum_eq_lem {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (coreArithmeticDef_2378 ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (coreArithmeticDef_2378 ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [coreArithmeticDef_2378, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [coreArithmeticDef_2378, hi]


theorem abelian_heights_le_lem_800 {N k : ℕ} (h : Hyperbolic N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem sum_le_lem_1046 {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem abelian_heights_le_lem_296 {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have h_coeff_nat_deg_eq_hyp_2 := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem abelian_heights_prop_of_abs_lem_2 {T U s CoreArithmeticNs3798 J M PolynomialRingsNs1658 D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + CoreArithmeticNs3798)
    (h₃ : CoreArithmeticNs3798 ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + PolynomialRingsNs1658)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : PolynomialRingsNs1658 ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have h_step_hyp_25766 : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with h_step_hyp_16728
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [h_step_hyp_16728]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have schemes_curves_mem_lem_272 : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have matrix_eq_zero_lem_168 : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) schemes_curves_mem_lem_272
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left h_step_hyp_25766 schemes_curves_mem_lem_272
    linarith
  have h_eq_hyp_4386 : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end WittSubspaceNs850


open WittSubspaceNs850 in
theorem witt_subspace_exists_lem_160 : WittSubspaceNs850 := by
  intro h_step_hyp_59074 h_le_hyp_88 h_step_hyp_22614 h_finrank_le_hyp_28 hF N k e κ hN
  obtain ⟨c, hc⟩ := h_step_hyp_22614 k
  obtain ⟨h_step_hyp_8266, hBA, hB0⟩ := abelian_heights_le_lem_800 hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [h_step_hyp_59250]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with h_step_hyp_60768
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← h_step_hyp_60768, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx h_eq_hyp_1326
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, logHeightDef_10 ρ (x i) with h_step_hyp_60652
  have h_ne_zero_hyp_280 : ∀ i, 0 ≤ logHeightDef_10 ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => h_ne_zero_hyp_280 i
  have prop_fld_1538 : 0 ≤ primeSpectrumLogHeightSumDef ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have h_step_hyp_45232 : ∀ i, logHeight₁ (x i) ≤ logHeightDef_10 ρ (x i) + l ∧
      primeSpectrumLogHeightSumDef ρ ≤ 3 * (k + 1) * (logHeightDef_10 ρ (x i) + l) := by
    intro i
    have h := h_step_hyp_59074 L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have h_step_hyp_35970 : ∀ i, sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀)) ≤
      (1 - δ) * logHeightDef_10 ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := h_le_hyp_88 L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact abelian_heights_le_lem_296 hA hBA hl h_step_hyp_59250 h
  have h₃ : ∑ i, sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ (x i) \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * logHeightDef_10 ρ (x i) + l) := Finset.sum_le_sum fun i _ => h_step_hyp_35970 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h_step_hyp_60652]
        simp
  have h₄ : sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine sum_le_lem_1046 (fun i => logHeightDef_10 ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have coeff_ne_zero_of_val_lem : 0 ≤ logHeightDef_10 ρ (x i) + e := add_nonneg (h_ne_zero_hyp_280 i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) coeff_ne_zero_of_val_lem
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine sum_le_lem_1046 (fun i => logHeightDef_10 ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := h_step_hyp_45232 i
    have coeff_ne_zero_of_val_lem : 0 ≤ logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) coeff_ne_zero_of_val_lem
    have h4 : logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ + e ≤ (3 * k + 4) * logHeightDef_10 ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : primeSpectrumLogHeightSumDef ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine sum_le_lem_1046 (fun i => logHeightDef_10 ρ (x i)) fun i => ?_
    linarith [(h_step_hyp_45232 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (logHeightDef_10 ρ (x i) + l) := Finset.sum_le_sum fun i _ => (h_step_hyp_45232 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← h_step_hyp_60652]
        simp
  have h₅ : logHeight (coreArithmeticDef_2378 ρ x) ≤ primeSpectrumLogHeightSumDef ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : coreArithmeticDef_2378 ρ x 0 = 1 := by simpa [coreArithmeticDef_2378] using hρ.1
    have h := h_finrank_le_hyp_28 L (coreArithmeticDef_2378 ρ x) h0
    rw [log_height_sum_eq_lem] at h
    exact h
  have h₂ := sum_le_lem_194 hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := abelian_heights_prop_of_abs_lem_2 hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl h_eq_hyp_1326 h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : logHeightDef_10 ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => h_ne_zero_hyp_280 i) (Finset.mem_univ 0)
  linarith [(h_step_hyp_45232 0).1]

end Arithmetic2.AbelianHeightsRootsNs
