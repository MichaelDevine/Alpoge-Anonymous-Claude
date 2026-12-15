import Proofs.WittSubspace.AllDegreesFormDataMvpolyPolyIdeal

namespace Arithmetic2.AllDegreesForm

open Finset

private lemma deg_iff_lem_4 {r m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ mvpolyPolyIdealDef_196 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, hμ⟩
    have hd : μ.degree = k := (Finsupp.degree_eq_sum μ).trans hμ
    rw [hd]
    exact hk
  · intro h
    exact ⟨μ.degree, h, (Finsupp.degree_eq_sum μ).symm⟩

private lemma deg_le_lem_6 {r : ℕ} (μ : Fin r →₀ ℕ) (i : Fin r) : μ i ≤ μ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun j _ => Nat.zero_le (μ j)) (mem_univ i)

private lemma core_arithmetic_lt_lem_266 {x x' c c' B : ℕ} (hx : x < x') (hc : c < B) :
    x * B + c < x' * B + c' :=
  calc x * B + c < x * B + B := by omega
    _ = (x + 1) * B := by ring
    _ ≤ x' * B := Nat.mul_le_mul_right B hx
    _ ≤ x' * B + c' := Nat.le_add_right _ _

private def IsDegLtPred4 {r : ℕ} (m : ℕ) (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ℕ :=
  ((m - (μ.degree - μ i₁)) * (m + 1) + (m - μ i₂)) * (m + 1) + μ i₁

private lemma core_arithmetic_lt_lem_594 {r m : ℕ} {i₁ i₂ : Fin r} {μ ν : Fin r →₀ ℕ} (hμ : μ ∈ mvpolyPolyIdealDef_196 r m)
    (hν : ν ∈ mvpolyPolyIdealDef_196 r m) (h : IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ) : IsDegLtPred4 m i₁ i₂ ν < IsDegLtPred4 m i₁ i₂ μ := by
  have hμm := (deg_iff_lem_4.1 hμ).2
  have h_step_hyp_20860 := (deg_iff_lem_4.1 hν).2
  have hμ₁ := deg_le_lem_6 μ i₁
  have hμ₂ := deg_le_lem_6 μ i₂
  have hν₁ := deg_le_lem_6 ν i₁
  have hν₂ := deg_le_lem_6 ν i₂
  unfold IsDegLtPred4
  rcases h with (h | ⟨h₁, h₂⟩) | ⟨h₁, h₂, h₃⟩
  · exact core_arithmetic_lt_lem_266 (core_arithmetic_lt_lem_266 (by omega) (by omega)) (by omega)
  · rw [h₁]
    exact core_arithmetic_lt_lem_266 (by omega) (by omega)
  · rw [h₁, h₂]
    omega

private def coreArithmeticDef_1646 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.swap i₁ i₂) μ

private lemma core_arithmetic_eq_lem_6022 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) (j : Fin r) :
    coreArithmeticDef_1646 i₁ i₂ μ j = μ (Equiv.swap i₁ i₂ j) := by
  simp [coreArithmeticDef_1646, Finsupp.equivMapDomain_apply]

private lemma deg_eq_lem_10 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    (coreArithmeticDef_1646 i₁ i₂ μ).degree = μ.degree := by
  simp only [Finsupp.degree_eq_sum, core_arithmetic_eq_lem_6022]
  exact Equiv.sum_comp (Equiv.swap i₁ i₂) (fun j => μ j)

private lemma core_arithmetic_eq_lem_17054 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) :
    coreArithmeticDef_1646 i₁ i₂ (coreArithmeticDef_1646 i₁ i₂ μ) = μ := by
  ext j
  simp [core_arithmetic_eq_lem_6022]

private def IsDegIffPred2 (r k : ℕ) : Finset (Fin r →₀ ℕ) :=
  (range (k + 1)).biUnion fun j => finsuppAntidiag univ j

private lemma deg_iff_lem_14 {r k : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ IsDegIffPred2 r k ↔ μ.degree ≤ k := by
  simp only [IsDegIffPred2, mem_biUnion, mem_range, mem_finsuppAntidiag, subset_univ, and_true]
  constructor
  · rintro ⟨j, hj, hμ⟩
    have hd : μ.degree = j := (Finsupp.degree_eq_sum μ).trans hμ
    omega
  · intro h
    exact ⟨μ.degree, by omega, (Finsupp.degree_eq_sum μ).symm⟩

private lemma card_abs_le_lem_56 (r k : ℕ) : (IsDegIffPred2 r k).card ≤ (r + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : IsDegIffPred2 r 0 ⊆ {0} := by
      intro μ hμ
      rw [deg_iff_lem_14, Finsupp.degree_eq_sum, Nat.le_zero, sum_eq_zero_iff] at hμ
      rw [mem_singleton]
      ext j
      simpa using hμ j (mem_univ j)
    simpa using card_le_card hsub
  | succ k ih =>
    have hsub : IsDegIffPred2 r (k + 1) ⊆ ((univ : Finset (Option (Fin r))) ×ˢ IsDegIffPred2 r k).image
        fun p => p.2 + p.1.elim 0 fun i => Finsupp.single i 1 := by
      intro μ hμ
      rw [deg_iff_lem_14] at hμ
      rw [mem_image]
      by_cases hk : μ.degree ≤ k
      · exact ⟨(none, μ), mem_product.2 ⟨mem_univ _, deg_iff_lem_14.2 hk⟩, by simp⟩
      · have coeff_ne_zero_of_val_lem : ∃ i, μ i ≠ 0 := by
          by_contra core_arithmetic_eq_lem_7230
          simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
          rw [Finsupp.degree_eq_sum, sum_eq_zero fun i _ => core_arithmetic_eq_lem_7230 i] at hk
          omega
        obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
        have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
        have matrix_linear_le_lem_250 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := tsub_add_cancel_of_le hle
        have IsPolyCoeffNatDegLePred6 : (μ - Finsupp.single i 1).degree + 1 = μ.degree := by
          conv_rhs => rw [← matrix_linear_le_lem_250]
          rw [map_add, Finsupp.degree_single]
        have hν : μ - Finsupp.single i 1 ∈ IsDegIffPred2 r k := deg_iff_lem_14.2 (by omega)
        refine ⟨(some i, μ - Finsupp.single i 1), mem_product.2 ⟨mem_univ _, hν⟩, ?_⟩
        simpa using matrix_linear_le_lem_250
    calc (IsDegIffPred2 r (k + 1)).card ≤ _ := card_le_card hsub
      _ ≤ _ := card_image_le
      _ = (r + 1) * (IsDegIffPred2 r k).card := by simp [card_product]
      _ ≤ (r + 1) * (r + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (r + 1) ^ (k + 1) := by ring

private lemma core_arithmetic_eq_of_deg_lem {r : ℕ} {i₁ : Fin r} {μ : Fin r →₀ ℕ}
    (h : μ.degree = μ i₁) : μ = Finsupp.single i₁ (μ i₁) := by
  rw [Finsupp.degree_eq_sum, ← add_sum_erase _ _ (mem_univ i₁)] at h
  have hz := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i₁, μ j = 0 by omega)
  ext j
  by_cases hj : j = i₁
  · subst hj
    simp
  · rw [Finsupp.single_eq_of_ne hj]
    exact hz j (mem_erase.2 ⟨hj, mem_univ j⟩)

theorem core_arithmetic_eq_lem_12820 : IsCardDegSumExistsPred := by
  intro r m i₁ i₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let E := mvpolyPolyIdealDef_196 r m
    let code : (Fin r →₀ ℕ) → ℕ := fun μ => if h : μ ∈ E then (E.equivFin ⟨μ, h⟩ : ℕ) else 0
    have h_exp_eq_hyp_4 : ∀ μ ∈ E, code μ < E.card := by
      intro μ hμ
      simp only [code, hμ, ↓reduceDIte]
      exact (E.equivFin ⟨μ, hμ⟩).isLt
    refine ⟨fun μ => IsDegLtPred4 m i₁ i₂ μ * E.card + code μ, ?_, ?_⟩
    · intro μ hμ ν hν h
      have h_eq_hyp_322 : IsDegLtPred4 m i₁ i₂ μ = IsDegLtPred4 m i₁ i₂ ν := by
        rcases lt_trichotomy (IsDegLtPred4 m i₁ i₂ μ) (IsDegLtPred4 m i₁ i₂ ν) with hlt | heq | hgt
        · exact absurd h (ne_of_lt (core_arithmetic_lt_lem_266 hlt (h_exp_eq_hyp_4 μ hμ)))
        · exact heq
        · exact absurd h (ne_of_gt (core_arithmetic_lt_lem_266 hgt (h_exp_eq_hyp_4 ν hν)))
      have hc : code μ = code ν := by
        simp only [h_eq_hyp_322] at h
        omega
      simp only [code, show μ ∈ E from hμ, show ν ∈ E from hν, ↓reduceDIte] at hc
      have := E.equivFin.injective (Fin.ext hc)
      exact congrArg Subtype.val this
    · intro μ hμ ν hν h
      exact core_arithmetic_lt_lem_266 (core_arithmetic_lt_lem_594 hμ hν h) (h_exp_eq_hyp_4 ν hν)
  · simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    refine sum_nbij' (coreArithmeticDef_1646 i₁ i₂) (coreArithmeticDef_1646 i₁ i₂) ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      rw [deg_iff_lem_4, deg_eq_lem_10]
      exact deg_iff_lem_4.1 hμ
    · intro μ hμ
      rw [deg_iff_lem_4, deg_eq_lem_10]
      exact deg_iff_lem_4.1 hμ
    · intro μ _
      exact core_arithmetic_eq_lem_17054 i₁ i₂ μ
    · intro μ _
      exact core_arithmetic_eq_lem_17054 i₁ i₂ μ
    · intro μ _
      rw [deg_eq_lem_10, core_arithmetic_eq_lem_6022, Equiv.swap_apply_right]
  · calc (mvpolyPolyIdealDef_196 r m).card ≤ (IsDegIffPred2 r m).card := by
          refine card_le_card fun μ hμ => deg_iff_lem_14.2 ?_
          exact (deg_iff_lem_4.1 hμ).2.le
      _ ≤ (r + 1) ^ m := card_abs_le_lem_56 r m
  · have hsub : (mvpolyPolyIdealDef_196 r m).filter (fun μ => μ.degree = μ i₁) ⊆
        (Ico 1 m).image fun k => Finsupp.single i₁ k := by
      intro μ hμ
      rw [mem_filter] at hμ
      obtain ⟨h_exp_le_hyp_42, IsPolyCoeffNatDegLePred6⟩ := hμ
      rw [mem_image]
      refine ⟨μ i₁, ?_, (core_arithmetic_eq_of_deg_lem IsPolyCoeffNatDegLePred6).symm⟩
      rw [mem_Ico, ← IsPolyCoeffNatDegLePred6]
      exact deg_iff_lem_4.1 h_exp_le_hyp_42
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Ico 1 m).card := card_image_le
      _ ≤ m := by simp

theorem core_arithmetic_eq_lem_18848 : IsCardDegSumExistsPred := core_arithmetic_eq_lem_12820

end Arithmetic2.AllDegreesForm
