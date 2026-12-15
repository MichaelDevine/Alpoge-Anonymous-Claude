import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.ArtinGalois.WittSubspaceLawsNs2IdealAbsExists

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial EffectiveForm
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem artin_galois_eq_lem_6210 (L : LinearRecurrenceNs64) (hV : Val.CoreArithmeticNs134) (hI : IsCardNatDegNeZeroPred) : IsWittSubspaceExistsPred80 := by
  refine ⟨fun p => (p.1 : ℝ) * (((p.2.1 : ℝ) + 1) ^ p.1) ^ (p.2.2 * p.1) * ((p.2.1 : ℝ) + 1) ^ (p.2.1 + 1),
    by fun_prop, fun N₀ N w => ?_⟩
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), rfl, ?_⟩
  intro K _ _ _ X s b hB IsPolyCoeffNatDegLePred6 hN hw v φ hφ h_step_hyp_29500 n core_arithmetic_le_lem_1142 hnN
  have hfp := (hV.primeDef_30 ArtinGaloisStruct462 K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have h_le_hyp_7720 : deg_ne_lem X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := ArtinGaloisNs1892.card_le_lem_802 b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : ArtinGaloisStruct462) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨h_log_ne_zero_hyp, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs1892.core_arithmetic_nonempty_lem L hV hB hφ N v h_step_hyp_29500 n i j l h_log_ne_zero_hyp hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have val_fld_1682 : v (l : ArtinGaloisStruct462) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : ArtinGaloisStruct462) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right val_fld_1682 (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine ArtinGaloisNs1892.sum_le_lem_30 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := supp_coeff_le_of_mvpoly_poly_lem_80 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro h_mem_hyp_368 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 h_mem_hyp_368
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have deriv_coeff_nat_deg_le_lem_6 : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [deriv_coeff_nat_deg_le_lem_6] at hg
      have val_fld_4070 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have h_lt_hyp_628 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * matrix_linear_dvd_of_ideal_prime_lem (⇑v) (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) val_fld_4070) h_lt_hyp_628
        _ = _ := by ring
    · obtain ⟨h_log_ne_zero_hyp, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs1892.core_arithmetic_nonempty_lem L hV hB hφ N v h_step_hyp_29500 n i j l h_log_ne_zero_hyp hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), h_mem_hyp_368 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast h_log_ne_zero_hyp
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ supp_coeff_le_of_mvpoly_poly_lem_80).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans h_le_hyp_7720

end Arithmetic2.Parshin.WittSubspaceLawsNs2.CombinatoricsGraphSumsNs2
