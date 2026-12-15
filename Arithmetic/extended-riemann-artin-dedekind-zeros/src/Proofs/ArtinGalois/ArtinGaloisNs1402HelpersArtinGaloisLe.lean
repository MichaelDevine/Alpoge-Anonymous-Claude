module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

section Helpers

theorem artin_galois_le_lem_1602 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s u := by
  simp only [coreArithmeticDef_2130]; split_ifs <;> positivity

theorem artin_galois_le_lem_972 {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [coreArithmeticDef_2130]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem artin_galois_exists_lem_1002 {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [coreArithmeticDef_2130] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem artin_galois_eq_lem_9064 {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : coreArithmeticDef_2130 η ψ s u = coreArithmeticDef_2130 η ψ s u' := by
  have key : ∀ v : ℝ, coreArithmeticDef_2130 η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [coreArithmeticDef_2130]
    by_cases core_arithmetic_eq_lem_15176 : (s : ℝ) * η ≤ v
    · simp only [core_arithmetic_eq_lem_15176, h1.1 core_arithmetic_eq_lem_15176, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => core_arithmetic_eq_lem_15176 (h1.2 h')
      simp only [core_arithmetic_eq_lem_15176, h2, ite_false]
  rw [key u, key u', h]

theorem artin_galois_lt_lem_898 (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have core_arithmetic_eq_lem_23628 : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem artin_galois_eq_lem_5336 {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h_ne_zero_hyp_434 : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) h_ne_zero_hyp_434.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) h_ne_zero_hyp_434.le
    linarith

end Helpers

theorem log_eq_zero_lem_46 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (hx : 1 ≤ ArtinGaloisNs846.x) (b : Fin ArtinGaloisNs846.I) :
    (∀ τ u, 0 ≤ ArtinGaloisNs846.CoreArithmeticNs2796 b τ u) ∧ (∀ τ u, ArtinGaloisNs846.CoreArithmeticNs2796 b τ u ≤ ArtinGaloisNs846.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log ArtinGaloisNs846.x ≤ u → ArtinGaloisNs846.CoreArithmeticNs2796 b τ u = 0) ∧ (∀ τ, IsConvexMeasureExistsPred66 R.coreArithmeticDef_826 (ArtinGaloisNs846.CoreArithmeticNs2796 b τ)) ∧
      ∀ τ, abs_le_lem_2052 R.coreArithmeticDef_826 (ArtinGaloisNs846.CoreArithmeticNs2796 b τ) (-1) (⌈Real.log ArtinGaloisNs846.x / R.coreArithmeticDef_826⌉ + 1) ≤ ArtinGaloisNs846.K + 2 := by
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have hM : 0 < R.M₀ := R.val_fld_2190
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have h_step_hyp_11026 : ∀ τ u, ArtinGaloisNs846.CoreArithmeticNs2796 b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b),
      coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≠ 0 →
      (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η ≤ u ∧ u < ArtinGaloisNs846.start ν * ArtinGaloisNs846.η + β₀ ∧ ∃ j, ArtinGaloisNs846.ψ ν τ j ≠ 0 :=
    fun ν τ u h => artin_galois_exists_lem_1002 hη (ArtinGaloisNs846.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / ArtinGaloisNs846.η⌋ = ⌊u' / ArtinGaloisNs846.η⌋ → ArtinGaloisNs846.CoreArithmeticNs2796 b τ u = ArtinGaloisNs846.CoreArithmeticNs2796 b τ u' := by
    intro τ u u' h
    rw [h_step_hyp_11026, h_step_hyp_11026]
    exact Finset.sum_congr rfl fun ν _ => artin_galois_eq_lem_9064 hη _ _ h
  have h_step_hyp_23306 : R.coreArithmeticDef_826 = ArtinGaloisNs846.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [h_step_hyp_11026]
    exact Finset.sum_nonneg fun ν _ => artin_galois_le_lem_1602 _ _ _ _
  · intro τ u
    rw [h_step_hyp_11026]
    have hn : ArtinGaloisNs846.x ≤ (ArtinGaloisNs846.sc.n : ℝ) := by rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]; exact Nat.le_ceil _
    by_cases core_arithmetic_eq_lem_7230 : ∀ ν ∈ Finset.univ.filter (fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b),
        coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u = 0
    · rw [Finset.sum_eq_zero core_arithmetic_eq_lem_7230]; positivity
    · push Not at core_arithmetic_eq_lem_7230
      obtain ⟨h_step_hyp_23374, h_lt_hyp_968, h0⟩ := core_arithmetic_eq_lem_7230
      rw [Finset.sum_eq_single_of_mem h_step_hyp_23374 h_lt_hyp_968]
      · calc _ ≤ (ArtinGaloisNs846.num h_step_hyp_23374 : ℝ) := artin_galois_le_lem_972 (ArtinGaloisNs846.prop_fld_628 h_step_hyp_23374 τ) _ _
          _ ≤ ArtinGaloisNs846.x := ArtinGaloisNs846.num_le h_step_hyp_23374
          _ ≤ _ := hn
      · intro ν hν coeff_ne_zero_of_val_lem
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hpres h_step_hyp_23374 τ u h0
        have hb : ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = ArtinGaloisNs846.core_arithmetic_eq_lem_17920 h_step_hyp_23374 := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 h_lt_hyp_968).2]
        rcases ArtinGaloisNs846.IsMatrixLePred24 ν h_step_hyp_23374 coeff_ne_zero_of_val_lem hb τ a3 polynomial_rings_eq_lem_3516 with h | h <;> linarith
  · intro τ u hu
    rw [h_step_hyp_11026]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ ArtinGaloisNs846.start ν * ArtinGaloisNs846.η := by positivity
    have h2 := ArtinGaloisNs846.abelian_heights_le_lem_1134 ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [h_step_hyp_23306]
    have e1 : u / ArtinGaloisNs846.η = u / (ArtinGaloisNs846.η / R.M₀) / R.M₀ := by field_simp
    have e2 : ArtinGaloisNs846.η / R.M₀ * ⌊u / (ArtinGaloisNs846.η / R.M₀)⌋ / ArtinGaloisNs846.η = (⌊u / (ArtinGaloisNs846.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact artin_galois_lt_lem_898 _ hM
  · intro τ
    have core_arithmetic_eq_lem_15176 : Real.log ArtinGaloisNs846.x / R.coreArithmeticDef_826 = ((ArtinGaloisNs846.K * R.M₀ : ℕ) : ℝ) := by
      rw [h_step_hyp_23306, ← ArtinGaloisNs846.matrix_linear_eq_lem_10742]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (ArtinGaloisNs846.η / R.M₀) / ArtinGaloisNs846.η = t / R.M₀ := fun t => by field_simp
    have h_ne_zero_hyp_434 : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [abs_le_lem_2052, core_arithmetic_eq_lem_15176, Int.ceil_natCast]
    have h_eq_hyp_322 : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((ArtinGaloisNs846.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => ArtinGaloisNs846.CoreArithmeticNs2796 b τ (k * R.coreArithmeticDef_826) ≠ ArtinGaloisNs846.CoreArithmeticNs2796 b τ ((k + 1) * R.coreArithmeticDef_826)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply artin_galois_eq_lem_5336 hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [h_step_hyp_23306, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (ArtinGaloisNs846.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := h_eq_hyp_322 k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) h_ne_zero_hyp_434.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (ArtinGaloisNs846.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) h_ne_zero_hyp_434.le
              linarith
          · intro k hk k' hk' matrix_linear_eq_zero_lem_1192
            have h1 := h_eq_hyp_322 k hk
            have h2 := h_eq_hyp_322 k' hk'
            simp only at matrix_linear_eq_zero_lem_1192
            rw [matrix_linear_eq_zero_lem_1192] at h1
            linarith
      _ = ArtinGaloisNs846.K + 2 := by rw [Int.card_Icc]; omega

end ArtinDedekindLSeries.ArtinGaloisNs1402
