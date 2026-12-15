import Proofs.WittSubspace.CoreArithmeticNs6FinrankSumLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs1198

variable {F : Type} [Field F] [NumberField F]

theorem sum_le_lem_1560 {r : ℕ} (f : WittSubspaceNs76 r) {m δ y u w h_step_hyp_49314 h_step_hyp_13318 : ℕ} (h_eq_hyp_5914 : MatrixLinearNs364 f m δ y) (o : Fin 6 → ℝ)
    (ho : o = ![((u + m : ℕ) : ℝ), (u : ℝ), (w : ℝ), ((f.e * y : ℕ) : ℝ), (h_step_hyp_49314 : ℝ), ((δ + 1 : ℕ) : ℝ)])
    (habc : 2 * u + m ≤ h_step_hyp_13318) (h_le_hyp_6984 : 1 ≤ h_step_hyp_13318) (h_le_hyp_10666 : 3 * δ ≤ h_step_hyp_13318)
    (hL : if f.shift then u + 1 ≤ w ∧ w ≤ u + δ + 1 ∧ h_step_hyp_49314 + u = δ + w
      else w = u + m ∧ h_step_hyp_49314 + f.k * y = δ + 1 + m) :
    f.WittSubspaceStruct284 o (o 0 + o 1 - IsLogPrimeEqPred f m δ y) ∧ ∑ s, o s ≤ 6 * (h_step_hyp_13318 : ℝ) + 3 * (IsLogPrimeEqPred f m δ y : ℝ) := by
  subst ho
  obtain ⟨-, h_step_hyp_43492, -, h_coeff_eq_hyp_48⟩ := h_eq_hyp_5914
  unfold IsLogPrimeEqPred
  cases hs : f.shift
  · simp only [hs, Bool.false_eq_true, if_false] at h_coeff_eq_hyp_48 hL ⊢
    obtain ⟨rfl, hE⟩ := hL
    obtain ⟨Q, hQ⟩ : ∃ Q, f.k * y = Q := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, f.e * y = P := ⟨_, rfl⟩
    have hrel : (f.k : ℝ) * P = f.e * Q := by rw [← hP, ← hQ]; push_cast; ring
    rw [hQ] at h_coeff_eq_hyp_48 hE ⊢
    rw [hP] at h_step_hyp_43492 ⊢
    have hPl : (P : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h_step_hyp_4898 : (h_step_hyp_49314 : ℝ) ≤ ((max P (δ + 1 + m - Q) : ℕ) : ℝ) := by exact_mod_cast (by omega : h_step_hyp_49314 ≤ max P (δ + 1 + m - Q))
    have hd : ((δ : ℝ) + 1) ≤ P := by exact_mod_cast h_step_hyp_43492
    have h_exp_le_hyp_114 : (h_step_hyp_49314 : ℝ) + Q = δ + 1 + m := by exact_mod_cast hE
    have h_eq_hyp_1510 : (2 * u + m : ℝ) ≤ h_step_hyp_13318 := by exact_mod_cast habc
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp [hs]
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination -(f.e : ℝ) * h_exp_le_hyp_114 - hrel
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast at hPl h_step_hyp_4898 ⊢
      refine ⟨by linarith, by linarith, by linarith, by simp [hs]⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      push_cast at hPl h_step_hyp_4898 ⊢
      linarith
  · simp only [hs, if_true] at h_coeff_eq_hyp_48 hL ⊢
    obtain ⟨rfl, he, hk, rfl⟩ := h_coeff_eq_hyp_48
    obtain ⟨hw1, core_arithmetic_exists_lem_718, hE⟩ := hL
    have h_step_hyp_7718 : (u : ℝ) + 1 ≤ w := by exact_mod_cast hw1
    have h_eq_hyp_2336 : (w : ℝ) ≤ u + δ + 1 := by exact_mod_cast core_arithmetic_exists_lem_718
    have h_exp_le_hyp_114 : (h_step_hyp_49314 : ℝ) + u = δ + w := by exact_mod_cast hE
    have h_eq_hyp_1510 : (2 * u : ℝ) ≤ h_step_hyp_13318 := by exact_mod_cast (by omega : 2 * u ≤ h_step_hyp_13318)
    have hfin : (3 * u + 2 * δ + 4 : ℝ) ≤ 6 * h_step_hyp_13318 := by exact_mod_cast (by omega : 3 * u + 2 * δ + 4 ≤ 6 * h_step_hyp_13318)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s; fin_cases s <;> simp <;> positivity
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      exact ⟨by simp, by linarith, by simp [hs]⟩
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he, hk]
      push_cast
      linear_combination -((δ : ℝ) + 1) * h_exp_le_hyp_114
    · simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [he]
      push_cast
      refine ⟨by linarith, by linarith, by linarith, fun _ => by linarith⟩
    · simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.sum_univ_zero]
      rw [he]
      push_cast
      linarith

end WittSubspaceNs1198

open WittSubspaceNs1198 in
theorem polynomial_rings_eq_lem_4570 : WittSubspaceNs1198 := by
  intro hR hT hL hP F _ _ x θ a b r f S m y hB hf hS
  obtain ⟨π, A, n, E, L, hπ, hn, hE, h_le_hyp_4022, h_log_abs_hyp_20, h_ne_zero_hyp_1368, hrel, h_le_hyp_9456, artinGaloisDef_678, linear_recurrence_exists_of_matrix_lem_4, coreArithmeticDef_2880, polynomialRingsDef_94, artinGaloisDef_670, artinGaloisDef_1418, fn, coreArithmeticDef_1330, h_step_hyp_30152⟩ :=
    witt_subspace_ne_zero_of_prime_spectrum_ideal_lem hR hT hL hP hB hf hS
  obtain ⟨h_ne_zero_hyp_608, h_ne_zero_hyp_656, h_le_hyp_7220, h_step_hyp_29242, hsum⟩ := prime_spectrum_le_lem_4 hB f.matrixDef_10
  have hθ := polynomial_rings_le_lem_10 hB
  have hw : f.mvpolyPolyIdealDef = ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7] := by
    rcases f with f | f
    · rfl
    · simp at hf
  refine ⟨![π ^ f.e, E, n, 1, A], ?_⟩
  have hfst : aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) f.computable_eq_lem_10 = ![a, b, a + b] f.matrixDef_10 := by
    unfold WittSubspaceNs76.computable_eq_lem_10; generalize f.matrixDef_10 = j; fin_cases j <;> simp [matrixDef_458]
  have hsnd : aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) f.snd = ![b, a, a] f.matrixDef_10 := by
    unfold WittSubspaceNs76.snd; generalize f.matrixDef_10 = j; fin_cases j <;> simp [matrixDef_458]
  have h_step_hyp_62560 : ∀ i, aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) (f.coreArithmeticDef_646 i) = ![π ^ f.e, E, n, 1, A] i :=
    fun i => by simp [WittSubspaceNs76.coreArithmeticDef_646, matrixDef_458]
  have hunit : aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) f.tensor_liouville_prop_lem_2 = 1 := by
    unfold WittSubspaceNs76.tensor_liouville_prop_lem_2; split_ifs <;> simp [h_step_hyp_62560]
  have htop : aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) f.top = L := by
    unfold WittSubspaceNs76.top; rw [h_log_abs_hyp_20]; split_ifs <;> simp [h_step_hyp_62560, hfst, hsnd]
  have sumDef_264 : ∀ s, aeval (matrixDef_458 a b ![π ^ f.e, E, n, 1, A]) (f.sum_eq_lem_32 s) =
      ![![a, b, a + b] f.matrixDef_10, ![b, a, a] f.matrixDef_10, L, π ^ f.e, E, n] s := by
    intro s; fin_cases s <;> simp [WittSubspaceNs76.sum_eq_lem_32, hfst, hsnd, htop, h_step_hyp_62560]
  have sY : logHeightFinrankDef_2 (π ^ f.e) ≤ ((7 * f.e : ℕ) : ℝ) * θ := by
    calc logHeightFinrankDef_2 (π ^ f.e) ≤ f.e * logHeightFinrankDef_2 π := abs_le_lem_486 _ _
      _ ≤ f.e * (7 * θ) := by gcongr
      _ = _ := by push_cast; ring
  refine ⟨⟨⟨by simp, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hw]
    fin_cases i
    · exact ⟨artinGaloisDef_670, sY⟩
    · exact ⟨artinGaloisDef_1418, artinGaloisDef_678⟩
    · exact ⟨fn, linear_recurrence_exists_of_matrix_lem_4⟩
    · refine ⟨by simpa using (hR (𝓞 F) 2).1 1, ?_⟩
      simpa [witt_subspace_eq_zero_lem_246] using (by linarith : (0 : ℝ) ≤ 7 * θ)
    · exact ⟨coreArithmeticDef_1330, by simpa using coreArithmeticDef_2880⟩
  · simp only [WittSubspaceNs76.mvpolyPolyAbsDef_2, map_sub, map_pow, map_mul, h_step_hyp_62560, htop, hunit, hsnd]
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [sub_eq_zero, hrel]
    ring
  · intro s
    rw [sumDef_264]
    fin_cases s
    · exact ⟨h_ne_zero_hyp_608, by simpa [WittSubspaceNs76.polynomialRingsDef_520] using h_le_hyp_7220⟩
    · exact ⟨h_ne_zero_hyp_656, by simpa [WittSubspaceNs76.polynomialRingsDef_520] using h_step_hyp_29242⟩
    · exact ⟨h_le_hyp_4022, by simpa [WittSubspaceNs76.polynomialRingsDef_520] using polynomialRingsDef_94⟩
    · refine ⟨pow_ne_zero _ hπ, ?_⟩
      simp only [WittSubspaceNs76.polynomialRingsDef_520, hw]
      simpa using sY
    · refine ⟨hE, ?_⟩
      simp only [WittSubspaceNs76.polynomialRingsDef_520, hw]
      simpa using artinGaloisDef_678
    · refine ⟨hn, ?_⟩
      simp only [WittSubspaceNs76.polynomialRingsDef_520, hw]
      simpa using linear_recurrence_exists_of_matrix_lem_4
  · intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_step_hyp_33162, hm, h_eq_hyp_5914⟩ := hS v core_arithmetic_eq_lem_15176
    obtain ⟨prop_fld_54, h_eq_hyp_8556, h_step_hyp_62280⟩ := h_step_hyp_30152 v core_arithmetic_eq_lem_15176
    have hpo : infPlacePrimeSpectrumDef f a b ![π ^ f.e, E, n, 1, A] v =
        ![((nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) + m v : ℕ) : ℝ), (nat_deg_exists_lem v (![b, a, a] f.matrixDef_10) : ℝ), (nat_deg_exists_lem v L : ℝ),
          ((f.e * y v : ℕ) : ℝ), (nat_deg_exists_lem v E : ℝ), ((idealPrimeSpectrumDef v + 1 : ℕ) : ℝ)] := by
      funext s
      unfold infPlacePrimeSpectrumDef
      rw [sumDef_264]
      fin_cases s <;> simp [hm, artin_galois_eq_lem_18 v hπ, prop_fld_54, h_eq_hyp_8556]
    have h_step_hyp_27520 : nat_deg_exists_lem v n + nat_deg_exists_lem v L = f.k * nat_deg_exists_lem v π + (nat_deg_exists_lem v E + nat_deg_exists_lem v (![b, a, a] f.matrixDef_10)) := by
      have := congrArg (nat_deg_exists_lem v) hrel
      rwa [artin_galois_ne_zero_lem_4 v hn h_le_hyp_4022, artin_galois_ne_zero_lem_4 v (pow_ne_zero _ hπ) (mul_ne_zero hE h_ne_zero_hyp_656), artin_galois_eq_lem_18 v hπ,
        artin_galois_ne_zero_lem_4 v hE h_ne_zero_hyp_656] at this
    have h_le_hyp_6984 : 1 ≤ nat_deg_exists_lem v (a * b * (a + b)) := (poly_ideal_iff_lem v hB.eq.2 1).1 (by rwa [pow_one])
    refine sum_le_lem_1560 f h_eq_hyp_5914 _ hpo ?_ h_le_hyp_6984 (polynomial_rings_le_of_prime_spectrum_lem hB v) ?_
    · have := hsum v
      rw [hm] at this
      omega
    · obtain ⟨-, -, -, h_coeff_eq_hyp_48⟩ := h_eq_hyp_5914
      cases hs : f.shift
      · simp only [hs, Bool.false_eq_true, if_false] at h_log_abs_hyp_20 h_coeff_eq_hyp_48 ⊢
        subst h_log_abs_hyp_20
        rw [hm, prop_fld_54, h_eq_hyp_8556] at h_step_hyp_27520
        refine ⟨hm, ?_⟩
        generalize f.k * y v = Q at h_step_hyp_27520 ⊢
        omega
      · simp only [hs, if_true] at h_coeff_eq_hyp_48 ⊢
        obtain ⟨-, -, hk, hy⟩ := h_coeff_eq_hyp_48
        rw [prop_fld_54, h_eq_hyp_8556, hk, hy] at h_step_hyp_27520
        obtain ⟨h1, h2⟩ := h_step_hyp_62280 hs
        exact ⟨h1, h2, by omega⟩

end Arithmetic2.Flat.CoreArithmeticNs6
