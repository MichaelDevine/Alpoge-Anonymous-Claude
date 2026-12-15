import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisNs2090

open Module IntermediateField DynamicalSetting

theorem matrix_linear_le_of_fin_place_lem_2 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, h_step_hyp_36240⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    core_arithmetic_eq_lem_15176.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at h_step_hyp_36240
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h_step_hyp_36240
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h_step_hyp_36240
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← h_step_hyp_36240]
    simp
  obtain ⟨i, hi, hle⟩ := core_arithmetic_eq_lem_15176.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
    (Finset.nonempty_range_iff.mpr hn)
  have hi' : i ≤ q.natDegree - 1 := by simp at hi; omega
  have h1 : v y ^ q.natDegree ≤ v y ^ (q.natDegree - 1) := by
    rw [← map_pow, key, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i : L) * v y ^ i ≤ 1 * v y ^ (q.natDegree - 1) := by
          gcongr
          · exact hint _
          · exact h.le
      _ = v y ^ (q.natDegree - 1) := one_mul _
  have h2 : v y ^ (q.natDegree - 1) < v y ^ q.natDegree := pow_lt_pow_right₀ h (by omega)
  linarith

end Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisNs2090

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Module IntermediateField DynamicalSetting Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisNs2090

theorem artin_galois_eq_lem_5088 : IsArtinGaloisEqPred964 := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have IsPolyCoeffNatDegLePred6 : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have h_finrank_hyp_4 : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have mvpoly_poly_ideal_exists_lem_42 : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, prop_fld_1538, h_step_hyp_39898, h_det_hyp_74⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero prop_fld_1538
  have diff_on_diff_exists_lem_8 : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log h_lt_hyp_2154 h_step_hyp_39898
  have core_arithmetic_le_lem_6836 := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have h_eq_hyp_9734 : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using mvpoly_poly_ideal_exists_lem_42
  rw [h_eq_hyp_9734] at core_arithmetic_le_lem_6836
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, prop_fld_1538, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [h_finrank_hyp_4, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
    calc Real.log M ≤ Height.logHeight₁ x := diff_on_diff_exists_lem_8
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using core_arithmetic_le_lem_6836
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v core_arithmetic_eq_lem_15176
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      h_det_hyp_74.map (algebraMap F⟮c⟯ ArtinGaloisStruct462).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : ArtinGaloisStruct462) * c := by
      show algebraMap F⟮c⟯ ArtinGaloisStruct462 ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ mvpoly_poly_ideal_exists_lem_42
    rw [he] at hI
    rw [← map_mul]
    exact matrix_linear_le_of_fin_place_lem_2 v core_arithmetic_eq_lem_15176 hI

end Arithmetic2.Parshin.LinearRecurrenceNs8
