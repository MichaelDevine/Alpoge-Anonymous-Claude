import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldNumberFieldNs28

open Module IntermediateField AuxNs5946

theorem aux_le_lem_8623 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (aux_sym_6589 : IsNonarchimedean v)
    {y : L} (hy : IsIntegral ℤ y) : v y ≤ 1 := by
  by_contra! h
  obtain ⟨q, hq, h_step_31961⟩ := hy
  have hint : ∀ z : ℤ, v (z : L) ≤ 1 := fun z =>
    aux_sym_6589.apply_intCast_le_one (by simp) (map_one v) (map_neg_eq_map v)
  have hn : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero] at h0
    simp [h0] at h_step_31961
  rw [hq.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h_step_31961
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h_step_31961
  have key : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : L) * y ^ i := by
    rw [eq_neg_iff_add_eq_zero, ← h_step_31961]
    simp
  obtain ⟨i, hi, hle⟩ := aux_sym_6589.finset_image_add_of_nonempty (fun i => (q.coeff i : L) * y ^ i)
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

end aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldNumberFieldNs28

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Module IntermediateField AuxNs5946 aux_sym_5167.AuxNs6225.aux_sym_170.IntermediateFieldNumberFieldNs28

theorem aux_lem_16411 : auxDef_5945 := by
  intro hP F _ _ _ c p hp hc
  have hint : IsIntegral F c := (show IsAlgebraic F c from ⟨p, hp, hc⟩).isIntegral
  have : FiniteDimensional F F⟮c⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ F⟮c⟯ := Module.Finite.trans F F⟮c⟯
  have : NumberField F⟮c⟯ := {}
  have aux_sym_8921 : finrank F F⟮c⟯ ≤ p.natDegree := by
    rw [adjoin.finrank hint]
    exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c hp hc)
  have h_step_7012 : finrank ℚ F⟮c⟯ = finrank ℚ F * finrank F F⟮c⟯ :=
    (Module.finrank_mul_finrank ℚ F F⟮c⟯).symm
  set x : F⟮c⟯ := AdjoinSimple.gen F c with hx
  have aux_sym_10764 : up x = c := AdjoinSimple.algebraMap_gen F c
  obtain ⟨M, aux_sym_7333, h_step_35219, h_step_41700⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have h_step_52482 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero aux_sym_7333
  have aux_sym_5417 : Real.log M ≤ Height.logHeight₁ x := Real.log_le_log h_step_52482 h_step_35219
  have aux_sym_11019 := hP.part.2 F⟮c⟯ (Fin 1) ![x] 0
  have h_step_55675 : (fun i => up (![x] i)) = ![c] := by
    funext i
    fin_cases i
    simpa using aux_sym_10764
  rw [h_step_55675] at aux_sym_11019
  have h0 : 0 ≤ ht ![c] :=
    (hP.part.1 (Fin 1) (Fin 1) ![c] ![c] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  refine ⟨M, aux_sym_7333, ?_, ?_⟩
  · have hle : (finrank ℚ F⟮c⟯ : ℝ) ≤ p.natDegree * finrank ℚ F := by
      rw [h_step_7012, mul_comm]
      exact_mod_cast Nat.mul_le_mul_right _ aux_sym_8921
    calc Real.log M ≤ Height.logHeight₁ x := aux_sym_5417
      _ ≤ finrank ℚ F⟮c⟯ * ht ![c] := by simpa using aux_sym_11019
      _ ≤ p.natDegree * finrank ℚ F * ht ![c] := mul_le_mul_of_nonneg_right hle h0
  · intro v aux_sym_6589
    have hI : IsIntegral ℤ (up ((M : F⟮c⟯) * x)) :=
      h_step_41700.map (algebraMap F⟮c⟯ aux_sym_7787).toIntAlgHom
    have he : up ((M : F⟮c⟯) * x) = (M : aux_sym_7787) * c := by
      show algebraMap F⟮c⟯ aux_sym_7787 ((M : F⟮c⟯) * x) = _
      rw [map_mul, map_natCast]
      exact congrArg _ aux_sym_10764
    rw [he] at hI
    rw [← map_mul]
    exact aux_le_lem_8623 v aux_sym_6589 hI

end aux_sym_5167.AuxNs6225.aux_sym_170
