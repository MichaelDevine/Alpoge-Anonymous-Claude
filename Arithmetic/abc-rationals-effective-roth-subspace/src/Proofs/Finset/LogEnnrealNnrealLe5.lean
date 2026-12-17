import Proofs.Finset.LogEnnrealNnrealMem2
import Proofs.Matrix.MatrixDetEnnrealLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs4466
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

private theorem sum_le_of_finset_lem_8 {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.aux_sym_10349 (0, 1))
    (hs' : E.aux_sym_10349 ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ) ((E.aux_sym_347 (0, 1)).step a)
      ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ AuxNs4651.aux_decl_515 E ℓ := by
  set f : ℤ → ℝ := fun a => AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.aux_sym_347 (0, 1)).step a) ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 := by
    have h := E.toAuxStruct29.aux_lem_3719 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toAuxStruct29.aux_eq_lem_13012 h₀] at h
  have hI₁ : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((s : ℚ), 1)) E.aux_sym_5734 := by
    have h := E.toAuxStruct29.aux_lem_3719 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toAuxStruct29.aux_eq_lem_13012 hs'] at h
  have h_step_36882 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.aux_sym_5734)).image fun j : ℕ => (E.aux_sym_5734 : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.aux_sym_5734 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.aux_sym_5734 : ℝ) := by exact_mod_cast h
      have e₀ : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.aux_sym_347 (0, 1)).anti hc)
      have e₁ : (E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.aux_sym_347 ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, AuxNs6456.auxDef_12955, e₀,         e₁, aux_sym_223.aux_sym_3054]
      rw [(A.pl ℓ).T.aux_sym_7315 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.aux_sym_5734 : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.aux_sym_5734 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.aux_sym_5734 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.aux_sym_347 (0, 1)).anti hc)
      simp only [hf, AuxNs6456.auxDef_12955, e₀, aux_sym_279.aux_eq_lem_7196]
      rw [(A.pl ℓ).T.aux_sym_7315 bot_le, ENNReal.toReal_zero]
  have aux_sym_7472 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734),
      f ((E.aux_sym_5734 : ℤ) - j) ≤ A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
    intro j _
    have h := aux_le_lem_4517 E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, AuxNs6456.auxDef_12955, aux_sym_279.eq_of_matrix_lem_838]
    push_cast
    exact ENNReal.toReal_mono
      (aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ (aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), f ((E.aux_sym_5734 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ AuxNs4651.aux_decl_515 E ℓ := Finset.sum_le_sum aux_sym_7472

theorem aux_lem_19618 : auxDef_3000 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => AuxNs4896.aux_sym_10995 A u G ((E.aux_sym_347 (0, 1)).step a)
    ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ logSumDef_19 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ) ((E.aux_sym_347 (0, 1)).step a)
              ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AuxNs4896.aux_sym_10995, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 u, AuxNs4651.aux_decl_515 E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (sum_le_of_finset_lem_8 d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ logSumDef_19 d E := log_sum_le_of_finset_lem_14 d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => logSumDef_19 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end aux_sym_4781.AuxNs4466
