import Proofs.General.EnnrealNnreal3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem sum_le_of_finset_lem_8 (h5 : aux_sym_11020) {A : aux_sym_279} (d : AuxNs273 A) {k : ℕ} (E : AuxNs3693 A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.aux_sym_10349 (0, 1)) (h1 : E.aux_sym_10349 ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ) ((E.aux_sym_347 (0, 1)).step a)
      ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ AuxNs4651.aux_decl_515 E ℓ := by
  set f : ℤ → ℝ := fun a => AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.aux_sym_347 (0, 1)).step a)
    ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 := by
    have h := E.toAuxStruct29.aux_lem_3719 (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toAuxStruct29.aux_eq_lem_13012 h0] at h
  have hI1 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((s : ℚ), 1)) E.aux_sym_5734 := by
    have h := E.toAuxStruct29.aux_lem_3719 (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toAuxStruct29.aux_eq_lem_13012 h1] at h
  have h_step_36882 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.aux_sym_5734)).image (fun j : ℕ => (E.aux_sym_5734 : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.aux_sym_5734 : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.aux_sym_5734 : ℝ) := by exact_mod_cast h
      have e0 : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.aux_sym_347 (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.aux_sym_347 ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.aux_sym_5734 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AuxNs6456.auxDef_12955, e0,         e1, aux_sym_223.aux_sym_3054]
      rw [(A.pl ℓ).T.aux_sym_7315 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.aux_sym_5734 : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.aux_sym_5734 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.aux_sym_5734 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.aux_sym_347 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AuxNs6456.auxDef_12955, e0, aux_sym_279.aux_eq_lem_7196]
      rw [(A.pl ℓ).T.aux_sym_7315 bot_le, ENNReal.toReal_zero]
  have aux_sym_6589 : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have aux_sym_7472 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734),
      f ((E.aux_sym_5734 : ℤ) - j) ≤ A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) := by
    intro j _
    have h_step_21260 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [aux_sym_6589] at h_step_21260
    have aux_sym_8036 : A.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) ≠ ⊤ :=
      aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ (aux_sym_279.aux_lem_26930 E.toAuxStruct29 E.fin (j + 1)))
    simp only [hf, AuxNs6456.auxDef_12955, aux_sym_279.eq_of_matrix_lem_838]
    push_cast
    exact ENNReal.toReal_mono aux_sym_8036 h_step_21260
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), f ((E.aux_sym_5734 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1)) :=
        Finset.sum_le_sum aux_sym_7472
    _ = AuxNs4651.aux_decl_515 E ℓ := rfl

theorem aux_lem_1694 : auxDef_2920 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => AuxNs1675.logSumDef_29 A u G ((E.aux_sym_347 (0, 1)).step a)
    ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ aux_sym_953 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AuxNs6456.auxDef_12955 ℓ ((G : ℝ) * u.factorization ℓ) ((E.aux_sym_347 (0, 1)).step a)
              ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AuxNs1675.logSumDef_29, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 u, Real.log ℓ * AuxNs4651.aux_decl_515 E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_finset_lem_8 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ AuxNs1028.AuxStruct10.aux_decl_429 u, AuxNs4651.aux_decl_515 E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ aux_sym_953 d E := h1 A d k E h0 _
  have aux_sym_8036 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => aux_sym_953 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end aux_sym_5167.E.AuxNs124
