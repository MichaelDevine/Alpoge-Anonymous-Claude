import Proofs.NumberField.NumberFieldMatrixEnnreal2
import Proofs.NumberField.NumberFieldNnreal4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs661
variable {A : AuxStruct6} {k : ℕ}

theorem aux_ne_lem_9 (E : A.B.AuxNs3693 k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 e) (E.aux_decl_973 e) ≠ ⊤ := by
  have sum := A.dg.summable (AuxNs4651.ev 0 e) (E.aux_decl_973 e) (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem sum_le_of_finset_lem_32 (aux_sym_4697 : AuxNs2064.AuxNs3947) (E : A.B.AuxNs3693 k) {s u : A.AuxStruct4} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.aux_sym_10349 (0, 1)) (h1 : E.aux_sym_10349 ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.auxDef_13309 ℓ (u ^ G) ((E.aux_sym_347 (0, 1)).step a) ((E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤
      AuxNs2064.finsetSumDef_89 A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.auxDef_13309 ℓ (u ^ G) ((E.aux_sym_347 (0, 1)).step a)
    ((E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 (0, 1)) E.aux_sym_5734 := E.aux_eq_lem_13012 h0 ▸ E.aux_lem_3719 h0.1
  have hI1 : aux_sym_10033.AuxNs2652 (E.aux_sym_347 ((s : A.F), 1)) E.aux_sym_5734 := E.aux_eq_lem_13012 h1 ▸ E.aux_lem_3719 h1.1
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
      have e1 : (E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.aux_sym_347 ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.aux_sym_5734 : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AuxNs4244.auxDef_13309, e0, e1]
      rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.aux_sym_5734 : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.aux_sym_5734 - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.aux_sym_5734 : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.aux_sym_347 (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.aux_sym_347 (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AuxNs4244.auxDef_13309, e0]
      rw [(A.aux_sym_68 ℓ).T.aux_sym_7315 (((A.B.aux_sym_2528 ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have aux_sym_7472 : ∀ j ∈ Finset.range (2 * E.aux_sym_5734),
      f ((E.aux_sym_5734 : ℤ) - j) ≤ (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))).toReal := by
    intro j _
    have aux_sym_5024 := aux_sym_4697 A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, AuxNs4244.auxDef_13309]
    push_cast
    exact ENNReal.toReal_mono (aux_ne_lem_9 E ℓ (j + 1)) aux_sym_5024
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), f ((E.aux_sym_5734 : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), (A.B.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))).toReal :=
        Finset.sum_le_sum aux_sym_7472
    _ = AuxNs2064.finsetSumDef_89 A E ℓ := rfl

theorem aux_le_lem_7763 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ aux_sym_10964 2000 k R H := by
  have aux_sym_5417 : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold aux_sym_10964
  push_cast at aux_sym_5417 hsq ⊢
  nlinarith [mul_nonneg hsq aux_sym_5417]

end AuxNs661

open AuxNs661 in
theorem aux_lem_952 (h_step_5812 : AuxNs2064.AuxNs5136) (aux_sym_4697 : AuxNs2064.AuxNs3947) : sumDef_19 := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.aux_sym_10349 (0, 1) := by
    have h := AuxNs3802.AuxNs1164.aux_sym_90 C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.aux_sym_10349 ((s : A.F), 1) := AuxNs3802.AuxNs1164.aux_sym_90 C hsN
  have h_step_11699 : C.aux_sym_347 0 = C.E.aux_sym_347 (0, 1) := by simp [AuxStruct6.AuxStruct209.aux_sym_347]
  have h_step_10213 : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  set aux_sym_953 : ℝ := ∑ v, A.D (z v) - A.D (C.aux_sym_347 0) + aux_sym_10964 2000 k R H with h_step_41642
  set f : ℤ → ℝ := fun a => A.B.normLogSumDef q (u ^ G) ((C.aux_sym_347 0).step a) ((C.aux_sym_347 s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ aux_sym_953 := by
    classical
    set S := (AuxNs1028.AuxStruct10.aux_decl_429 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := h_step_5812 A C.E h0 S
    rw [h_step_10213, C.aux_sym_7207] at hT
    simp only [C.aux_sym_5829] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.auxDef_13309 ℓ (u ^ G) ((C.E.aux_sym_347 (0, 1)).step a)
            ((C.E.aux_sym_347 ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AuxNs4244.normLogSumDef, Finset.mul_sum, AuxStruct6.AuxStruct209.aux_sym_347, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * AuxNs2064.finsetSumDef_89 A C.E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (sum_le_of_finset_lem_32 aux_sym_4697 C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, AuxNs2064.finsetSumDef_89 A C.E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ aux_sym_953 := by
          rw [h_step_41642, h_step_11699]
          linarith [aux_le_lem_7763 k R H]
  have aux_sym_8036 : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (f := fun a => (L : ℝ) * f a)
    (g := fun _ => aux_sym_953) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩

end aux_sym_5167.aux_sym_10058.AuxNs263
