module
public import Proofs.Measure.MeasureZmodFilterDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureZmodNs37

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_card_le_lem_66 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  rw [eq_of_finset_lem_220 hI]
  exact aux_sym_10343.log_card_le_lem_38 _

theorem finset_card_le_lem_20 (aux_sym_2776 : ℝ) :
    ((Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋).card : ℝ) ≤ 2 * max aux_sym_2776 0 + 1 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 ⌊aux_sym_2776⌋ with hF | hF
  · have e : (((⌊aux_sym_2776⌋ + 1 - -⌊aux_sym_2776⌋).toNat : ℕ) : ℤ) = 2 * ⌊aux_sym_2776⌋ + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e' : (((⌊aux_sym_2776⌋ + 1 - -⌊aux_sym_2776⌋).toNat : ℕ) : ℝ) = 2 * (⌊aux_sym_2776⌋ : ℝ) + 1 := by
      rw [← Int.cast_natCast, e]; push_cast; ring
    rw [e']
    have h1 := Int.floor_le aux_sym_2776
    have h2 := le_max_left aux_sym_2776 0
    linarith
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    simp only [Nat.cast_zero]
    have := le_max_right aux_sym_2776 0
    linarith

theorem log_le_lem_806 (aux_sym_2776 Θ : ℝ) (aux_sym_5417 : Real.log aux_sym_2776 ≤ Θ ^ 2) :
    Real.log (2 * max aux_sym_2776 0 + 1) ≤ Θ ^ 2 + 2 := by
  have hΘ := sq_nonneg Θ
  rcases le_or_gt aux_sym_2776 1 with h1 | h1
  · have h0 := le_max_right aux_sym_2776 0
    have hpos : 0 < 2 * max aux_sym_2776 0 + 1 := by linarith
    have hle : max aux_sym_2776 0 ≤ 1 := max_le h1 zero_le_one
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have hm : max aux_sym_2776 0 = aux_sym_2776 := max_eq_left (by linarith)
    rw [hm]
    have h_step_12408 : 0 < aux_sym_2776 := by linarith
    have h3 : 2 * aux_sym_2776 + 1 ≤ 3 * aux_sym_2776 := by linarith
    have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    calc Real.log (2 * aux_sym_2776 + 1) ≤ Real.log (3 * aux_sym_2776) := Real.log_le_log (by linarith) h3
      _ = Real.log 3 + Real.log aux_sym_2776 := Real.log_mul (by norm_num) h_step_12408.ne'
      _ ≤ Θ ^ 2 + 2 := by linarith

theorem card_le_of_finset_lem_6 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ))
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) (aux_sym_2776 : ℝ) (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) :
    Fintype.card (aux_sym_8954 𝓔 N) ≤ (Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋).card ^ (κ * (m + 1)) := by
  classical
  have hmem : ∀ x α, finsetDef_400 𝓔 N x α ∈ Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋ := by
    intro x α
    have h := abs_le.mp (hR x α)
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-finsetDef_400 𝓔 N x α : ℤ) : ℝ) ≤ aux_sym_2776 := by push_cast; linarith [h.1]
      have := Int.le_floor.mpr h'
      omega
    · exact Int.le_floor.mpr h.2
  let g : aux_sym_8954 𝓔 N → (AuxStruct196 κ m → ↥(Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋)) := fun x α => ⟨finsetDef_400 𝓔 N x α, hmem x α⟩
  have hg : Function.Injective g := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  calc Fintype.card (aux_sym_8954 𝓔 N) ≤ Fintype.card (AuxStruct196 κ m → ↥(Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋)) :=
        Fintype.card_le_of_injective g hg
    _ = (Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋).card ^ (κ * (m + 1)) := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem aux_sym_6188 : ∃ c : ℕ, ∀ (C : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0)
    (i₀ kl aux_sym_2565 : ℕ), AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ Z : aux_sym_1797 → aux_sym_8954 𝓔 N, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) ∧
      (∀ Z : aux_sym_1797 → aux_sym_2880 (κ := κ) Q, Loc Z → H Z ≤ sc.T ^ (1 / 900 : ℝ)) := by
  refine ⟨18000, ?_⟩
  intro C sc g ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS 𝓔 hinj aux_sym_2776 hR aux_sym_5417 Q _ hQ
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have hT : Θ ^ 18000 ≤ sc.T := hS.fld_748
  have aux_sym_4786 : 0 ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ ((1 : ℝ) / 9000) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h_step_32386 : Θ ^ 2 ≤ u := by
    have h1 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) = Θ ^ 2 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have h2 : ((Θ ^ 2) ^ (9000 : ℕ)) ^ (((9000 : ℕ) : ℝ)⁻¹) ≤ sc.T ^ (((9000 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity)
        (by calc (Θ ^ 2) ^ (9000 : ℕ) = Θ ^ 18000 := by ring
              _ ≤ sc.T := hT) (by positivity)
    rw [h1] at h2
    rw [hu]
    convert h2 using 2
    norm_num
  have hu1 : 1 ≤ u := le_trans (by nlinarith) h_step_32386
  have h_step_13327 : sc.T ^ (1 / 900 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  have h_step_47979 : sc.T ^ (1 / 1000 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786]; norm_num
  have hK : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ * (Θ + 1) := by
    push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
    exact mul_le_mul hS.fld_2473 (by linarith) (by positivity) (by linarith)
  refine ⟨fun Z aux_sym_5944 => ?_, fun Z aux_sym_5944 => ?_⟩
  · refine (log_card_le_lem_66 aux_sym_5944).trans ?_
    rw [h_step_13327]
    have hB := finset_card_le_lem_20 aux_sym_2776
    have hc := card_le_of_finset_lem_6 𝓔 hinj aux_sym_2776 hR
    have h_step_50404 := log_le_lem_806 aux_sym_2776 Θ aux_sym_5417
    have h_step_51947 : Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_8954 𝓔 N)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have hcR : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) ≤ (2 * max aux_sym_2776 0 + 1) ^ (κ * (m + 1)) := by
          calc (Fintype.card (aux_sym_8954 𝓔 N) : ℝ)
              ≤ (((Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋).card ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
            _ = ((Finset.Icc (-⌊aux_sym_2776⌋) ⌊aux_sym_2776⌋).card : ℝ) ^ (κ * (m + 1)) := by push_cast; ring
            _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
        calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ Real.log ((2 * max aux_sym_2776 0 + 1) ^ (κ * (m + 1))) :=
              Real.log_le_log (by exact_mod_cast h0) hcR
          _ = ((κ * (m + 1) : ℕ) : ℝ) * Real.log (2 * max aux_sym_2776 0 + 1) := Real.log_pow _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h_step_50404 (by positivity)
    have ha : Θ + 1 ≤ Θ ^ 2 := by nlinarith
    have hb : Θ ^ 2 + 2 ≤ Θ ^ 3 := by nlinarith
    calc Real.log (Fintype.card (aux_sym_8954 𝓔 N)) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (Θ ^ 2 + 2) := h_step_51947
      _ ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ * Θ ^ 2 * Θ ^ 3 := by gcongr
      _ = (Θ ^ 2) ^ 3 := by ring
      _ ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h_step_32386 3
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  · refine (log_card_le_lem_66 aux_sym_5944).trans ?_
    rw [h_step_13327]
    have hcard : (Fintype.card (aux_sym_2880 (κ := κ) Q) : ℝ) = ∏ α : AuxStruct196 κ m, (Q α.2 : ℝ) := by
      rw [Fintype.card_pi]; push_cast; simp only [ZMod.card]
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h_step_42112 : 0 ≤ u ^ 9 := pow_nonneg hu0 9
    have hsum : ∑ α : AuxStruct196 κ m, Real.log (Q α.2) ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (AuxStruct196 κ m)) (fun α => Real.log (Q α.2))
        (u ^ 9 / 2) (fun α _ => by have := hQ α.2; rwa [h_step_47979] at this)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at this
      exact_mod_cast this
    have h_step_36657 : 0 ≤ Θ - 1 := by linarith
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * (u ^ 9 / 2) := hsum
      _ ≤ Θ * (Θ + 1) * (u ^ 9 / 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ Θ ^ 2 * u ^ 9 := by nlinarith [mul_nonneg (mul_nonneg h_step_42112 h_step_23845) h_step_36657]
      _ ≤ u * u ^ 9 := mul_le_mul_of_nonneg_right h_step_32386 h_step_42112
      _ = u ^ 10 := by ring

end aux_sym_10207.Filter.MeasureZmodNs37
