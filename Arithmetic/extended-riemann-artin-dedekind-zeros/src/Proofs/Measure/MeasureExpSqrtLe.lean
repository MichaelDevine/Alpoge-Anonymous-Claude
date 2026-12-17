module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureIntegrableIntegralIff4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open MeasureIntegrableNs10

theorem sqrt_card_le_of_nnreal_lem_2 {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : AuxStruct286}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) ≤
        Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) ∧
      Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) ≤
        Real.sqrt (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f))) ∧
      AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f)) ≤ m * Fintype.card σ ∧
      lam * (AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f)) - AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.aux_sym_2130) hH.aux_sym_3801
  have h_step_25833 : 0 < η := hH.fld_2681
  have aux_sym_6910 : 0 < lam := by linarith [hH.aux_sym_6560]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.aux_sym_10029
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.aux_sym_4136
  have aux_sym_6142 : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.fld_864
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have h_step_9170 : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [h_step_9170] at h1
    exact h1
  have aux_sym_6640 : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with h_step_38171
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [h_step_38171, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg aux_sym_6142 h_step_25833.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have aux_sym_4735 : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [h_step_38171] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 h_step_25833.le)).trans hr
  have h_step_29361 : ∀ k : ℤ, (aux_sym_6449.aux_decl_26 h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) aux_sym_6910.le)
  have h_step_1004 : ∀ k : ℤ, (0 : ℝ) ≤ aux_sym_6449.aux_decl_26 h η lam k := fun k => (aux_sym_6449.aux_decl_26 h η lam k).2
  have h_step_10770 : ∀ k ∈ S, (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [h_step_29361, div_le_iff₀ aux_sym_6910]
    linarith [mul_le_mul_of_nonneg_left (aux_sym_4735 k hk) hh.le, hH.aux_sym_6560]
  have hlφ : ∀ k : ℤ, lam * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [h_step_29361]; field_simp
  have h_step_41106 : ∀ α j k, (auxDef_10359 A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [auxDef_10359, nnrealDef_179, aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  have h_step_48966 : ∀ α j k, k ∉ S → auxDef_10359 A f α j k = 0 := by
    intro α j k hk
    by_contra aux_sym_8036
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k aux_sym_8036))
  have h_step_19690 : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := h_step_48966 (e.up π) (f (e.lo π) k) k hk
    have h1 : (auxDef_10359 A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [h_step_41106, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have h_step_39188 : ∀ α j k, k ∉ S → nnrealDef_75 e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (h_step_19690 π k hc.2)
      fin_cases i
      · show nnrealDef_75 e h η lam A f (e.up π) j k = 0
        rw [lt_of_nnreal_lem_9 e h η lam A f π j k, if_neg hc]
        exact h_step_48966 _ j k hk
      · show nnrealDef_75 e h η lam A f (e.lo π) j k = 0
        rw [lt_of_nnreal_lem_4 e h η lam A f π j k, if_neg hc]
        exact h_step_48966 _ j k hk
    · push_neg at hα
      rw [eq_of_nnreal_lem_377 e h η lam A f α hα]
      exact h_step_48966 α j k hk
  have hP : AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (auxDef_10359 A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f α j k : ℝ) ^ 2 := by
    unfold AuxNs124.nnrealSumDef_5 aux_sym_9581
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => finset_sum_eq_lem_46 hh h_step_25833 sc.n (auxDef_10359 A f α) S (h_step_48966 α)
  have hP' : AuxNs124.nnrealSumDef_5 sc.n (aux_sym_9581 h η (nnrealDef_75 e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (nnrealDef_75 e h η lam A f α j k : ℝ) ^ 2 := by
    unfold AuxNs124.nnrealSumDef_5 aux_sym_9581
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      finset_sum_eq_lem_46 hh h_step_25833 sc.n (nnrealDef_75 e h η lam A f α) S (h_step_39188 α)
  have h_step_12338 : ∀ π k j,
      ((auxDef_10359 A f (e.up π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((auxDef_10359 A f (e.lo π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [lt_of_nnreal_lem_9 e h η lam A f π j k, lt_of_nnreal_lem_4 e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, aux_sym_514⟩ := hc
      have hu : (auxDef_10359 A f (e.up π) j k : ℝ) = A := by
        rw [h_step_41106, if_pos (by omega), mul_one]
      have hl : (auxDef_10359 A f (e.lo π) j k : ℝ) = 0 := by
        rw [h_step_41106, if_neg (by omega), mul_zero]
      have hφA : aux_sym_6449.aux_decl_26 h η lam k ≤ auxDef_10359 A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [h_step_10770 k (h_step_19690 π k aux_sym_514)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have h_step_15132 : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.aux_sym_1246 (e.up π) k
      have := hH.aux_sym_2600
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (nnrealDef_75 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (nnrealDef_75 e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((auxDef_10359 A f (e.up π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((auxDef_10359 A f (e.lo π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((auxDef_10359 A f (e.up π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((auxDef_10359 A f (e.lo π) j k : ℝ) ^ 2 - (nnrealDef_75 e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => h_step_12338 π k j, h_step_15132 π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z aux_sym_5944
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply aux_sym_5944
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have h_step_42923 : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z aux_sym_5944
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg aux_sym_5944
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (nnrealDef_75 e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [eq_of_nnreal_lem_377 e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f α j k : ℝ) ^ 2 with h_step_49587
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (nnrealDef_75 e h η lam A f α j k : ℝ) ^ 2 with h_step_13088
  set aux_sym_4881 := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0) with h_step_50929
  have h_step_17208 : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_step_13561 : 0 ≤ aux_sym_4881 := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact aux_le_lem_10118 (h_step_1004 k) (by linarith [h_step_10770 k hk])
    · exact le_refl 0
  have h_step_54300 : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (h_step_42923 (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.aux_sym_1246 (e.up π) k
        have := hH.aux_sym_2600
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (auxDef_10359 A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [h_step_41106, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_step_16767 : aux_sym_4881 ≤ 7 / 16 * Q := by
    calc aux_sym_4881 ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact aux_le_lem_7453 hA2 (h_step_1004 k) (h_step_10770 k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left h_step_54300 (by norm_num)
  have h_step_53387 : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (auxDef_10359 A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (auxDef_10359 A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (auxDef_10359 A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [h_step_41106]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := finset_sum_le_lem_4 (hH.aux_sym_1246 α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_49834 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => h_step_53387 α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [exp_finset_mem_lem_5 _ (hH.aux_sym_1246 (e.up π)), exp_finset_mem_lem_5 _ (hH.aux_sym_1246 (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.aux_sym_3472 π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) - 2 * (aux_sym_6449.aux_decl_26 h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have h_step_14864 : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have h_step_10906 : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact le_of_exp_lem_41 h_step_25833 hh (NNReal.coe_nonneg A) hA1 (h_step_1004 k) (hlφ k) (aux_sym_4735 k hk) (Real.exp_pos _) h_step_14864 h_step_10906
    · have hpos := mul_pos (mul_pos hh h_step_25833) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) h_step_25833)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * aux_sym_4881 / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [h_step_50929, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have h_step_33604 : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((aux_sym_2427.aux_decl_583 (f (e.up π))).wt η m k₀ k₁ - (aux_sym_2427.aux_decl_583 (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h_step_24581 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have h_step_20048 : 0 ≤ h * η := (mul_pos hh h_step_25833).le
  have aux_sym_514 := aux_le_lem_9780 h_step_20048 hcard (Nat.cast_nonneg (Fintype.card Pl)) h_step_24581
  have h_step_2166 : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrt_le_lem_87 h_step_25833.le h_step_2166
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) h_step_25833.le)
  · exact aux_le_lem_850 h_step_25833.le h_step_49834 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * aux_sym_4881 / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, h_step_33604, aux_sym_514]

end aux_sym_10207.aux_sym_5838.AuxNs5434
