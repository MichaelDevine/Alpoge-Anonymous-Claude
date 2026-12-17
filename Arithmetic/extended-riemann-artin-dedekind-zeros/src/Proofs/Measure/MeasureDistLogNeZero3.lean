module

public import Proofs.Measure.MeasureZmodDistLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs853

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem dist_log_ne_zero_lem_11 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, c₁ + 200 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        dist ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
            aux_sym_9505 w.A.toAuxStruct53 B')
          ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
            (sc.T ^ (c₁ + 3))⁻¹ ∧
        aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ sc.T ∧
        aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) ∧
        dist (aux_sym_10033.aux_decl_664 R (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z)))
          (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤
            1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      0 ≤ (Fintype.card σ : ℝ) * Θ ^ 2 ∧ 0 ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 ∧
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ≤ sc.T ∧
      (∀ {Γ : Type} (f : Box N → Γ), aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) ≤ sc.T) ∧
      (∀ {Γ : Type} (f : Box Q → Γ), aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (B' o)) ≤ sc.T) ∧
      3 * sc.T ^ 2 * (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ ∧
      2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹))) ≤ sc.G ∧
      (200 : ℝ) ≤ c ∧ (100 : ℝ) ≤ sc.T ∧ 0 < (sc.T ^ (c₁ + 3))⁻¹ ∧ (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := by
  obtain ⟨aux_sym_741, hca⟩ := dist_nnreal_le_lem_18 hS (c₁ + 3)
  obtain ⟨aux_sym_3044, hcb⟩ := MeasureZmodNs16.nnreal_le_lem_56 hS (c₁ + 3)
  refine ⟨aux_sym_741 + aux_sym_3044 + c₁ + 200, by omega, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi Θ h_step_22233 h_step_49063 J σ' hσ1 h_step_41347
    R hR B' Z h_step_10233
  have h_step_26302 : aux_sym_741 ≤ c := by omega
  have h_step_44413 : aux_sym_3044 ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_11548 : (1 : ℝ) ≤ lo := h_step_14561.trans h_step_41347
  set ε : ℝ := (sc.T ^ (c₁ + 3))⁻¹ with h_step_14735
  have hε0 : 0 < ε := by positivity
  have aux_sym_3785 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hB : AuxNs2909 B' := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22755 (Γ := Box Q) (Φ := Box N))
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.comp h_step_10233 (AuxNs207.aux_lem_22134 (Φ := Box Q) (Γ := Box N))
  obtain ⟨hsq, -, -, h_step_6634⟩ := AuxNs5731.log_card_le_of_nnreal_lem hc1 hC hst h_step_11548 hhi
  have h_step_26114 : (Fintype.card σ : ℝ) ≤ sc.T := by
    have h1 := hC.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have h_step_33088 : ∀ α, Real.log (N α) ≤ sc.T / 100 := fun α => by
    have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h_step_39800 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have h1 := hC.fld_374 α
    exact (Real.log_le_log aux_sym_6804 ((le_mul_of_one_le_right aux_sym_6804.le h_step_39800).trans h1)).trans (hC.log_fld_21 α)
  have h_step_45346 : ∀ {Γ : Type} (f : Box N → Γ), aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (Z o)) ≤ sc.T := fun f =>
    MeasureDetNs.le_of_log_card_lem_3 w aux_sym_5944 f aux_sym_4786.le (log_card_le_lem_48 aux_sym_4786.le h_step_26114 h_step_33088)
  have h_step_7463 : ∀ {Γ : Type} (f : Box Q → Γ), aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 fun o => f (B' o)) ≤ sc.T := fun f =>
    MeasureDetNs.le_of_log_card_lem_3 w hB f aux_sym_4786.le (log_card_le_lem_48 aux_sym_4786.le h_step_26114 hC.log_fld_21)
  have hF : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ≤ sc.T := h_step_7463 (fun x => x)
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_35554 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_step_49918 : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt aux_sym_7333
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_23845 : 0 ≤ Θ := hm0.trans h_step_22233
  have h_step_49023 : Fintype.card σ = 0 ∨ (1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 2 ∧ (1 : ℝ) ≤ Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · exact Or.inl h0
    · right
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have h1 := h_step_6634 α
      have h2 := h_step_49063 α
      have h3 := hC.log_fld_21 α
      have aux_sym_7560 := Real.log_two_gt_d9
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      have h5 : (m : ℝ) * 0.6931471803 ≤ m * Real.log 2 := mul_le_mul_of_nonneg_left aux_sym_7560.le hm0
      refine ⟨by linarith, by linarith, by exact_mod_cast hpos⟩
  have hA : √(Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 ∧
      √(Fintype.card σ : ℝ) * Θ ≤ √(Fintype.card σ : ℝ) * Θ ^ 2 := by
    rcases h_step_49023 with h0 | ⟨h_step_36657, -, hM1⟩
    · simp [h0]
    · have h_step_28023 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 hM1
      have hs1 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (le_mul_of_one_le_right h_step_35554 h_step_28023).trans (Real.mul_self_sqrt aux_sym_7333).le
      have h_step_8675 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_step_23845 h_step_36657).trans (pow_two Θ).symm.le
      exact ⟨mul_le_mul hs1 h_step_8675 h_step_23845 aux_sym_7333, mul_le_mul_of_nonneg_left h_step_8675 h_step_35554⟩
  have hcell : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ sc.T ∧
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ≤ 2 * (√(Fintype.card σ : ℝ) * Θ) := by
    intro u hu
    rcases h_step_49023 with h0 | ⟨h_step_36657, h_step_25893, hM1⟩
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [MeasureDetNs.eq_zero_of_zmod_lem_29 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u Z]
      simp [aux_sym_2804, h0]
      linarith
    · have h2 := (hca c h_step_26302 w sc g h_step_51115 hG e st m l L q₀ N Q H hC J u hu).2.1 Z aux_sym_5944
      have h3 := (abs_le.mp h2).2
      have h_step_24035 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_step_22233 aux_sym_7333
      have hn2 : aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 ≤
          (Fintype.card σ : ℝ) * m + 1 := by linarith
      refine ⟨(pow_le_pow_iff_left₀ (aux_sym_6881 _) aux_sym_4786.le two_ne_zero).1 ?_,
        (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 ?_⟩
      · have h_step_8835 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 2) := mul_le_mul h_step_26114 h_step_25893 hm0 aux_sym_4786.le
        have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT aux_sym_4786.le).trans (pow_two sc.T).symm.le
        linarith
      · have e1 : (2 * (√(Fintype.card σ : ℝ) * Θ)) ^ 2 = 4 * ((Fintype.card σ : ℝ) * Θ ^ 2) := by
          rw [mul_pow, mul_pow, h_step_49918]; ring
        rw [e1]
        have h_step_8675 : Θ ≤ Θ ^ 2 := (le_mul_of_one_le_right h_step_23845 h_step_36657).trans (pow_two Θ).symm.le
        have e2 : (Fintype.card σ : ℝ) * Θ ≤ Fintype.card σ * Θ ^ 2 := mul_le_mul_of_nonneg_left h_step_8675 aux_sym_7333
        have aux_sym_7858 : (1 : ℝ) ≤ Fintype.card σ * Θ ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_step_36657)
        linarith
  have h_step_9407 : 3 * sc.T ^ 2 * ε ≤ (sc.T ^ c₁)⁻¹ := by
    have h_step_13241 : 0 < sc.T ^ c₁ := by positivity
    calc 3 * sc.T ^ 2 * ε = (3 / sc.T) * (sc.T ^ c₁)⁻¹ := by
          rw [h_step_14735]; field_simp; ring
      _ ≤ 1 * (sc.T ^ c₁)⁻¹ := by
          gcongr
          rw [div_le_one aux_sym_4786]; linarith
      _ = (sc.T ^ c₁)⁻¹ := one_mul _
  have h_step_22850 : 2 * (20 * sc.T * (1 + Real.log (sc.T / ε))) ≤ sc.G := by
    have e1 : sc.T / ε = sc.T ^ (c₁ + 4) := by rw [h_step_14735, div_inv_eq_mul]; ring
    have e2 : Real.log (sc.T / ε) ≤ (c₁ + 4) * sc.T := by
      rw [e1, Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos aux_sym_4786
      have h0 : (0 : ℝ) ≤ c₁ + 4 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have aux_sym_7858 : ((c₁ : ℝ) + 5) ≤ sc.T ^ (c₁ + 5) := by
      have h1 : ((c₁ + 5 : ℕ) : ℝ) < 2 ^ (c₁ + 5) := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ (c₁ + 5) ≤ sc.T ^ (c₁ + 5) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      push_cast at h1
      linarith
    have aux_sym_755 : sc.T ^ (c₁ + 9) = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have aux_sym_6595 : sc.T ^ (c₁ + 9) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have hβ : sc.T ^ c ≤ g.β := h_step_51115.2.2.2.1
    have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hβ
    have aux_sym_8197 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_10953) _
    have hTs : 100 * sc.T ≤ sc.T ^ 2 := (mul_le_mul_of_nonneg_right hT aux_sym_4786.le).trans (pow_two sc.T).symm.le
    have h_step_31637 : (40 : ℝ) ≤ sc.T ^ 2 := by linarith
    have aux_sym_10464 : 0 ≤ sc.T ^ 2 := by positivity
    have h_step_33036 : 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ (c₁ + 9) := by
      have h1 : 40 * ((c₁ : ℝ) + 5) ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) := mul_le_mul h_step_31637 aux_sym_7858 (by positivity) aux_sym_10464
      rw [aux_sym_755]
      calc 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 ≤ sc.T ^ 2 * sc.T ^ (c₁ + 5) * sc.T ^ 2 :=
            mul_le_mul_of_nonneg_right h1 aux_sym_10464
        _ = sc.T ^ 2 * sc.T ^ 2 * sc.T ^ (c₁ + 5) := by ring
    have aux_sym_8291 : 40 * sc.T * (1 + Real.log (sc.T / ε)) ≤ 40 * sc.T * (1 + (c₁ + 4) * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_23329 : sc.T ≤ sc.T ^ 2 := by linarith
    have aux_sym_1340 : 40 * sc.T * (1 + (c₁ + 4) * sc.T) ≤ 40 * ((c₁ : ℝ) + 5) * sc.T ^ 2 := by linarith
    linarith
  refine ⟨fun u hu => ?_, hA.1, hA.2, mul_nonneg aux_sym_7333 (sq_nonneg Θ), mul_nonneg h_step_35554 (sq_nonneg Θ), hF, h_step_45346, h_step_7463,
    h_step_9407, h_step_22850, by exact_mod_cast (show 200 ≤ c by omega), hT, hε0, aux_sym_3785⟩
  have hd := (hca c h_step_26302 w sc g h_step_51115 hG e st m l L q₀ N Q H hC J u hu).1 B' Z h_step_10233
  refine ⟨hd, (hcell u hu).1, (hcell u hu).2, ?_⟩
  have h_step_41279 : (0 : ℝ) < σ' := by linarith
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ h_step_41279]; linarith
  have hIn := hcb c h_step_44413 w sc g h_step_51115 hG e st m l L q₀ N Q H hC J u hu _ hρ
  have h1 := dist_le_of_nnreal_lem_70 _ hσ1 hIn (aux_sym_352 B' Z) h_step_10233
  have h2 : dist (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z))
      (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B') ≤ σ' * ε := by
    rw [AuxNs5031.of_zmod_lem_58, ← aux_sym_10020.aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left hd σ'.2
  rw [dist_comm] at h1
  linarith [dist_triangle (aux_sym_10033.aux_decl_664 R (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z)))
    (σ' • (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z))
    (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z ⊞₂ σ' • aux_sym_9505 w.A.toAuxStruct53 B')]

end aux_sym_10207.AuxNs124.AuxNs853
