module
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodDistLe25
public import Proofs.General.LogLe46
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem zmod_log_le_lem (hH : expNnrealDef_4) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (S z : ℝ),
    aux_sym_7899 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.AuxNs4445 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (q α) (a α)) (X : ∀ α, aux_sym_1797 → ZMod (q α)), AuxNs2909 (fun ω α => X α ω) →
      w.aux_sym_49 (w.nnrealFinsetDef J X) (S ^ c₂) (g.β * S ^ c₂) (S ^ c₁)⁻¹ := by
  intro c₁
  obtain ⟨cH, h_step_39626⟩ := hH (c₁ + 2)
  refine ⟨2 * cH + c₁ + 8, 3 * cH + 4 * c₁ + 60, ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hlq J X hX
  classical
  obtain ⟨⟨h_step_14050, -⟩, hW⟩ := hM.aux_sym_7415
  have h_step_4953 : (100 : ℝ) ≤ S := hM.fld_935.trans hM.aux_sym_7790
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_49122 : ∀ k : ℕ, (0 : ℝ) < S ^ k := fun k => pow_pos hS0 k
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.fld_767
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := hW
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h3
  have h_step_48841 : 1 ≤ g.β * S := one_le_mul_of_one_le_of_one_le h_step_10953 hS1
  have h_step_13205 : g.β * S ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hST (by linarith)
  have hpc : (g.β * S) ^ (3 * cH + 4 * c₁ + 60) ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
    pow_le_pow_left₀ (by positivity) h_step_13205 _
  have hSc : S ^ (3 * cH + 4 * c₁ + 60) ≤ sc.T ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_left₀ hS0.le hST _
  have h_step_18403 : aux_sym_4585 (3 * cH + 4 * c₁ + 60) sc g S := by
    refine ⟨hM.aux_sym_8480, hM.aux_sym_4968.trans (by linarith), hSc.trans h3, hpc.trans h4, hpc.trans h5, aux_sym_10106,
      fun P hP => ?_, h_step_21241⟩
    obtain ⟨hl, hr⟩ := h7 P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_step_49122 _) hSc
    gcongr
  have hW' : aux_sym_4585 cH sc g S := aux_sym_4585.aux_lem_21635 h_step_18403 hS1 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.aux_sym_7862 P hP).2
  have h_step_46660 : (S / S⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc S ^ (2 * 20) ≤ (g.β * S) ^ (2 * 20) := pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le h_step_10953) _
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_step_48841 (by omega)
      _ ≤ _ := hpc.trans h5
  let sc' : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := S, e := S⁻¹, τ := (S⁻¹ / S) ^ 4, G := S, lo := sc.lo, Y := sc.Y,
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := hM.log_fld_46.trans hM.aux_sym_7790, aux_sym_5686 := h_step_4953,
      aux_sym_10381 := le_rfl, aux_sym_1729 := inv_pos.2 hS0, aux_sym_2272 := (one_div S).ge, aux_sym_3445 := by positivity,
      fld_2523 := le_rfl, fld_1990 := h_step_46660 }
  have h_step_11351 : aux_sym_4585 cH sc' g sc'.T := hW'
  have aux_sym_903 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q α := fun α => by
    have hp : (g.β * S) ^ cH ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) :=
      (pow_le_pow_right₀ h_step_48841 (by omega)).trans hpc
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hY _)).trans (hq α)
  have aux_sym_4200 : ∀ α, (q α : ℝ) ≤ Real.exp sc'.T := fun α => by
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    exact (Real.log_le_iff_le_exp aux_sym_2439).1 ((hlq α).trans hM.aux_sym_7790)
  have K : ∀ α, w.AuxStruct96 sc.ω (q α) sc.n (a α) (S ^ cH) (g.β * S ^ cH) (S ^ (c₁ + 2))⁻¹
      (S ^ (4 * (c₁ + 2) + 4))⁻¹ (S ^ (c₁ + 2))⁻¹ := fun α =>
    Classical.choice (h_step_39626 w sc' g h_step_11351 (a α) (q α) (J α).aux_sym_3831 (ha α) (J α).le_one (aux_sym_903 α) (aux_sym_4200 α))
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one (by linarith)]; exact aux_sym_9572)
  have h_step_42209 : sc.e ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ :=
    calc sc.e ≤ (sc.T ^ (3 * cH + 4 * c₁ + 60))⁻¹ := h_step_14050
      _ ≤ (S ^ (3 * cH + 4 * c₁ + 60))⁻¹ := inv_anti₀ (h_step_49122 _) hSc
      _ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := inv_anti₀ (h_step_49122 _) (pow_le_pow_right₀ hS1 (by omega))
  have h_step_20004 : sc.τ ≤ (S ^ (4 * (c₁ + 2) + 4))⁻¹ := by
    have hr : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have hr0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ sc.e / sc.T := pow_le_of_le_one hr0 (hr.trans he1) (by norm_num)
      _ ≤ sc.e := hr
      _ ≤ _ := h_step_42209
  have h_step_29118 : sc.e ≤ ((S ^ (c₁ + 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    exact h_step_42209.trans (inv_anti₀ (h_step_49122 _) (pow_le_pow_right₀ hS1 (by omega)))
  have h_step_24014 : (S ^ (c₁ + 2))⁻¹ ≤ 1 / 10 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by have := le_self_pow₀ hS1 (by omega : c₁ + 2 ≠ 0); linarith)
  have h_step_25182 : (0 : ℝ) < (S ^ (c₁ + 2))⁻¹ := inv_pos.2 (h_step_49122 _)
  have hR : S ^ cH ≤ sc.G :=
    (pow_le_pow_right₀ hS1 (by omega : cH ≤ 3 * cH + 4 * c₁ + 60)).trans (hM.fld_767.trans sc.aux_sym_10381)
  have hB : g.β * S ^ cH ≤ sc.G :=
    calc g.β * S ^ cH ≤ (g.β * S) ^ (cH + 1) := by
          rw [mul_pow]
          exact mul_le_mul (le_self_pow₀ h_step_10953 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ ≤ (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := pow_le_pow_right₀ h_step_48841 (by omega)
      _ ≤ (g.β * sc.T) ^ (3 * cH + 4 * c₁ + 60) := hpc
      _ ≤ sc.G := hM.fld_2759
  have h_step_6166 : ∀ α, AuxNs2909 (X α) := of_zmod_lem_169 hX
  have hd : ∀ α, dist ((J α).Y (X α)) ((K α).Y (X α)) ≤ 6 * (S ^ (c₁ + 2))⁻¹ := fun α =>
    AuxNs4150.dist_le_of_zmod_nnreal_lem_16 w (J α) (K α) (h_step_6166 α) h_step_20004 hR hB h_step_25182 h_step_29118 h_step_24014 (h_step_24014.trans (by norm_num))
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by rw [h_step_50861]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * S := by rw [h_step_50861]; push_cast; linarith
  obtain ⟨h_step_11261, h_step_38948, h_step_25519⟩ := AuxNs4150.log_le_lem_627 (S := S) (A := S ^ cH) (β := g.β) (N := N)
    (Sc := S ^ c₁) (P := S ^ (c₁ + 2)) h_step_4953 (one_le_pow₀ hS1) h_step_10953 hN1 hN2 (one_le_pow₀ hS1) (pow_add S c₁ 2)
  have h_step_28685 : 8 * ((N : ℝ) * (S ^ cH + 2)) * (N : ℝ) ^ 3 * ((N : ℝ) * (g.β * S ^ cH) + 2000 * (N : ℝ) *
      ((N : ℝ) * (S ^ cH + 2)) * Real.log (2 * ((N : ℝ) * (S ^ cH + 2)) / (S ^ (c₁ + 2))⁻¹)) / 1 ^ 3 ≤
      sc.ω.Λ := by
    rw [one_pow, div_one]
    refine (mul_le_mul_of_nonneg_left h_step_38948 (by positivity)).trans (h_step_25519.trans ?_)
    calc g.β * ((S ^ cH) ^ 3 * S ^ c₁ * S ^ 14) = g.β * S ^ (3 * cH + c₁ + 14) := by ring
      _ ≤ g.β ^ (3 * cH + 4 * c₁ + 60) * S ^ (3 * cH + 4 * c₁ + 60) :=
          mul_le_mul (le_self_pow₀ h_step_10953 (by omega)) (pow_le_pow_right₀ hS1 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * S) ^ (3 * cH + 4 * c₁ + 60) := (mul_pow _ _ _).symm
      _ ≤ _ := hpc.trans h5
  obtain ⟨hA, -⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (by rw [h_step_50861, Finset.card_univ]; omega)
    (by omega) (fun α => (K α).Y (X α)) (fun _ => 1) sc.ω (R₀ := S ^ cH) (B₀ := g.β * S ^ cH)
    (e₀ := (S ^ (c₁ + 2))⁻¹) (e₁ := 1) (S := N * (S ^ cH + 2)) (fun α _ => (K α).mean _ (h_step_6166 α))
    (fun α _ => (K α).approx _ (h_step_6166 α)) (fun _ _ => le_rfl) (one_le_pow₀ hS1) (by positivity) h_step_25182
    (h_step_24014.trans (by norm_num)) one_pos rfl h_step_28685
  simp only [one_smul] at hA
  have h_step_20499 : w.nnrealFinsetDef J X = aux_sym_4518 Finset.univ fun α => (J α).Y (X α) := rfl
  have hdist : dist (aux_sym_4518 Finset.univ fun α => (K α).Y (X α)) (w.nnrealFinsetDef J X) ≤
      (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) := by
    rw [h_step_20499, dist_comm]
    refine (AuxNs4150.dist_sum_le_of_finset_lem_3 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => hd α).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨y, hy, hdy⟩ := hA
  refine ⟨y, hy.mono ?_ ?_, ?_⟩
  · refine h_step_11261.trans (le_of_eq ?_)
    ring
  · refine h_step_38948.trans (le_of_eq ?_)
    ring
  ·
    have hsplit : (S ^ (c₁ + 2))⁻¹ = (S ^ c₁)⁻¹ * S⁻¹ * S⁻¹ := by
      rw [pow_add, pow_two, mul_inv, mul_inv, mul_assoc]
    have aux_sym_9449 : 0 ≤ (S ^ c₁)⁻¹ := (inv_pos.2 (h_step_49122 _)).le
    have h_step_38964 : S⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_step_4953
    have aux_sym_10652 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
    have h_step_41701 : 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ ≤ 40 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hN2 h_step_25182.le
      linarith
    have hcd : (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) ≤ 6 * S * (S ^ (c₁ + 2))⁻¹ := by
      have := mul_le_mul_of_nonneg_right hσ (by positivity : (0 : ℝ) ≤ 6 * (S ^ (c₁ + 2))⁻¹)
      linarith
    have h_step_7688 : 46 * S * (S ^ (c₁ + 2))⁻¹ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by
      rw [hsplit]
      calc 46 * S * ((S ^ c₁)⁻¹ * S⁻¹ * S⁻¹) = 46 * (S * S⁻¹) * S⁻¹ * (S ^ c₁)⁻¹ := by ring
        _ = 46 * S⁻¹ * (S ^ c₁)⁻¹ := by rw [aux_sym_10652]; ring
    have hlast : 46 * S⁻¹ * (S ^ c₁)⁻¹ ≤ (S ^ c₁)⁻¹ := by
      have := mul_le_mul_of_nonneg_right h_step_38964 aux_sym_9449
      linarith
    calc dist y (w.nnrealFinsetDef J X) ≤ dist y (aux_sym_4518 Finset.univ fun α => (K α).Y (X α)) +
          dist (aux_sym_4518 Finset.univ fun α => (K α).Y (X α)) (w.nnrealFinsetDef J X) := dist_triangle _ _ _
      _ ≤ 20 * (N : ℝ) * (S ^ (c₁ + 2))⁻¹ + (Fintype.card σ : ℝ) * (6 * (S ^ (c₁ + 2))⁻¹) :=
          add_le_add hdy hdist
      _ ≤ (S ^ c₁)⁻¹ := by linarith

end aux_sym_10207
