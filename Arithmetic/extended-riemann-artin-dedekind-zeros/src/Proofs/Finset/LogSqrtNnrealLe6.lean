module

public import Proofs.Measure.MeasureIntegralExpLe3
public import Proofs.Metric.DistLogSqrtLe4
public import Proofs.Measure.MeasureZmodCoprime9
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.Metric.ZmodDistLog6
public import Proofs.Metric.ZmodDistSqrtEq
public import Proofs.Finset.ExpLogSqrtLe6
public import Proofs.Metric.DistNnrealEq6
public import Proofs.Measure.MeasureExpLogEq4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_sqrt_le_lem_90 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → aux_sym_2427} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ h_step_41925 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    AuxStruct23 w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (AuxStruct23 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, aux_sym_2427.wt (P α) η m 0 (AuxNs5455.logDef_54 η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, aux_sym_9763⟩ := zmod_coprime_le_lem_3 hH
  obtain ⟨h_step_25233, h_step_38390, hmid⟩ := log_le_lem_110 cr
  obtain ⟨h_step_17228, hfr⟩ := log_card_le_lem_122 cr
  obtain ⟨h_step_40905, h_step_36065, h_step_34892⟩ := log_le_lem_298 hH cr
  obtain ⟨h_step_31684, h_step_36265, hcop⟩ := ZmodDistNs.zmod_dist_le_lem_23 hH
  obtain ⟨h_step_23946, h_step_44182, C, aux_sym_9197, hnum⟩ := AuxNs3163.log_sqrt_le_lem_18 cr
  obtain ⟨h_step_35748, h_step_44695, hsup⟩ := log_le_lem_850 hH
  refine ⟨max (max (max h_step_25233 h_step_17228) (max h_step_40905 h_step_31684)) (max h_step_23946 h_step_35748),
    max (max (max h_step_38390 cr) (max h_step_36065 h_step_36265)) (max h_step_44182 h_step_44695), C, aux_sym_9197, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_step_550, h_step_26055⟩, h_step_30916, h_step_53287⟩, h_step_3051, h_step_22855⟩ := hce
  obtain ⟨aux_sym_3979, hM⟩ := hmid ce h_step_550
  obtain ⟨cF, hF⟩ := hfr ce h_step_26055
  obtain ⟨aux_sym_519, hB⟩ := h_step_34892 ce h_step_30916
  obtain ⟨aux_sym_6769, h_step_12434⟩ := hcop ce h_step_53287
  obtain ⟨cN, hN⟩ := hnum ce h_step_3051
  obtain ⟨cS, hS⟩ := hsup ce h_step_22855
  refine ⟨max (max (max aux_sym_3979 cF) (max aux_sym_519 aux_sym_6769)) (max cN cS), ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst h_step_12408 h_step_11209 hD0 h_step_22431 h_step_6475 h_step_52891 hm he hlo hε0 aux_sym_3785 hP
    h_step_4616 hf2 hN1 hN2 s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hst.aux_sym_4392.fld_2143
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.fld_2681
  have aux_sym_600 : η ≤ 1 / 50 := hst.step.aux_sym_6187.trans (by norm_num)
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have h_step_5602 : h_step_41925 ≤ Θ := hst.fld_583
  have sM := hst.mono (c' := aux_sym_3979) (C₀' := h_step_38390) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_1795 := hst.mono (c' := aux_sym_519) (C₀' := h_step_36065) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_8766 := hst.mono (c' := aux_sym_6769) (C₀' := h_step_36265) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_1581 := hst.mono (c' := cN) (C₀' := h_step_44182) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_8567 := hst.mono (c' := cS) (C₀' := h_step_44695) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => aux_sym_2427.wt (P α) η m 0 (AuxNs5455.logDef_54 η) with h_step_19561
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := aux_le_lem_6234 (P := P α) (m := m) hη (hst.step.aux_sym_6187.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_step_52207, h_step_42262, h_step_22412, h_step_46179, h_step_54379, h_step_55235, h_step_15685, h_step_2129, h_step_30138, h_step_36123, h_step_3838, h_step_37155, h_step_36438, h_step_37912, h_step_20023, h_step_6549, h_step_14163⟩ :=
    hN (W := W) hx aux_sym_1581 hD0 h_step_22431 h_step_6475 h_step_52891 hε0 aux_sym_3785 hlo he h_step_4616 hf2 hN1 hN2 hW
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_11388 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this aux_sym_7560.le
  have h_step_10870 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans hN1
  obtain ⟨aux_sym_8683, h_step_42453, -⟩ := h_step_12434 N hx aux_sym_8766 hm hP (fun _ => by rw [h_step_11388]; linarith) h_step_12408 h_step_11209 hD0 h_step_22431 h_step_6475 h_step_52891
    hε0 (by linarith) h_step_10870 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx aux_sym_8567 hm le_rfl
  have h_step_20624 : ∀ α, Nonempty (w.AuxNs3805 sc (2 ^ e) ((P α).aux_sym_3831 h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [h_step_11388]; exact hlo
    · rw [h_step_11388]; linarith
  let J : ∀ α, w.AuxNs3805 sc ((fun _ : σ => 2 ^ e) α) (aux_sym_9581 h η P α) := fun α => (h_step_20624 α).some
  have hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (2 ^ f α) ((P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [h_step_11388]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast h_step_4616 α
      push_cast
      exact mul_le_mul_of_nonneg_right this aux_sym_7560.le
    · rw [h_step_11388]; linarith [hfe α]
  set G := aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η) with hG
  have hβ : G.β = h := by simp [hG, aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68]
  have h_step_8966 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη aux_sym_600 hx sM h_step_22412 he h_step_46179
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, h_step_34781⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη aux_sym_600 hx sF hm
    hP hst.step.names hE h_step_54379 h_step_55235
  obtain ⟨hB1, aux_sym_4104, aux_sym_8842⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx aux_sym_1795 hm hP
    he hE
  have hI : distDef_18 w.A := fun ℓ _ _ hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  obtain ⟨aux_sym_9563, _, -, -, -, aux_sym_5944⟩ := aux_sym_9763 w hI sc G Θ (e * Real.log 2) h_step_8966 σ N (aux_sym_9581 h η P) (fun _ : σ => 2 ^ e) Ω h_step_34781
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => aux_sym_4104 α)
    (fun α Q _ h1 h2 => aux_sym_8842 α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => h_step_15685 α)
    (fun α _ => by rw [hβ]; exact h_step_2129 α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.aux_sym_9005 X hX)
    (ZmodDistNs.zmodDef_175 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨aux_sym_8683 X hX, h_step_42453 J X hX⟩) h_step_30138 h_step_36123 (by positivity) (by rw [hβ]; exact h_step_3838)
    (by positivity) h_step_37155 (by positivity) h_step_36438
  obtain ⟨st⟩ := AuxNs3163.nonempty_of_zmod_dist_lem (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ aux_sym_5944
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right h_step_14163 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η P α) = h * W α := aux_eq_lem_3592 hh hη hm (hP α)
    rw [h1, hβ, h_step_11388 e]
  obtain ⟨st', -⟩ := AuxStruct23.mono (D' := N * (D - h * (∑ α, aux_sym_2427.wt (P α) η m 0 (AuxNs5455.logDef_54 η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact h_step_20023)
    h_step_37912 h_step_6549 le_rfl st
  exact ⟨st'⟩

end aux_sym_10207.AuxNs200.AuxNs1625
