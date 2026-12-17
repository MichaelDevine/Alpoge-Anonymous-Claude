module

public import Proofs.General.LogNnrealLe3
public import Proofs.General.ExpLogSqrt9
public import Proofs.Measure.MeasureIntegralDistEq
public import Proofs.Measure.MeasureIntegralExpLe3
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.ZMod.ZmodLogSqrtEq2
public import Proofs.Finset.ExpLogSqrtEq
public import Proofs.Metric.ZmodDistLogMem
public import Proofs.Metric.DistNnrealEq6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem log_sqrt_le_lem_7 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ} {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → aux_sym_2427} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ h_step_41925 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) → (∀ α, (P α).AuxNs149 m 0 (AuxNs5455.logDef_54 η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    LogSqrtNnrealStruct w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : AuxStruct302 w (Box fun _ : σ × Fin N => 2 ^ ex),
      AuxNs243 v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, aux_sym_2427.wt (nnrealDef_87 θ K α) η m 0 (AuxNs5455.logDef_54 η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      AuxNs462 v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, ZmodDistLogStruct2 w sc (2 ^ e₃) (aux_sym_9581 h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, aux_sym_7357.ZmodNnrealStruct (ζ p)) →
        Le zmodDef_292 v (AuxStruct302.aux_decl_151 fun p => (ζ p).toAuxStruct302) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := zmod_dist_le_lem_35 hH
  obtain ⟨h_step_25233, h_step_38390, hmid⟩ := log_le_lem_110 cr
  obtain ⟨h_step_17228, hfr⟩ := log_card_le_lem_122 cr
  obtain ⟨h_step_40905, h_step_36065, h_step_34892⟩ := log_le_lem_298 hH cr
  obtain ⟨h_step_31684, h_step_36265, hcop⟩ := ZmodDistNs.zmod_dist_le_lem_23 hH
  obtain ⟨h_step_23946, h_step_44182, C, aux_sym_9197, hnum⟩ := AuxNs1851.aux_le_lem_6443 cr
  obtain ⟨h_step_35748, h_step_44695, hsup⟩ := log_le_lem_850 hH
  obtain ⟨h_step_52091, hfac⟩ := aux_le_lem_7664 0
  refine ⟨max (max (max h_step_25233 h_step_17228) (max h_step_40905 h_step_31684)) (max (max h_step_23946 h_step_35748) h_step_52091),
    max (max (max h_step_38390 cr) (max h_step_36065 h_step_36265)) (max h_step_44182 h_step_44695), C, aux_sym_9197, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨h_step_550, h_step_26055⟩, h_step_30916, h_step_53287⟩, ⟨h_step_3051, h_step_22855⟩, h_step_2557⟩ := hce
  obtain ⟨aux_sym_3979, hM⟩ := hmid ce h_step_550
  obtain ⟨cF, hF⟩ := hfr ce h_step_26055
  obtain ⟨aux_sym_519, hB⟩ := h_step_34892 ce h_step_30916
  obtain ⟨aux_sym_6769, h_step_12434⟩ := hcop ce h_step_53287
  obtain ⟨cN, hN⟩ := hnum ce h_step_3051
  obtain ⟨cS, hS⟩ := hsup ce h_step_22855
  obtain ⟨aux_sym_10075, h_step_16102⟩ := hfac ce h_step_2557
  refine ⟨max (max (max aux_sym_3979 cF) (max aux_sym_519 aux_sym_6769)) (max (max cN cS) aux_sym_10075), ?_⟩
  intro B x h_step_41925 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst aux_sym_8118 aux_sym_3777 h_step_12408 h_step_11209 hD0 h_step_22431
    h_step_6475 h_step_52891 hm he aux_sym_6035 hδ1 h_step_10635 h_step_21177 hε0 aux_sym_3785 hK hP h_step_24673 h_step_9269 h_step_47883 h_step_22552 hex hlo hN1 hN2 aux_sym_4919
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans hst.aux_sym_4392.fld_2143
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.fld_2681
  have aux_sym_600 : η ≤ 1 / 50 := hst.step.aux_sym_6187.trans (by norm_num)
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := aux_sym_3979) (C₀' := h_step_38390) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_1795 := hst.mono (c' := aux_sym_519) (C₀' := h_step_36065) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_8766 := hst.mono (c' := aux_sym_6769) (C₀' := h_step_36265) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have aux_sym_1581 := hst.mono (c' := cN) (C₀' := h_step_44182) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have aux_sym_8567 := hst.mono (c' := cS) (C₀' := h_step_44695) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have h_step_34083 := hst.mono (c' := aux_sym_10075) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, h_step_4520, -⟩ := h_step_16102 hx h_step_34083
  set aux_sym_2849 : σ ⊕ σ → aux_sym_2427 := Sum.elim P (nnrealDef_87 θ K) with h_step_20098
  have h_step_44532 : ∀ α, (aux_sym_2849 α).AuxNs149 m 0 (AuxNs5455.logDef_54 η) := by
    rintro (i | i)
    · exact hP i
    · exact of_nnreal_lem_258 θ hK i
  set W : σ → ℝ := fun i => aux_sym_2427.wt (nnrealDef_87 θ K i) η m 0 (AuxNs5455.logDef_54 η) with h_step_19561
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := aux_le_lem_6234 (P := nnrealDef_87 θ K i) (m := m) hη (hst.step.aux_sym_6187.trans (by norm_num))
      (of_nnreal_lem_258 θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨h_step_52207, h_step_42262, h_step_22412, h_step_46179, h_step_54379, h_step_55235, h_step_15685, h_step_2129, h_step_30138, h_step_36123, h_step_3838, h_step_37155, h_step_36438, h_step_39369, h_step_38931, h_step_21125, h_step_13882, h_step_44973,
    h_step_37912, h_step_20023, h_step_6549⟩ := hN (W := W) hx aux_sym_1581 hD0 h_step_22431 h_step_6475 h_step_52891 hε0 aux_sym_3785 h_step_24673 h_step_9269 hex hlo he hN1 hN2 hW
  obtain ⟨s, h_step_47447, h_step_47818, aux_sym_10764⟩ := AuxNs1851.zmod_log_le_of_nnreal_lem_2 aux_sym_4919 N
  have h_step_5602 : h_step_41925 ≤ Θ := hst.fld_583
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_46361 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this aux_sym_7560.le
  have h_step_11388 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have h_step_7959 : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [h_step_11388]; linarith
    · simp only [Sum.elim_inr]; rw [h_step_11388]
  have h_step_10870 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans hN1
  obtain ⟨aux_sym_8683, h_step_42453, h_step_37035⟩ := h_step_12434 N hx aux_sym_8766 hm h_step_44532 (fun α => (h_step_7959 α).trans (he.trans h_step_5602)) h_step_12408 h_step_11209 hD0
    h_step_22431 h_step_6475 h_step_52891 hε0 (by linarith) h_step_10870 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx aux_sym_8567 hm le_rfl
  have h_step_20624 : ∀ α, Nonempty (w.AuxNs3805 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((aux_sym_2849 α).aux_sym_3831 h η)) := by
    intro α
    refine (hsupp (aux_sym_2849 α) (h_step_44532 α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [h_step_11388]; exact hlo
      · simp only [Sum.elim_inr]; rw [h_step_11388]; linarith
    · linarith [h_step_7959 α]
  let J : ∀ α, w.AuxNs3805 sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (aux_sym_9581 h η aux_sym_2849 α) :=
    fun α => (h_step_20624 α).some
  have hcell : ∀ i : σ, ∃ ζ : ZmodDistLogStruct2 w sc (2 ^ (5 * sc.n)) ((nnrealDef_87 θ K i).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro i
    refine (hsupp _ (of_nnreal_lem_258 θ hK i)).2 _ ?_ ?_
    · rw [h_step_11388]; push_cast; exact le_rfl
    · rw [h_step_11388]; push_cast; exact h_step_42262
  set G := aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68 hh hη aux_sym_600 0 (AuxNs5455.logDef_54 η) with hG
  have hβ : G.β = h := by simp [hG, aux_sym_10207.aux_sym_5838.AuxNs5409.expDef_68]
  have h_step_8966 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη aux_sym_600 hx sM h_step_22412 he h_step_46179
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, h_step_46361⟩
    · exact ⟨hlo.trans h_step_46361, le_rfl⟩
  have h_step_32406 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, h_step_34781⟩ := hF (σ := σ ⊕ σ) (P := aux_sym_2849) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη aux_sym_600 hx sF hm h_step_44532 h_step_32406 hE h_step_54379 h_step_55235
  have h_step_49614 : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [h_step_49614] at h_step_34781
  obtain ⟨hB1, aux_sym_4104, aux_sym_8842⟩ := hB (w := w) (σ := σ ⊕ σ) (P := aux_sym_2849) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx aux_sym_1795 hm h_step_44532 he hE
  have hI : distDef_18 w.A := fun ℓ _ _ hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  have hsum : ∑ i : σ, aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η aux_sym_2849 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η aux_sym_2849 (Sum.inr i)) = h * W i := aux_eq_lem_3592 hh hη hm (of_nnreal_lem_258 θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [h_step_11388 e]
  obtain ⟨aux_sym_9563, _, y', -, -, h_step_32952, h_step_43319, h_step_2857, h_step_12687⟩ := hdr w hI sc G Θ (e * Real.log 2) h_step_8966 σ σ N
    (aux_sym_9581 h η aux_sym_2849) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω h_step_34781 J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact aux_sym_4104 (Sum.inl i)
        · exact aux_sym_4104 (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact aux_sym_8842 (Sum.inl i) Q h1 h2
        · exact aux_sym_8842 (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => h_step_15685) (fun _ => by rw [hβ]; exact h_step_2129)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.aux_sym_9005 X hX)
    (ZmodDistNs.zmodDef_175 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨aux_sym_8683 X hX, h_step_42453 J X hX⟩) h_step_30138 h_step_36123 (by positivity) (by rw [hβ]; exact h_step_3838)
    (by positivity) h_step_37155 (by positivity) h_step_36438 (h * sc.T ^ 2) sc.T sc.T⁻¹ h_step_4520 h_step_38931 (by rw [hβ]; exact h_step_39369)
    (by
      show N * D + h - N * ∑ i : σ, aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η aux_sym_2849 (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact h_step_21125)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine aux_lem_32701 h_step_32952 h_step_37912 ?_ h_step_6549
    show N * D + h - N * ∑ i : σ, aux_sym_10207.integralNnrealFinsetDef_5 sc.n (aux_sym_9581 h η aux_sym_2849 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact h_step_20023
  · have h1 := h_step_43319 _ _ _ (h_step_37035 _ _ _ h_step_47447) h_step_13882
    refine aux_lem_4921 h1 h_step_44973 ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ h_step_42729 h_step_20908
    have h1 := h_step_2857 _ _ (h_step_47818 Q hQ h_step_42729 h_step_20908)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := h_step_12687 _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (aux_sym_10764 ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (zmodDef_292 (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        auxDef_8762 (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [auxDef_8762, zmodDef_292]
    rw [hact]
    exact h1

end aux_sym_10207.AuxNs200.AuxNs1625
