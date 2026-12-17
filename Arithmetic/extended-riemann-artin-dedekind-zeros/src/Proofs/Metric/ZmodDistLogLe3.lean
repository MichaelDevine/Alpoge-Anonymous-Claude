module

public import Proofs.Finset.ExpLogNnrealDefs
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Finset.ExpLogNnrealLe11
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.ZMod.ZmodNnrealCard
public import Proofs.General.ExpLogSqrtLe21
public import Proofs.Metric.ZmodDistLogEq6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

theorem zmod_dist_le_lem_24 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → aux_sym_2427) (U : ℝ),
    AuxNs819.LogCardStruct2 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      aux_sym_7357.AuxNs6750 sc (fun α => (P α).aux_sym_3831 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : AuxStruct302 w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      AuxNs243 y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.AuxNs3805 sc (2 ^ e) ((P α).aux_sym_3831 h η)) (X : aux_sym_1797 → ∀ k : τ × Fin N, ZMod (2 ^ e)), AuxNs2909 X →
        dist (y.Y X) (w.zmodNnrealDef_11 N J fun k ω => X ω k) ≤
          (ε + aux_sym_7357.aux_decl_302 sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      aux_sym_7357.AuxNs6750 sc (fun k : τ × Fin N => (P k.1).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + aux_sym_7357.aux_decl_302 sc 6) := by
  obtain ⟨h_step_47002, H₁⟩ := ExpLogNs43.log_sqrt_le_lem_38 hH
  obtain ⟨h_step_53793, H₂⟩ := AuxNs819.log_le_lem_40 hH 0
  obtain ⟨h_step_40920, H₃⟩ := AuxNs819.log_le_lem_732 0
  refine ⟨max h_step_47002 (max h_step_53793 h_step_40920), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_step_30860⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_step_22190 h_step_12408 h_step_11209 h_step_6475 h_step_52891 hε0 aux_sym_3785 aux_sym_6035 hU s h_step_40959
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_8602 : 0 < h := lt_of_lt_of_le (pow_pos aux_sym_4786 _) hN.aux_sym_4392.fld_2143
  obtain ⟨aux_sym_4140, -⟩ := h_step_30860 c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U aux_sym_8602 hN.step.aux_sym_10092 (by linarith [hN.step.aux_sym_6187]) hN
  obtain ⟨-, -, -, h_step_34161, h_step_30660, h_step_1656, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', h_step_39807, h_step_26915⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 h_step_22190 h_step_12408
    h_step_11209 h_step_6475 h_step_52891 hε0 aux_sym_3785 aux_sym_6035 hU s h_step_40959
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AuxNs3805 sc Q ((P α).aux_sym_3831 h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (h_step_30660 α).1, (h_step_30660 α).2.2.2,
      h_step_34161 α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have h_step_1128 : 2 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg aux_sym_4786.le, ← Real.sqrt_eq_rpow, div_le_iff₀ aux_sym_4786]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
      have h_step_37202 : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.aux_sym_5686])
      have h_step_30092 : 0 < Real.sqrt sc.T := by linarith
      have h_step_53037 : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff h_step_30092.ne']
        exact hs.symm
      rw [h_step_53037]
      linarith
    linarith
  have h_step_31388 : o₁ sc ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold o₁ aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  refine ⟨ZmodNnrealNs5.zmodDef_175 N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := aux_lem_9576 (AuxNs207.aux_lem_18682 (ZmodNnrealNs5.zmodDef_237 N τ (2 ^ e))) s'.rat
    rw [h_step_39807] at this
    exact this
  · refine (ZmodDistNs8.dist_sqrt_le_of_zmod_lem_3 aux_sym_4140 N s hε0 (h_step_1656 (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := ZmodNnrealNs5.of_nnreal_lem_338 (p := fun α => (P α).aux_sym_3831 h η) h_step_26915
    rw [h_step_39807] at this
    exact of_nnreal_lem_6 le_rfl (by linarith) this

end aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851
