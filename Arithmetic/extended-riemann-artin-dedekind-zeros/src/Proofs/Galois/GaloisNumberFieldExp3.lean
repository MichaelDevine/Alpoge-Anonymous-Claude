module
public import Proofs.Measure.MeasureGaloisNumberField27
public import Proofs.Measure.MeasurableExpNnrealLe

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_23834 {c : ℕ} {w : AuxNs1686 L} {cp : FinsetStruct w.toExt} {p : aux_sym_360 L} (S : AuxNs2966 w.toAuxStruct6 cp p)
    (hS : numberFieldDistLogDef c w S) : numberFieldAlgHomZmodDef c w S := by
  intro sc g hR hp σ₀ σ₁ _ _ _ _ j hcard τ AuxStruct242 hφ hf l Lw aux_sym_7472 hout hL h_step_12431 N _ h_step_41925 h_step_39495 _ _ _ _ X T₀ T₁ h_step_44881 h_step_49748
    h_step_832 aux_sym_4014 _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' h_step_21538 h_step_17890 V₀ V₀' h_step_47763 h_step_15491 hq hq' x x' hx hx'
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have h_step_32633 : ∀ i, (AuxStruct242 (some (.inr j), τ)).f i ≤ (AuxStruct242 (none, τ)).f i ∧
      (AuxStruct242 (none, τ)).f i ≤ (AuxStruct242 (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [aux_sym_7472 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_step_26770 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    aux_sym_9833.exp_le_lem_37 g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := aux_sym_9833.exp_le_lem_37 g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have aux_sym_7858 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_step_28292 : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have h_step_7444 : ∀ m μ, (AuxStruct242 (some (.inr j), τ)).aux_sym_3831 m μ ≤ (AuxStruct242 (none, τ)).aux_sym_3831 m μ ∧
      (AuxStruct242 (none, τ)).aux_sym_3831 (m + 1) μ ≤ (AuxStruct242 (some (.inr j), τ)).aux_sym_3831 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      have key : ∀ (s : AuxNs38 g) (m : ℕ), s.aux_sym_3831 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => aux_sym_9833.aux_lt_lem_876 s hi h_step_27829 m
      simp only [key, hφ]
      exact ⟨aux_sym_9833.nnreal_le_lem_49 (h_step_32633 i).1, aux_sym_9833.nnreal_le_lem_25 (h_step_32633 i).2⟩
    · push_neg at hμ
      simp only [aux_sym_9833.aux_eq_zero_lem_373 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((AuxStruct242 (none, τ)).aux_sym_3831 m μ : ℝ) - (AuxStruct242 (some (.inr j), τ)).aux_sym_3831 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((AuxStruct242 (none, τ)).aux_sym_3831 m μ : ℝ) - (AuxStruct242 (some (.inr j), τ)).aux_sym_3831 m μ) ∧
        g.β * (((AuxStruct242 (none, τ)).aux_sym_3831 m μ : ℝ) - (AuxStruct242 (some (.inr j), τ)).aux_sym_3831 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      have key : ∀ (s : AuxNs38 g) (m : ℕ), s.aux_sym_3831 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => aux_sym_9833.aux_lt_lem_876 s hi h_step_27829 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := aux_sym_7472 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (AuxStruct242 (some (.inr j), τ)).f i := by
          by_contra aux_sym_8036
          rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h1 | h1
          · simp [h1, show m < (AuxStruct242 (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (AuxStruct242 (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (AuxStruct242 (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((AuxStruct242 (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((AuxStruct242 (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_27829.1
        have h_step_55639 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_27829.2
        have e1 := aux_sym_9833.exp_le_lem_37 g (show min l g.K ≤ i by omega)
        have e2 := aux_sym_9833.exp_le_lem_37 g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have aux_sym_7858 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le aux_sym_10464, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [aux_sym_9833.aux_eq_zero_lem_373 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (AuxStruct242 (none, τ')).aux_sym_3831 = (AuxStruct242 (some (.inr j), τ')).aux_sym_3831 := by
    intro τ' hτ'
    funext m μ
    unfold AuxNs38.aux_sym_3831
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, h_step_12431 τ' hτ' i]
  let aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 :=
    { j := j, τ := τ, card := hcard, a := fun α => (AuxStruct242 α).aux_sym_3831,
      aux_sym_3831 := fun α => aux_sym_9833.aux_lem_22061 (AuxStruct242 α) (hf α), fld_2634 := fun α => aux_sym_9833.aux_lem_17854 (AuxStruct242 α),
      le_one := fun α => aux_sym_9833.aux_le_lem_5108 (AuxStruct242 α), aux_sym_998 := g.β, fld_529 := le_rfl,
      fld_901 := le_mul_of_one_le_right hβ.le aux_sym_10464, int := h_step_7444, aux_sym_10411 := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, exp_card_fld := h_step_44881, aux_sym_6761 := h_step_49748, aux_sym_4795 := h_step_832, U := U, fld_499 := hU,
      fld_1426 := hU₀, fld_1194 := hU₁, log_card_fld_3 := hQb, aux_sym_3530 := hE, log_card_fld_4 := ⟨hN, hN'⟩ }
  exact hS sc g hR hp σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 aux_sym_7877 _ _ hlo h_step_26770 hhi h_step_28292 (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' h_step_21538 h_step_17890 V₀ V₀' h_step_47763 h_step_15491 hq hq' x x' hx hx'

theorem aux_exists_lem_504 (hH : expNnrealDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (cp : FinsetStruct w.toExt) (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p), numberFieldAlgHomZmodDef c w S := by
  obtain ⟨c, hc⟩ := aux_exists_lem_523 hH
  exact ⟨c, fun w cp p S => aux_lem_23834 S (hc w cp p S)⟩

end aux_sym_10207.AuxNs316
