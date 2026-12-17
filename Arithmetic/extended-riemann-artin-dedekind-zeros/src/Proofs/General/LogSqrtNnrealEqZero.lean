module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Finset.LogSqrtNnrealEqZero
public import Proofs.General.ExpLogSqrt6
public import Proofs.Finset.ExpLogNnrealEq
public import Proofs.Metric.ZmodDistSqrtNonempty
public import Proofs.Finset.ExpLogNnreal11
public import Proofs.General.AuxLemmas1411

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1498

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_card_eq_zero_lem_3 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → 1 ≤ x → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → AuxNs6111 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    auxDef_14228 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (AuxStruct309 w sc h η ((AuxNs5398 m r Λ × Fin N₀) × Fin κ) (fun α => auxDef_4350 f α.1.1) (2 ^ side)
      (h * (∑ α : (AuxNs5398 m r Λ × Fin N₀) × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1.1)) η m 0 (logDef_54 η)) *
          (side * Real.log 2) +
        h * Fintype.card ((AuxNs5398 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (aux_sym_6372 N₀ κ sc.T o) (C * ε + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + aux_sym_7357.aux_decl_302 sc 9)) := by
  obtain ⟨h_step_15061, hK⟩ := aux_sym_10207.AuxNs259.log_sqrt_eq_zero_lem_2 hH
  refine ⟨h_step_15061, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, h_step_2971⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS h_step_754 h_step_40374 hrm hmn hW hf h_step_48188 h_step_38920
    he h_step_51133 hY hη hE h_step_31482 hρ hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 h_step_37007
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have h_step_43986 : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨h_step_49552, h_step_6216, -, -, -⟩ := log_le_lem_745 hs hS hcone
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans aux_sym_9572 h_step_6216
  have aux_sym_8602 : (0 : ℝ) ≤ h := le_trans zero_le_one h_step_23650
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_26010 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_step_36435
  have hs₁ := aux_sym_10207.AuxNs200.AuxStruct21.aux_lem_30996 hx hc1 hs
  have hS₁ := aux_lem_15758 hS hc1 le_rfl ((pow_le_pow_right₀ h_step_36657 hc1).trans hS.pow_le) hS.names
  have h_step_29979 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right h_step_43986 h_step_26010) h_step_754
  have h_step_1081 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_36435 hc1)
      (pow_nonneg (le_trans zero_le_one (aux_le_lem_8799 hs)) _)) hY
  have h_step_21328 : (((N₀ * κ : ℕ) : ℝ)) * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (aux_sym_10207.AuxNs259.ExpLogNs26.card_lem_20 f E aux_sym_8602 hS.aux_sym_10092 hS.aux_sym_6187 he)
      (Nat.cast_nonneg _)) h_step_31482
  obtain ⟨S⟩ := h_step_2971 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ h_step_29979 h_step_40374 hrm hmn hW hf
    h_step_48188 h_step_38920 he h_step_51133 h_step_1081 hη hE h_step_21328 hρ hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777 h_step_37007
  let e : (AuxNs5398 m r Λ × Fin N₀) × Fin κ ≃ AuxNs5398 m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := aux_nonempty_lem_82 e S
  have hsum : ∑ α : (AuxNs5398 m r Λ × Fin N₀) × Fin κ, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f α.1.1)) η m 0 (logDef_54 η) =
      ∑ β : AuxNs5398 m r Λ × Fin (N₀ * κ), aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f β.1)) η m 0 (logDef_54 η) :=
    Equiv.sum_comp e (fun β : AuxNs5398 m r Λ × Fin (N₀ * κ) => aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (auxDef_4350 f β.1)) η m 0 (logDef_54 η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((AuxNs5398 m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_eq_lem_42 m r Λ hrm]
    push_cast
    ring
  have h_step_34792 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((AuxNs5398 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((AuxNs5398 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, h_step_34792]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_step_36657 hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ aux_sym_6372 N₀ κ sc.T o := by
    unfold aux_sym_6372
    push_cast
    exact le_rfl
  have h_step_52735 : C₁ * ε + aux_sym_7357.aux_decl_302 sc 9 ≤ C * ε + aux_sym_7357.aux_decl_302 sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have h_step_48070 : C₁ * δ + aux_sym_7357.aux_decl_302 sc 9 ≤ C * δ + aux_sym_7357.aux_decl_302 sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h_step_43986 h_step_8625)
  exact aux_nonempty_lem_63 S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho h_step_52735 hU h_step_48070

end aux_sym_10207.AuxNs259.AuxNs1498
