module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Topology.FilterLogSqrtLe11
public import Proofs.Finset.LogSqrtNnrealLe4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_sqrt_le_lem_17 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodDistLogStruct2 w sc q' ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      aux_sym_7357.AuxNs6750 sc (fun α : σ₀ × Fin (r + 1) => (nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η)
        (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_step_23946, hN⟩ := AuxNs6577.log_sqrt_le_lem_84 hH hT
  obtain ⟨h_step_6882, hA⟩ := AuxNs6577.log_sqrt_le_lem_31 hH hT
  refine ⟨max h_step_23946 h_step_6882, fun ce hce => ?_⟩
  obtain ⟨aux_sym_2962, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max aux_sym_2962 CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max aux_sym_2962 CA) 1) ((le_max_left aux_sym_2962 CA).trans (le_max_left _ _)) A
  obtain ⟨aux_sym_10311, hA⟩ := hA (max (max aux_sym_2962 CA) 1) ((le_max_right aux_sym_2962 CA).trans (le_max_left _ _)) A
  refine ⟨max cN aux_sym_10311, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170 h_step_41701 h21 h_step_11716 h23 h_step_43846 S
  exact ⟨hN (max cN aux_sym_10311) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170 h_step_41701 h21 h_step_11716 h23 h_step_43846 S,
    hA (max cN aux_sym_10311) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170 h_step_41701 h21 h_step_11716 h23 h_step_43846 S⟩

end aux_sym_10207.AuxNs259
