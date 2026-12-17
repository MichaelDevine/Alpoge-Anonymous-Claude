module
public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6768

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs829

open Classical

theorem aux_decl_754 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    aux_sym_7357.auxDef_12108 sc →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 (g a)).aux_sym_3831 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      3 * (100 / ((Real.toNNReal (2 / 5 * h)) : ℝ)) ≤ 2 / 5 * (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨max 1 (⌈A⌉₊ + 2), ?_⟩⟩⟩
  intro c hc Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ hE hS
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aux_sym_8036
  intros
  haveI := aux_sym_8036
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_28855 : 0 < Θ := by linarith
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_54585 : ⌈A⌉₊ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_986 : Θ ^ c ≤ sc.T := hS.pow_le
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) h_step_986
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have hh : Θ ^ c ≤ h := h_step_986.trans (h_step_13241.trans hE.fld_2143)
  have h_step_30459 : A + 2 ≤ (c : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast h_step_54585
    push_cast at h2
    linarith
  have aux_sym_5406 : Θ ^ (A + 2) ≤ h := by
    calc Θ ^ (A + 2) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_36657 h_step_30459
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ h := hh
  have ha0 : 0 < Θ ^ A := Real.rpow_pos_of_pos h_step_28855 A
  have h_step_8675 : (10000 : ℝ) ≤ Θ ^ 2 := by
    calc (10000 : ℝ) = 100 ^ 2 := by norm_num
      _ ≤ Θ ^ 2 := by gcongr
  have hh' : Θ ^ A * 10000 ≤ h := by
    rw [Real.rpow_add h_step_28855, Real.rpow_two] at aux_sym_5406
    exact (mul_le_mul_of_nonneg_left h_step_8675 ha0.le).trans aux_sym_5406
  have h_step_7459 : 0 < h := lt_of_lt_of_le (by positivity) hh'
  have hs : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Fintype.card_pos)
  rw [Real.coe_toNNReal _ (by linarith), Real.rpow_neg h_step_28855.le]
  have hinv : 10000 ≤ (Θ ^ A)⁻¹ * h := by
    rw [le_inv_mul_iff₀ ha0]
    exact hh'
  have h_step_32819 : 0 < (Θ ^ A)⁻¹ := inv_pos.2 ha0
  have key : 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := by
    rw [show 3 * (100 / (2 / 5 * h)) = 750 / h by field_simp; ring, div_le_iff₀ h_step_7459]
    calc (750 : ℝ) ≤ 2 / 5 * 10000 := by norm_num
      _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * h) := by gcongr
      _ = 2 / 5 * (Θ ^ A)⁻¹ * h := by ring
  calc 3 * (100 / (2 / 5 * h)) ≤ 2 / 5 * (Θ ^ A)⁻¹ := key
    _ = 2 / 5 * ((Θ ^ A)⁻¹ * 1) := by ring
    _ ≤ 2 / 5 * ((Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by gcongr

end aux_sym_10207.AuxNs259.AuxNs6768
