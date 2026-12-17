module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Metric.DistLogSqrtLe
public import Proofs.Finset.ExpLogNnreal6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6577

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem aux_le_lem_3602 {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (aux_sym_5406 : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) aux_sym_5406 (by norm_num)

theorem aux_le_lem_3850 {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (aux_sym_5406 : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) aux_sym_5406 (by norm_num)
  have aux_sym_4786 : 0 ≤ T := le_trans (pow_nonneg h0 c) aux_sym_5406
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg aux_sym_4786 _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem log_sqrt_le_lem_31 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (aux_sym_491 : ℕ) (D R o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ aux_sym_491 →
    (aux_sym_491 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : AuxStruct309 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      aux_sym_7357.AuxNs6750 sc (fun α : σ₀ × Fin (r + 1) => (nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η)
        (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_step_42208, hU⟩ := AuxNs3392.log_sqrt_le_lem_67 hH hT
  refine ⟨max h_step_42208 20, fun ce hce => ?_⟩
  obtain ⟨h_step_23669, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨aux_sym_9789, hE⟩ := AuxNs3392.log_card_le_lem_54 hH ce
  refine ⟨max h_step_23669 0, fun C hC A => ?_⟩
  obtain ⟨h_step_24890, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max h_step_24890 aux_sym_9789) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_55426 hlq hq' h_step_32113 h_step_23884
    hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 S
  have aux_sym_9176 : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : h_step_24890 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_step_34580 : aux_sym_9789 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_step_7475 : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have h_step_36700 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) h_step_7475
  have h_step_54585 : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast h_step_7475
    push_cast at h2
    linarith
  have h_step_12304 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_step_16016 : 100 ≤ Θ := h_step_49494.ge
  have h_step_36657 : 1 ≤ Θ := by linarith
  have aux_sym_5406 : Θ ^ c ≤ sc.T := h_step_49494.pow_le
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) aux_sym_5406
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_25450 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := aux_le_lem_3602 h_step_36657 (by omega) aux_sym_5406
  have hTi : aux_sym_7357.auxDef_12108 sc := by
    refine ⟨?_, le_trans h_step_49494.aux_sym_4386 h_step_25450, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h_step_16016 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 h_step_36700
        _ ≤ sc.T := aux_sym_5406
    · rw [h_step_55044.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg aux_sym_4786.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_12304)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_step_49494.names h_step_25450
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_11388 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq h_step_37700 J
  have h_step_39112 : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := aux_sym_8036
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have aux_sym_2708 : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg aux_sym_4786.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ aux_sym_9572) aux_sym_2708
  set Q₀ : ℕ := Finset.univ.sup Q * K with h_step_38679
  have h_step_17486 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have h_step_42845 : (Q₀ : ℝ) = Q α₀ * K := by rw [h_step_38679, hα₀]; push_cast; ring
  have h_step_25819 : (Q α₀ : ℝ) ≤ Q₀ := by rw [h_step_42845]; nlinarith
  have h_step_20239 : (0 : ℝ) < Q₀ := lt_of_lt_of_le h_step_17486 h_step_25819
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at h_step_20239
    simp at h_step_20239⟩
  have h_step_12739 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [h_step_42845]
    exact mul_le_mul h2 aux_sym_2708 (pow_nonneg aux_sym_4786.le 4) h_step_17486.le
  have h_step_52877 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [h_step_42845, Real.log_mul h_step_17486.ne' (by linarith)]
    have h1 := (h_step_37700 α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have h_step_45677 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg aux_sym_9176 (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast h_step_36700
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 h_step_8625
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    linarith
  have h_step_4181 : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (h_step_39112 α₀) h_step_25819
  have h_step_44408 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (h_step_37700 α₀).1 (Real.log_le_log h_step_17486 h_step_25819)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have h_step_53183 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h_step_52894 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right h_step_53183 h_step_53901) h_step_4181)
  obtain ⟨J₀⟩ := hE c h_step_34580 Θ B x w sc h η m r σ₀ g h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 hTi Q₀ h_step_52894 h_step_45677
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' aux_sym_491 D R o ε U δ h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 h_step_55426 hlq hq'
    h_step_32113 h_step_23884 hε0 aux_sym_3785 hD0 hD1 hR1 aux_sym_8036 h_step_6475 h_step_6791 aux_sym_6035 aux_sym_8118 aux_sym_3777 hTi S Q₀ h_step_4181 h_step_44408 h_step_52877 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 h_step_53183) (h_step_39112 α)
  have hd := aux_sym_7357.aux_lem_32676 (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (nnrealDef_174 r S.st.y q' (Real.toNNReal (2 / 5 * h)) aux_sym_491) (fun _ => h_step_45677) J₀ h₀ hq4 (fun α => h_step_12739 α) J
  refine AuxNs207.aux_lem_29511 hd ?_
  have he : aux_sym_7357.aux_decl_302 sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [aux_sym_7357.aux_decl_302]
    rw [this]
    exact aux_le_lem_3850 h_step_36657 aux_sym_5406 (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_step_16016) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end aux_sym_10207.AuxNs259.AuxNs6577
