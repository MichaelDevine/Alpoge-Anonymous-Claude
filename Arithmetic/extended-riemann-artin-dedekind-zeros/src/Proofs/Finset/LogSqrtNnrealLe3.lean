module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureIntegralExpLe3
public import Proofs.Finset.ExpLogNnreal7
public import Proofs.General.ExpLogNnreal6
public import Proofs.General.LogSqrtLe10
public import Proofs.General.LogLe62
public import Proofs.General.LogSqrtLe7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

theorem log_sqrt_le_lem_80 : ∀ c₀ : ℕ, ∃ h_step_15061 : ℕ, ∀ aux_sym_2312 : ℝ, 0 < aux_sym_2312 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → AuxNs6111 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ aux_sym_2312 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + aux_sym_7357.aux_decl_302 sc 5 ∧ 2 * ε + aux_sym_7357.aux_decl_302 sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + aux_sym_7357.aux_decl_302 sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) ∧ (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g (Sum.inr i))) η m 0 (logDef_54 η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + aux_sym_7357.aux_decl_302 sc 5 + aux_sym_7357.aux_decl_302 sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun aux_sym_2312 hKc => ⟨70 + 2 * Real.sqrt aux_sym_2312, by linarith [Real.sqrt_nonneg aux_sym_2312], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt aux_sym_2312⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn aux_sym_10652 aux_sym_10160 hmn h_step_3053 hgm h_step_17673 h_step_19485 h_step_38920 h_step_51072
    h_step_51285 h_step_41816 hD h_step_22190 hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118 aux_sym_3777
  subst hsn
  have h_step_33191 : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have h_step_55273 : 1000 * Real.sqrt aux_sym_2312 ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := aux_sym_10652.ge
  have aux_sym_7601 := aux_sym_10652.pow_le
  have h_step_25833 := aux_sym_10652.aux_sym_10092
  have h_step_49552 : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans aux_sym_7601
  have aux_sym_9572 : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans h_step_49552
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hh := hSE.fld_2143
  have h_step_23650 : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans hh
  have h_step_15253 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log aux_sym_4786 ?_) aux_sym_10652.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.aux_sym_9024
    have := aux_sym_10652.fld_2754
    omega
  have h_step_14262 : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.aux_sym_5686 (by positivity)
  have h_step_29166 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.aux_sym_9024
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have h_step_33047 : 1 ≤ side := by
    by_contra hs
    have h_step_18726 : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [h_step_18726, Real.zero_rpow (by norm_num)] at h_step_41816
    linarith
  have aux_sym_10234 : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast h_step_33047)
  have h_step_18726 : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans aux_sym_10234
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans h_step_19485
  set S : ℝ := ∑ i : σ₀, aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g (Sum.inr i))) η m 0 (logDef_54 η) with h_step_38171
  have hwt : ∀ i : σ₀, 0 ≤ aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g (Sum.inr i))) η m 0 (logDef_54 η) ∧
      aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (g (Sum.inr i))) η m 0 (logDef_54 η) ≤ m := fun i =>
    aux_sym_10207.AuxNs200.AuxNs1625.aux_le_lem_6234 h_step_25833 (aux_sym_10652.aux_sym_6187.trans (by norm_num)) fun j k => by
      simp only [aux_sym_2427.aux_decl_583]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have h_step_30031 : ∑ i : σ₀, integralNnrealFinsetDef_5 sc.n ((aux_sym_2427.aux_decl_583 (g (Sum.inr i))).aux_sym_3831 h η) = h * S := by
    rw [h_step_38171, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => aux_sym_10207.AuxNs200.AuxNs1625.aux_eq_lem_3592 (by linarith) h_step_25833 hmn
      (aux_lem_24601 h_step_25833 (hgm _) (h_step_3053 _))
  have aux_sym_2961 : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have aux_sym_7560 : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_step_27671 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_step_20482 : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have h_step_14557 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_step_13916 : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [aux_sym_2961, aux_sym_7560, h_step_27671, ← Finset.sum_mul, h_step_30031, h_step_20482, h_step_14557, h_step_13916]
  simp only [aux_sym_7357.aux_decl_302]
  have aux_sym_3450 := AuxNs5652.sqrt_le_lem_35 (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) h_step_33191 h_step_49552 hΘ aux_sym_7601 hh hN1 h_step_38920
    aux_sym_10652.names h_step_15253 h_step_51072 h_step_29166 hD h_step_22190 hε0 aux_sym_3785 h_step_6475 h_step_6791 hδ aux_sym_8118
  have PB := AuxNs5652.log_le_lem_489 (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt aux_sym_2312)
    h_step_33191 hc₀ h_step_49552 hΘ aux_sym_7601 hh hN1 h_step_38920 hM1 aux_sym_10652.names aux_sym_10234 h_step_51072 h_step_29166 aux_sym_10160 hD h_step_22190 hε0 aux_sym_3785 hS0 hSM
    (by linarith [Real.sqrt_nonneg aux_sym_2312])
  have aux_sym_5976 := AuxNs5652.log_sqrt_le_lem_26 (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt aux_sym_2312) h_step_33191 h_step_49552 hΘ aux_sym_7601 hN1 aux_sym_10652.names hM₁ hKc h_step_17673 h_step_15253 hε0 hδ
    (by linarith [Real.sqrt_nonneg aux_sym_2312]) (by linarith [Real.sqrt_nonneg aux_sym_2312]) h_step_55273
  exact ⟨aux_sym_3450.1, aux_sym_3450.2.1, aux_sym_3450.2.2.1, aux_sym_3450.2.2.2.1, PB.1, PB.2, aux_sym_5976.1, aux_sym_3450.2.2.2.2.1, aux_sym_5976.2.1, aux_sym_5976.2.2,
    aux_sym_3450.2.2.2.2.2.1, h_step_18726, aux_sym_3450.2.2.2.2.2.2⟩

end aux_sym_10207.AuxNs259.AuxNs1388.AuxNs1851
