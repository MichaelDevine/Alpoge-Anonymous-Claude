import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem finrank_exp_le_lem_14 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  unfold logHeightFinrankDef_2
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem combinatorics_graph_eq_lem_542 {A : ConvexMeasureReductionNs} {C : Type} (ω : C → A.CoreArithmeticNs16) (h : ∃ b, ω b = 1)
    (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem coeff_abs_le_of_finrank_lem {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (h_step_hyp_24646 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have matrix_linear_eq_lem_9940 : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have matrix_linear_eq_lem_662 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have matrix_linear_eq_lem_8308 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem combinatorics_graph_prop_of_card_lem_30 (h_step_hyp_14620 : WittSubspaceNs340) (h_step_hyp_23044 : IsExpCardAbsExistsPred) {A : ConvexMeasureReductionNs} {n : ℕ}
    (L : CoreArithmeticGeneratorsNs A n) (hU : L.WittSubspaceNs36) {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_eq_hyp_6070 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (matrix_eq_zero_lem_168 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_le_hyp_4668 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_step_hyp_40914 : 4 * D ≤ L.U * L.J)
    (h0 : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have h_step_hyp_32052 : logHeightFinrankDef_2 (1 : A.CoreArithmeticNs16) ≤ L.J := by
    have h1 := (h_step_hyp_14620 (1 : A.CoreArithmeticNs16) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have h_step_hyp_35856 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_step_hyp_44514 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k h_step_hyp_30758 =>
    intro hk
    have h_le_hyp_14672 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have h_le_hyp_11974 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) h_step_hyp_44514
      linarith
    have h_eq_hyp_7178 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) h_step_hyp_44514
      linarith
    have h := h_step_hyp_23044 L hU hbase (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_step_hyp_35856]; omega, h_eq_hyp_6070, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_le_hyp_11974]; linarith, by omega⟩
      (by rw [h_step_hyp_35856]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_step_hyp_32052 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_step_hyp_30758 (by omega))
    · have h_det_eq_hyp_6 : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [h_det_eq_hyp_6] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [IsMatrixLinearIffPred80] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [sum_eq_lem_32, absDef_190, Pi.single_apply, absProdMatrixDef]

private theorem combinatorics_graph_prop_of_card_lem_32 (h_step_hyp_52974 : IsMatrixDetCardNeZeroPred) {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)
    (hU : L.WittSubspaceNs36) {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (h_eq_hyp_6070 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.MatrixLinearNs1664 (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have h_step_hyp_35856 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have artin_galois_le_lem_3434 := ((h_step_hyp_52974 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((h_step_hyp_52974 L hU _ _ _ _ _).2 artin_galois_le_lem_3434).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190])
    h_eq_hyp_6070 (by rw [h_step_hyp_35856]; omega) (by intro; simp; omega) (by simp; omega)

private theorem combinatorics_graph_le_lem_1084 {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n) (hU : L.WittSubspaceNs36) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have h_le_hyp_166 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨h_le_hyp_166, by exact_mod_cast hU.combinatorics_graph_le_lem_2790.2.1, by exact_mod_cast hU.combinatorics_graph_le_lem_2790.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

theorem combinatorics_graph_eq_lem_4724 : IsCoreArithmeticEqPred1952 := by
  intro h_step_hyp_14620 h_eq_hyp_5746 h_step_hyp_46936 h_step_hyp_60552 h_step_hyp_23044 h_step_hyp_18612 h_step_hyp_52974 A n L hU H T G c₀ h_step_hyp_14164 C _ _ ω z matrix_linear_le_lem_796
    hω hcard hxz hzJ
  obtain ⟨h_le_hyp_166, hn1, h_ne_zero_hyp_902, hUx, hJx, h_step_hyp_18952⟩ := combinatorics_graph_le_lem_1084 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have h_lt_hyp_1466 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_le_hyp_8228 : 0 ≤ finrankLogDef_16 A.F := (h_step_hyp_14620 (1 : A.CoreArithmeticNs16) 1).2.2.2.2.2.2.2.1
  have h_eq_hyp_4918 : 4 * H ≤ L.J := h_step_hyp_14164.size.1
  have val_fld_2864 : 0 ≤ T := h_step_hyp_14164.size.2.1
  have val_fld_2596 : 4 * ((n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * T) ≤ L.J :=
    h_step_hyp_14164.size.2.2.1
  have h_step_hyp_20084 : 0 ≤ (n : ℝ) ^ 5 * logDef_62 A.F := mul_nonneg (by positivity) h_step_hyp_14164.size.2.2.2
  have core_arithmetic_le_lem_1142 : 0 < n := hU.combinatorics_graph_le_lem_2790.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := h_step_hyp_14164.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have h_le_hyp_8008 : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [h_step_hyp_14164.count.2]
  have h_step_hyp_15774 : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have h_eq_hyp_8098 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have h_step_hyp_35856 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_step_hyp_22222 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_eq_hyp_6500 : ∀ I : Finset (Fin G.r), L.x ≤ IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_step_hyp_22222 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_step_hyp_22222 I) hx0
    unfold IsMatrixLinearIffPred80
    nlinarith
  have h_eq_hyp_6070 : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [h_eq_hyp_6500 I, hxz]
  have h_step_hyp_32052 : logHeightFinrankDef_2 (1 : A.CoreArithmeticNs16) ≤ L.J := by
    have h1 := (h_step_hyp_14620 (1 : A.CoreArithmeticNs16) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [h_step_hyp_15774]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_step_hyp_52974 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (combinatorics_graph_eq_lem_542 ω matrix_linear_le_lem_796)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have h_lt_hyp_1456 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := h_step_hyp_18612 L hU G c₀ h_step_hyp_14164 (j + 1) hj
    rw [h_eq_hyp_8098] at hX
    have h_step_hyp_31540 : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logDef_62 A.F + finrankLogDef_16 A.F + 2 * T with hE
    set h_eq_hyp_5546 := L.J - z - finrankLogDef_16 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with h_le_hyp_4462
    have h_le_hyp_9630 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have h_le_hyp_1020 : L.U ^ 15 * L.x ≤ h_eq_hyp_5546 := by linarith
    have h_le_hyp_998 : h_eq_hyp_5546 ≤ 2 * L.J := by linarith
    have h_step_hyp_24646 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have h_step_hyp_61964 := h_step_hyp_46936 L hU (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => absProdMatrixDef G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      h_eq_hyp_5546 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.CoreArithmeticNs16) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : logHeightFinrankDef_2 ((N : A.CoreArithmeticNs16) * ω b) ≤ h_eq_hyp_5546 + finrankLogDef_16 A.F := by
            have h1 := (h_step_hyp_14620 (N : A.CoreArithmeticNs16) (ω b)).2.2.1
            have h2 := (h_step_hyp_14620 (1 : A.CoreArithmeticNs16) 1).2.2.2.2.2.2.1 N h_eq_hyp_5546 (by linarith [h_le_hyp_1020]) hN
            linarith [hω b]
          exact coeff_abs_le_of_finrank_lem (hwt I) ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.mpr hlh)) h_le_hyp_4462 h_step_hyp_24646
            (by linarith) (h_step_hyp_22222 I)
        · have h1 : sum_eq_lem_32 (fun _ : Unit => absProdMatrixDef G.s ∅) α c = (N : A.CoreArithmeticNs16) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have h_mem_hyp_1250 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_902 h_lt_hyp_1466
    have h_eq_hyp_5554 := mul_le_mul_of_nonneg_right hn1 h_lt_hyp_1466
    have h_le_hyp_10334 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right h_lt_hyp_1456 h_lt_hyp_1466]
    have h_abs_hyp_52 : z + E ≤ L.J / 2 := by linarith
    have h_le_hyp_3268 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have h_step_hyp_3816 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) h_abs_hyp_52 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((h_step_hyp_52974 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, h_eq_hyp_6070, ?_, ?_, ?_⟩
      · rw [h_step_hyp_35856]
        omega
      · refine ((h_eq_hyp_5746 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg h_le_hyp_10334 h_le_hyp_3268)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have val_fld_4958 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold CoreArithmeticGeneratorsNs.top
        linarith
      · omega
    have h_le_hyp_2476 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg h_le_hyp_10334 h_le_hyp_3268
    have h_eq_hyp_1620 := h_step_hyp_60552 L hU (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (absDef_190 (fun _ : Unit => absProdMatrixDef G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) h_eq_hyp_5546
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [h_step_hyp_35856]; omega, h_eq_hyp_6070,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg h_le_hyp_2476]; exact hDs, by omega⟩ rfl h_step_hyp_61964 h_le_hyp_1020 h_le_hyp_998 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at h_eq_hyp_1620
    have h_norm_hyp_46 : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logDef_62 A.F + T) +
        (j : ℝ) * (z + E) - h_eq_hyp_5546 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [h_le_hyp_4462, hE]
      push_cast
      ring
    have h_le_hyp_7204 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := combinatorics_graph_prop_of_card_lem_30 h_step_hyp_14620 h_step_hyp_23044 L hU G h_step_hyp_14164.base.1 ω z _ _ j (by omega) h_eq_hyp_6070 hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [h_norm_hyp_46]; exact h_le_hyp_7204)
      (by linarith) h_eq_hyp_1620 j le_rfl
    have h_step_hyp_20834 := combinatorics_graph_prop_of_card_lem_32 h_step_hyp_52974 L hU G ω z _ _ j (by omega) h_eq_hyp_6070 hj (by omega) polynomial_rings_le_of_mvpoly_poly_lem_152
    have hsub := ((h_step_hyp_52974 L hU _ _ _ _ _).2 h_step_hyp_20834).2.1
    refine ((h_step_hyp_52974 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have h_le_hyp_10858 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at h_norm_hyp_46 ⊢
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
