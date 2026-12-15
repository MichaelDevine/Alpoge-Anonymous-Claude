import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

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
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (h_step_hyp_24646 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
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

private theorem card_abs_le_lem_68 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_abs_le_lem_68 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_le_lem_376 (m r : ℕ) : Fintype.card (CardStruct74 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardStruct74 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_abs_le_lem_68 r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : MatrixDetStruct22 s m ℓ H T)

private theorem sum_le_lem_758 : ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, cardDef_76 Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, cardDef_76 Φ I ≤ ∑ _I : IsLogHeightDiscrFinrankExistsPred14 Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (IsLogHeightDiscrFinrankExistsPred14 Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (card_le_lem_376 m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem combinatorics_graph_le_lem_1528 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ sumDef_276 Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem combinatorics_graph_le_lem_1566 (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    sumDef_276 Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc sumDef_276 Φ z ≤ ∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, (cardDef_76 Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : IsLogHeightDiscrFinrankExistsPred14 Φ, cardDef_76 Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum_le_lem_758 Φ) hb

private theorem combinatorics_graph_eq_zero_lem_492 (I : IsLogHeightDiscrFinrankExistsPred14 Φ) : IsMatrixEqZeroPred2 Φ I ∅ = 0 := by
  unfold IsMatrixEqZeroPred2
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [absProdMatrixDef, h1]

private theorem sum_eq_lem_742 (I : IsLogHeightDiscrFinrankExistsPred14 Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, IsMatrixEqZeroPred2 Φ I J * (c J : 𝓞 F) = matrixDef_302 s Φ.g I.1 c := by
  unfold IsMatrixEqZeroPred2 matrixDef_302
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem combinatorics_graph_eq_lem_6398 (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ IsLogHeightDiscrFinrankExistsPred14 Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (cardDef_76 Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem combinatorics_graph_prop_of_card_lem_30 (h_step_hyp_14620 : WittSubspaceNs340) (h_step_hyp_23044 : IsExpCardAbsExistsPred) {A : ConvexMeasureReductionNs} {n : ℕ}
    (L : CoreArithmeticGeneratorsNs A n) (hU : L.WittSubspaceNs36) {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : MatrixDetStruct22 G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_eq_hyp_6070 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z l)
    (h_step_hyp_30152 : ∀ I, cardDef_76 Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, cardDef_76 Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (matrix_eq_zero_lem_168 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (h_le_hyp_4668 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_step_hyp_40914 : 4 * D ≤ L.U * L.J)
    (h0 : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z)
      (absDef_190 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (cardDef_76 Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z)
      (absDef_190 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_76 Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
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
    have h := h_step_hyp_23044 L hU hbase (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z)
      (absDef_190 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_76 Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_step_hyp_35856]; omega, h_eq_hyp_6070, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact h_step_hyp_30152 I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg h_le_hyp_11974]; linarith, by omega⟩
      (by rw [h_step_hyp_35856]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_step_hyp_32052 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_step_hyp_30758 (by omega))
    · have h_det_eq_hyp_6 : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_76 Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (cardDef_76 Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (cardDef_76 Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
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
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [sum_eq_lem_32, absDef_190, Pi.single_apply, absProdMatrixDef]
      · simp [sum_eq_lem_32, absDef_190, Pi.single_apply, combinatorics_graph_eq_zero_lem_492]
      · simp [sum_eq_lem_32, absDef_190, Pi.single_apply]

private theorem combinatorics_graph_prop_lem_484 (h_step_hyp_52974 : IsMatrixDetCardNeZeroPred) {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)
    (hU : L.WittSubspaceNs36) {H T : ℝ} (G : ExpAbsStruct6 A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : MatrixDetStruct22 G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.CoreArithmeticNs16) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z)
      (absDef_190 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (cardDef_76 Φ)) fun _ : Unit => j + 1) D c) :
    L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z) (absDef_190 (IsMatrixEqZeroPred2 Φ) fun _ : Unit => ω)
      (Sum.elim (cardDef_76 Φ) fun _ : Unit => j + 1) D c := by
  have h := ((h_step_hyp_52974 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := IsLogHeightDiscrFinrankExistsPred14 Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem combinatorics_graph_le_lem_1852 {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem abs_le_lem_1812 {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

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

set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_eq_lem_4724 : IsCoreArithmeticEqPred1952 := by
  intro h_step_hyp_21108 h_step_hyp_14620 h_eq_hyp_5746 h_step_hyp_46936 h_step_hyp_60552 h_step_hyp_23044 h_step_hyp_18612 h_step_hyp_51924 h_step_hyp_52974 A n L hU H T G c₀ h_step_hyp_14164 C _ _
    ω z z₀ matrix_linear_le_lem_796 hω hxz hcard hzJ
  obtain ⟨h_le_hyp_166, hn1, h_ne_zero_hyp_902, hUx, hJx, h_step_hyp_18952⟩ := combinatorics_graph_le_lem_1084 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have h_le_hyp_3050 : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have h_le_hyp_4668 : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have h_lt_hyp_1466 : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_eq_hyp_4918 : 4 * H ≤ L.J := h_step_hyp_14164.size.1
  have val_fld_2864 : 0 ≤ T := h_step_hyp_14164.size.2.1
  have h_eq_hyp_7790 : 8 * T ≤ L.J := h_step_hyp_14164.size.2.2
  have core_arithmetic_le_lem_1142 : 0 < n := hU.combinatorics_graph_le_lem_2790.2.1
  have h_le_hyp_10752 : ∀ b, 0 ≤ logHeightFinrankDef_2 (ω b) := fun b => (h_step_hyp_14620 (ω b) 1).1.trans (h_step_hyp_14620 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := matrix_linear_le_lem_796
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, h_le_hyp_10752 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have h_le_hyp_13088 : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_le_hyp_1068 : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have h_le_hyp_14298 : P ≤ n * P := Nat.le_mul_of_pos_left P core_arithmetic_le_lem_1142
  have h_le_hyp_10476 : M ≤ n * M := Nat.le_mul_of_pos_left M core_arithmetic_le_lem_1142
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := h_step_hyp_14164.count.2
  have h_poly_hyp_56 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have h_eq_hyp_7240 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have h_eq_hyp_8098 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have artin_galois_ne_zero_lem_828 : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have h_eq_hyp_9720 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have h_step_hyp_63184 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have h_le_hyp_10590 : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_1068
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have h_le_hyp_9630 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have h_step_hyp_17010 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have h_step_hyp_35856 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have h_step_hyp_22222 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_eq_hyp_6500 : ∀ I : Finset (Fin G.r), L.x ≤ IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_step_hyp_22222 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_step_hyp_22222 I) hx0
    unfold IsMatrixLinearIffPred80
    nlinarith
  have h_step_hyp_13974 : ∀ I : Finset (Fin G.r), IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold IsMatrixLinearIffPred80
    linarith
  have h_eq_hyp_6070 : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [h_eq_hyp_6500 I, (hxz b).1]
  have h_step_hyp_30768 : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + logHeightFinrankDef_2 (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have h_step_hyp_24646 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, h_le_hyp_10752 b]
  have h_le_hyp_1020 : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have h_le_hyp_998 : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [h_eq_hyp_7240]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_step_hyp_52974 L hU z (fun _ : Unit => ω) 0 0 0).1 (combinatorics_graph_eq_lem_542 ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have h_lt_hyp_1456 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := h_step_hyp_18612 L hU G c₀ h_step_hyp_14164 j hj'
    rw [h_eq_hyp_8098] at hX
    have h_step_hyp_53048 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have h_mem_hyp_2976 : ∑ I : IsLogHeightDiscrFinrankExistsPred14 (G.flag j hj'), cardDef_76 (G.flag j hj') I ≤ n * P := by
      refine (sum_le_lem_758 (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_step_hyp_31004 : ∀ I, cardDef_76 (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have h_le_hyp_1046 : 0 ≤ sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) := combinatorics_graph_le_lem_1528
        _ _ fun I => hx0.trans (h_eq_hyp_6500 I)
    have h_step_hyp_15094 : sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (combinatorics_graph_le_lem_1566 _ _ h_lt_hyp_1466 h_step_hyp_13974).trans (mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_le_hyp : 0 ≤ (((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) h_lt_hyp_1466) h_le_hyp_1046) (mul_nonneg hj0 (by linarith))
    have val_fld_5152 : (((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right h_lt_hyp_1456 h_lt_hyp_1466
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) h_lt_hyp_1466
        linarith
      have a3 := mul_le_mul_of_nonneg_right h_le_hyp_10590 h_lt_hyp_1466
      have polynomial_rings_le_lem_1128 := mul_le_mul_of_nonneg_right h_step_hyp_63184 h_lt_hyp_1466
      linarith
    have hsum : L.MatrixLinearNs1664 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z) (absDef_190 (Sum.elim (fun _ :
        Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((h_step_hyp_52974 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [h_step_hyp_35856]; omega, h_eq_hyp_6070, ?_, ?_, by omega⟩
      · refine ((h_eq_hyp_5746 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact h_step_hyp_31004 I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ h_lt_hyp_678.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ h_le_hyp
        have hk' := mul_le_mul_of_nonneg_left val_fld_5152 (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have val_fld_4958 := mul_le_mul_of_nonneg_right h_le_hyp_166 hΛ
        unfold CoreArithmeticGeneratorsNs.top
        linarith
    have h_le_hyp_810 : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul h_lt_hyp_1456 (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := h_step_hyp_17010
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 h_lt_hyp_1466
      linarith
    have h_step_hyp_21450 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have h_step_hyp_2112 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have h_le_hyp_3528 : (((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have h_step_hyp_4904 : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, cardDef_76 (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have det_eq_lem_132 : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have h_step_hyp_31484 : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have h_log_abs_le_hyp_18 : 0 ≤ (((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [h_le_hyp_3528]
      exact add_nonneg h_le_hyp_1046 h_step_hyp_4904
    have h_step_hyp_28520 : 4 * ((((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      combinatorics_graph_le_lem_1852 val_fld_5152 (h_le_hyp_3050.trans h_le_hyp_1020) (mul_nonneg (by positivity) h_lt_hyp_1466)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [h_step_hyp_35856]; omega
    have h_le_hyp_13582 : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have h_step_hyp_53540 : 4 * |(((j : ℝ) + 1) * L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      abs_le_lem_1812 h_le_hyp val_fld_5152 (mul_nonneg (by positivity) h_lt_hyp_1466)
    have h_step_hyp_51218 : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have h_step_hyp_62336 : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact h_step_hyp_31004 I
      · simp only [Sum.elim_inr]
        omega
    have h_card_hyp_14 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have h_step_hyp_61964 := h_step_hyp_46936 L hU (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => absProdMatrixDef G.s
        ∅) (IsMatrixEqZeroPred2 (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ IsLogHeightDiscrFinrankExistsPred14 (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) h_card_hyp_14 (by
        intro N hN b
        have hfl : SumStruct134 (j + 1) ((N : A.CoreArithmeticNs16) * ω b) :=
          (h_step_hyp_21108 A.CoreArithmeticNs16 n).2.2 (j + 1) _ hj ((h_step_hyp_21108 A.CoreArithmeticNs16 n).2.1 _ _ ((h_step_hyp_21108 A.CoreArithmeticNs16 n).1 N) (hω b)).2.2
        obtain ⟨c, zmodDef_48, mvpoly_poly_ideal_exists_lem_42, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : logHeightFinrankDef_2 ((N : A.CoreArithmeticNs16) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + logHeightFinrankDef_2 (ω b)
            := by
            have h1 := (h_step_hyp_14620 (N : A.CoreArithmeticNs16) (ω b)).2.2.1
            have h2 := (h_step_hyp_14620 (1 : A.CoreArithmeticNs16) 1).2.2.2.2.2.2.1 N _ (h_le_hyp_3050.trans h_le_hyp_1020) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact coeff_abs_le_of_finrank_lem (hwt I) ((finrank_exp_le_lem_14 _).trans (Real.exp_le_exp.mpr hlh)) (h_step_hyp_30768 b)
            (h_step_hyp_24646 b) hx1 (h_step_hyp_22222 I)
        · rcases α with ⟨⟩ | I
          · have h1 : sum_eq_lem_32 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj')))
              (.inl ()) c =
                (N : A.CoreArithmeticNs16) * ω b := by
              rw [← zmodDef_48]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : sum_eq_lem_32 (Sum.elim (fun _ : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← mvpoly_poly_ideal_exists_lem_42 I.1 I.2]
              exact sum_eq_lem_742 _ I c
            rw [h1]
            simp)
    have h_step_hyp_46588 : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have h_step_hyp_14550 : L.ConvexMeasureNs1152 (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z) (absDef_190 (Sum.elim (fun _ :
        Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ IsLogHeightDiscrFinrankExistsPred14 (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ IsLogHeightDiscrFinrankExistsPred14 (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := h_step_hyp_61964
    have h_eq_hyp_1620 := h_step_hyp_60552 L hU (Sum.elim (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) z) (absDef_190 (Sum.elim (fun _
        : Unit => absProdMatrixDef G.s ∅) (IsMatrixEqZeroPred2 (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (cardDef_76 (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, h_eq_hyp_6070, h_step_hyp_62336, h_le_hyp_13582, h_step_hyp_53540, h_step_hyp_51218⟩
      h_step_hyp_46588 h_step_hyp_14550 h_le_hyp_1020 h_le_hyp_998 hsum
    rw [combinatorics_graph_eq_lem_6398 (G.flag j hj') j] at h_eq_hyp_1620
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := combinatorics_graph_prop_of_card_lem_30 h_step_hyp_14620 h_step_hyp_23044 L hU G h_step_hyp_14164.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + sumDef_276 (G.flag j hj') (IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard h_eq_hyp_6070 h_step_hyp_31004 hj hs1 det_eq_lem_132 h_step_hyp_31484 hx0 h_le_hyp_4668 h_log_abs_le_hyp_18 h_step_hyp_28520 h_eq_hyp_1620 j le_rfl
    have h_step_hyp_35236 := combinatorics_graph_prop_lem_484 h_step_hyp_52974 L hU G (G.flag j hj') ω z _ _ j polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_eq_hyp_6850 := h_step_hyp_51924 L hU G c₀ h_step_hyp_14164 j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg h_step_hyp_4904]; exact h_le_hyp_810) (by rw [h_eq_hyp_9720]; exact h_step_hyp_21450) (by
        convert h_step_hyp_35236 using 2
        rw [h_le_hyp_3528]
        ring)
    clear h_step_hyp_35236 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_1620 hsum h_step_hyp_61964 h_step_hyp_14550 hX hY
    rw [artin_galois_ne_zero_lem_828] at h_eq_hyp_6850
    have h_le_hyp_10858 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((h_step_hyp_52974 L hU _ _ _ _ _).2 h_eq_hyp_6850).2.1
    refine ((h_step_hyp_52974 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact h_step_hyp_2112

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
