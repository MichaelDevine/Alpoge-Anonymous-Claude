import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville NumberField

variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem matrix_linear_le_lem_750 (hN : L.WittSubspaceNs36) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.combinatorics_graph_le_lem_2790.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold CoreArithmeticGeneratorsNs.κ₁
  exact ⟨add_nonneg L.S.prop_fld_2326 (by positivity), by linarith⟩

private theorem abelian_heights_le_lem_740 (hN : L.WittSubspaceNs36) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨core_arithmetic_exists_lem_758, schemes_curves_mem_lem_272⟩ := matrix_linear_le_lem_750 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.combinatorics_graph_le_lem_2790.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.combinatorics_graph_le_lem_2790.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have val_fld_4958 : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have h_lt_hyp_20 : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ val_fld_4958 (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have matrix_eq_zero_lem_168 : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ L.h := by
    unfold CoreArithmeticGeneratorsNs.h
    exact div_nonneg (mul_nonneg hl matrix_eq_zero_lem_168) (by positivity)
  refine ⟨infPlaceFinPlaceDiscrDef, ?_, ?_⟩
  · unfold CoreArithmeticGeneratorsNs.h
    rw [le_div_iff₀ h_lt_hyp_20]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have h_step_hyp_26740 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold CoreArithmeticGeneratorsNs.h
      exact div_le_self (by positivity) (one_le_pow₀ val_fld_4958)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl matrix_eq_zero_lem_168) (by linarith)
    unfold CoreArithmeticGeneratorsNs.top
    nlinarith

private theorem log_exp_le_lem_184 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ CoreArithmeticGeneratorsNs.sumDef_10 z ∧ Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) + 1 ∧ 0 ≤ Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ∧
      (CoreArithmeticGeneratorsNs.sumDef_10 z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ CoreArithmeticGeneratorsNs.sumDef_10 z := by exact_mod_cast hu
  have hle : (CoreArithmeticGeneratorsNs.sumDef_10 z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < CoreArithmeticGeneratorsNs.sumDef_10 z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * CoreArithmeticGeneratorsNs.sumDef_10 z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem core_arithmetic_eq_lem_14572 (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) := by
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem matrix_linear_prop_of_card_sum_lem_2 (hN : L.WittSubspaceNs36) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_eq_hyp_6070 : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.ConvexMeasureSitesNs2 z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.combinatorics_graph_le_lem_2790.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, h_eq_hyp_6070, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem matrix_linear_le_lem_1566 {j : Fin n} (q : Bool × Fin n) : wittSubspaceDef_758 j q ≤ 1 := by
  unfold wittSubspaceDef_758
  split_ifs <;> simp

private theorem sum_le_lem_1096 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (h_le_hyp_8252 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_le_hyp_8252 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have core_arithmetic_eq_lem_23628 : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul h_le_hyp_8252 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem matrix_linear_prop_lem_82 (h_step_hyp_52974 : CoreArithmeticNs3218) (h_step_hyp_6654 : CombinatoricsGraphNs786) (hN : L.WittSubspaceNs36) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (val_fld_6270 h_step_hyp_57978 : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim val_fld_6270 h_step_hyp_57978) (absDef_178 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift val_fld_6270 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift h_step_hyp_57978 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim val_fld_6270 h_step_hyp_57978) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (wittSubspaceDef_758 j)
      (D + D') (c + c' + 1) := by
  have hS := h_step_hyp_6654 L hN val_fld_6270 h_step_hyp_57978 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' h_step_hyp_7150 hX hY
  have h1 := (((h_step_hyp_52974 L hN).2 (Sum.elim val_fld_6270 h_step_hyp_57978) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [absDef_178, wittSubspaceDef_758, Pi.single_apply]

private theorem matrix_linear_prop_of_exp_lem (h_step_hyp_52974 : CoreArithmeticNs3218) (h_step_hyp_57234 : WittSubspaceNs608) (hN : L.WittSubspaceNs36)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (val_fld_6270 h_step_hyp_57978 : 𝒜 → ℝ) (w : 𝒜 → A.CoreArithmeticNs16) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim val_fld_6270 h_step_hyp_57978)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        wittSubspaceDef_758 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (val_fld_6270 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (h_step_hyp_57978 i₀))
    (h : L.Lift (Sum.elim val_fld_6270 h_step_hyp_57978)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.CoreArithmeticNs16) * w l)) (wittSubspaceDef_758 j) D c) :
    L.Lift (Sum.elim val_fld_6270 h_step_hyp_57978) (fun _ : Unit => Sum.elim w fun l => (u : A.CoreArithmeticNs16) * w l)
      (fun q => wittSubspaceDef_758 j (false, q.2)) D (c + 1) := by
  have h1 := (((h_step_hyp_52974 L hN).2 (Sum.elim val_fld_6270 h_step_hyp_57978) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.CoreArithmeticNs16) w) (Sum.elim w fun l => (u : A.CoreArithmeticNs16) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.CoreArithmeticNs16) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.CoreArithmeticNs16) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun β β' : Unit => sum_eq_lem_32 (fun _ : Unit => Sum.elim (0 : 𝒜 → A.CoreArithmeticNs16) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [sum_eq_lem_32, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine h_step_hyp_57234 L hN (Sum.elim val_fld_6270 h_step_hyp_57978) (fun _ : Unit => Sum.elim w fun l => (u : A.CoreArithmeticNs16) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      wittSubspaceDef_758 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c h_step_hyp_7150 ?_ ?_ (by rw [diff_det_eq_of_matrix_lem_6]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.combinatorics_graph_le_lem_2790.1
  · intro α β
    simp [sum_eq_lem_32, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [diff_det_eq_of_matrix_lem_6]
    simp only [logNorm, artinGaloisDef, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem matrix_linear_le_lem_130 : IsCoreArithmeticEqPred384 := by
  intro h_step_hyp_52974 h_step_hyp_6654 h_step_hyp_36746 h_step_hyp_57234 h_step_hyp_32094 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.combinatorics_graph_le_lem_2790.1) hN.size.2.2.2
  have h_step_hyp_21172 : 0 ≤ z := by linarith
  obtain ⟨hu1, h_step_hyp_32658, h_step_hyp_33496, h_le_hyp_4448, h_step_hyp_13926⟩ := log_exp_le_lem_184 h_step_hyp_21172
  generalize CoreArithmeticGeneratorsNs.sumDef_10 z = u at hY hu1 h_step_hyp_32658 h_step_hyp_33496 h_le_hyp_4448 h_step_hyp_13926
  obtain ⟨core_arithmetic_exists_lem_758, -⟩ := matrix_linear_le_lem_750 hN
  obtain ⟨infPlaceFinPlaceDiscrDef, h_step_hyp_26740, h_log_height_hyp⟩ := abelian_heights_le_lem_740 hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨h_eq_hyp_1326, htop⟩ := sum_le_lem_1096 core_arithmetic_exists_lem_758 hj0 hjn (by linarith) h_step_hyp_32658 h_step_hyp_33496 h_step_hyp_21172 hzJ h_step_hyp_26740 h_log_height_hyp
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have h_step_hyp_608 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 core_arithmetic_exists_lem_758) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_4448
  have h_le_hyp_1588 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((h_step_hyp_52974 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))).1 core_arithmetic_eq_lem_14572
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((h_step_hyp_52974 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have h_eq_hyp_6070 : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := matrix_linear_prop_lem_82 h_step_hyp_52974 h_step_hyp_6654 hN _ _ (fun _ : Unit => (1 : A.CoreArithmeticNs16)) j _ _ c c' hD0 h_step_hyp_608
    (matrix_linear_prop_of_card_sum_lem_2 hN _ _ _ _ hcard h_eq_hyp_6070 (by
      rintro ⟨(_ | _), k⟩ <;> simp only [absDef_178, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX h_le_hyp_1588
  have h_eq_hyp_9522 := h_step_hyp_36746 L hN _ _ (fun _ : Unit => (1 : A.CoreArithmeticNs16)) j u _ (c + c' + 1)
    (matrix_linear_prop_of_card_sum_lem_2 hN _ _ _ _ hcard h_eq_hyp_6070 matrix_linear_le_lem_1566 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have h_le_hyp_14146 := matrix_linear_prop_of_exp_lem h_step_hyp_52974 h_step_hyp_57234 hN _ _ (fun _ : Unit => (1 : A.CoreArithmeticNs16)) () rfl j u _
    (c + c' + 1 + 1) (matrix_linear_prop_of_card_sum_lem_2 hN _ _ _ _ hcard h_eq_hyp_6070 (fun q => matrix_linear_le_lem_1566 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) h_eq_hyp_9522
  have h_val_hyp_196 := h_step_hyp_32094 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.CoreArithmeticNs16)) _ u _
    (c + c' + 1 + 1 + 1)
    (matrix_linear_prop_of_card_sum_lem_2 hN _ _ _ _ hcard h_eq_hyp_6070 (fun q => matrix_linear_le_lem_1566 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) h_le_hyp_14146
  have hfin := (((h_step_hyp_52974 L hN).2 _ _).2 _ _ _ h_val_hyp_196).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [wittSubspaceDef_758, Pi.single_apply]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
