import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4

section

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

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CombinatoricsGraphNs776
variable {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n)

theorem combinatorics_graph_lt_lem_620 (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [CoreArithmeticNs104.row, K.prop_fld_1396]

theorem combinatorics_graph_eq_lem_2924 {σ : Type} [DecidableEq σ] [WittSubspaceNs18 σ] (α γ : σ) :
    K.polynomial_rings_eq_lem_4394 σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [CoreArithmeticNs104.polynomial_rings_eq_lem_4394]
  split_ifs <;> simp [combinatorics_graph_lt_lem_620]

theorem sum_eq_lem_1720 {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] (α : σ) (v : σ × K.C → ℤ) :
    sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v = ∑ I, K.row (WittSubspaceNs18.int α) I * (v (α, I) : A.CoreArithmeticNs16) := by
  simp only [sum_eq_lem_32, CoreArithmeticNs104.polynomial_rings_eq_lem_4394, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem combinatorics_graph_eq_lem_212 {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] {α : σ}
    (h : WittSubspaceNs18.int α = true) (v : σ × K.C → ℤ) : sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v = v (α, ∅) := by
  simp [sum_eq_lem_1720, CoreArithmeticNs104.row, h]

theorem sum_eq_lem_2594 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    sum_eq_lem_32 (coreArithmeticDef_198 top bot e w) α v = sum_eq_lem_32 w α v + ∑ β with top β = α, e β * sum_eq_lem_32 w (bot β) v := by
  simp only [sum_eq_lem_32, coreArithmeticDef_198, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem combinatorics_graph_eq_lem_2522 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : coreArithmeticDef_2272 top bot c v l = v l := by
  simp [coreArithmeticDef_2272, h]

theorem combinatorics_graph_eq_lem_2472 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    coreArithmeticDef_2272 top bot c' (coreArithmeticDef_2272 top bot c v) = coreArithmeticDef_2272 top bot (c + c') v := by
  funext l
  simp only [coreArithmeticDef_2272, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem combinatorics_graph_eq_lem_334 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : coreArithmeticDef_2272 top bot 0 v = v := by
  funext l
  simp [coreArithmeticDef_2272]

theorem combinatorics_graph_prop_lem_1628 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : CoreArithmeticEvalNs (coreArithmeticDef_2272 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨coreArithmeticDef_2272 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [coreArithmeticDef_2272, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [combinatorics_graph_eq_lem_2472 h, neg_add_cancel, combinatorics_graph_eq_lem_334]

theorem combinatorics_graph_ne_lem {σ B : Type} [WittSubspaceNs18 σ] {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] {B : Type} [Fintype B]

theorem sum_eq_lem_1072 {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α (coreArithmeticDef_2272 top bot c v) =
      sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.CoreArithmeticNs16) := by
  rw [sum_eq_lem_1720, sum_eq_lem_1720]
  simp only [coreArithmeticDef_2272, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [CoreArithmeticNs104.val, Finset.sum_mul, CoreArithmeticNs104.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem combinatorics_graph_eq_lem_3298 {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.CoreArithmeticNs16) : IsCoreArithmeticPropPred62 (coreArithmeticDef_2272 top bot c) (coreArithmeticDef_198 top bot e (K.polynomial_rings_eq_lem_4394 σ))
      (coreArithmeticDef_198 top bot (fun β => e β + K.val (c β)) (K.polynomial_rings_eq_lem_4394 σ)) := by
  refine ⟨combinatorics_graph_prop_lem_1628 (combinatorics_graph_ne_lem hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) (bot β) u = u (bot β, ∅) :=
    fun β u => combinatorics_graph_eq_lem_212 K (hk β).2 u
  have hs : ∀ β, coreArithmeticDef_2272 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    combinatorics_graph_eq_lem_2522 top bot c v fun β' => combinatorics_graph_ne_lem hk β' β
  rw [sum_eq_lem_2594, sum_eq_lem_2594, sum_eq_lem_1072 K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [WittSubspaceNs18 σ] in
theorem combinatorics_graph_prop_of_coeff_sum_lem {𝒜 : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16)
    (h : ∀ g : σ → PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    ConvexMeasureNs2250 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem witt_subspace_prop_lem_896 {σ : Type} [Finite σ] [DecidableEq σ] [WittSubspaceNs18 σ] {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (e : B → A.CoreArithmeticNs16) (P : A.CoreArithmeticInjNs2) :
    ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot e (K.polynomial_rings_eq_lem_4394 σ)) := by
  have hbot : ∀ (β : B) (γ : σ), WittSubspaceNs18.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), WittSubspaceNs18.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine combinatorics_graph_prop_of_coeff_sum_lem P _ fun g hg => ?_
  have h1 : ∀ γ, WittSubspaceNs18.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : WittSubspaceNs18.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : WittSubspaceNs18.int α
    · simp [h1 α hα']
    · simp [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, Ne.symm hα, htop _ α hα']
  · simp

theorem combinatorics_graph_prop_lem_22 : InjStruct58 K σ where
  frame P := by
    refine combinatorics_graph_prop_of_coeff_sum_lem P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [combinatorics_graph_eq_lem_2924, Ne.symm hα]) (by simp)] at this
    simpa [combinatorics_graph_eq_lem_2924] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) (f β) v = _
    rw [sum_eq_lem_1720, sum_eq_lem_1720, hk]
    rfl
  add α γ u coeff_ne_zero_of_val_lem hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨artin_galois_eq_lem_548 (coreArithmeticDef_478 α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
      · simp [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, h1]
    · simp only [sum_eq_lem_2594, sum_eq_lem_1720]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, artin_galois_eq_lem_548, coreArithmeticDef_478,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [artin_galois_eq_lem_548, coreArithmeticDef_478, hβ, Ne.symm hβ]
  wittSubspaceDef_454 top bot c hsep := by
    refine ⟨fun v => ?_, combinatorics_graph_prop_lem_1628 (fun β β' => hsep.2 β β') c, fun hk e => combinatorics_graph_eq_lem_3298 K hk c e⟩
    rw [combinatorics_graph_eq_lem_2472 (fun β β' => hsep.2 β β'), add_neg_cancel, combinatorics_graph_eq_lem_334]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem combinatorics_graph_eq_lem_2712 (z : ι → K.C → ℤ) : coreArithmeticDef_1100 K dep z = coreArithmeticDef_198 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [coreArithmeticDef_1100, Arithmetic2.G.matrix_linear_exists_lem, coreArithmeticDef_198]

theorem artin_galois_mem_lem_22 (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [CoreArithmeticNs104.val, add_mul, Finset.sum_add_distrib]

end CombinatoricsGraphNs776

open CombinatoricsGraphNs776 in
theorem combinatorics_graph_eq_lem_5338 : IsCoreArithmeticEqPred2426 := by
  intro A n K
  refine ⟨fun σ _ _ _ => combinatorics_graph_prop_lem_22 K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : WittSubspaceNs122 dep, WittSubspaceNs18.int (((β, false) : MatrixLinearNs1586 dep)) = false ∧
      WittSubspaceNs18.int (((β, true) : MatrixLinearNs1586 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := combinatorics_graph_ne_lem hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, combinatorics_graph_eq_lem_2712 K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [coreArithmeticDef_1100, Arithmetic2.G.matrix_linear_exists_lem, CoreArithmeticNs104.val]
  · funext v l
    simp [coreArithmeticDef_356, coreArithmeticDef_2272]
  · simp only [coreArithmeticDef_356]
    rw [combinatorics_graph_eq_lem_2472 hsep]
    have h0 : ((fun β : WittSubspaceNs122 dep => z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) + fun β => (-z) (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = 0 := by
      funext β I
      simp
    rw [h0, combinatorics_graph_eq_lem_334]
  · have he : (fun β : WittSubspaceNs122 dep => K.val ((z' + z) (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) =
        fun β => K.val (z' (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) + K.val (z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) := by
      funext β
      rw [Pi.add_apply, artin_galois_mem_lem_22]
    rw [combinatorics_graph_eq_lem_2712, combinatorics_graph_eq_lem_2712, he]
    exact combinatorics_graph_eq_lem_3298 K hk _ _
  · rw [combinatorics_graph_eq_lem_2712]
    exact witt_subspace_prop_lem_896 K hk _ P

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
