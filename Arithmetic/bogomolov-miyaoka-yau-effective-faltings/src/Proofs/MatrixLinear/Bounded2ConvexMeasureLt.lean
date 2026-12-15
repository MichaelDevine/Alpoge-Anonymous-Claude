import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem convex_measure_lt_of_mvpoly_poly_lem (hU : L.WittSubspaceNs36) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  linarith [hU.size.2.2.2]

private theorem tendsto_log_prime_eventually_lem (hU : L.WittSubspaceNs36) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.combinatorics_graph_le_lem_2790.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := convex_measure_lt_of_mvpoly_poly_lem hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem core_arithmetic_le_lem_6446 (hU : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [tendsto_log_prime_eventually_lem hU])) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_of_card_sum_lem_2 (hU : L.WittSubspaceNs36) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_eq_hyp_6070 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.ConvexMeasureSitesNs2 z a (L.S.κ * D + k' * L.IsLogPrimeEqPred) k := by
  refine ⟨hcard, h_eq_hyp_6070, ha, ?_, hk⟩
  have h_le_hyp_166 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have matrix_eq_zero_lem_168 := tendsto_log_prime_eventually_lem hU
  have h_le_hyp_5262 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have h_mem_hyp_2372 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_5262 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.IsLogPrimeEqPred ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
    have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_mem_hyp_2372 h_lt_hyp_678.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold CoreArithmeticGeneratorsNs.top
  nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_166 hl]

private theorem card_le_of_sum_lem_8 (order : IsCardDegSumExistsPred) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (coreArithmeticDef_992 (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem core_arithmetic_eq_lem_14572 (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) := by
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem matrix_linear_prop_lem_2314 (j : Fin n) :
    coreArithmeticDef_992 (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [coreArithmeticDef_992]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [coreArithmeticDef_992, h', h]

private theorem matrix_linear_eq_lem_13792 (basic : CoreArithmeticNs3218) (h_step_hyp_55656 : IsMatrixDetCardNeZeroPred) (hU : L.WittSubspaceNs36)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.MatrixLinearNs1664 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_step_hyp_55656 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (fun _ => 0) 0 0).1
        core_arithmetic_eq_lem_14572
    exact ((h_step_hyp_55656 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := convex_measure_lt_of_mvpoly_poly_lem hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← matrix_linear_prop_lem_2314] at hl
    unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := core_arithmetic_le_lem_6446 hU
    push_cast
    linarith

private theorem matrix_linear_eq_lem_6804 (basic : CoreArithmeticNs3218) (h_step_hyp_55656 : IsMatrixDetCardNeZeroPred) (hU : L.WittSubspaceNs36)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.CoreArithmeticNs16) (hδ : δ ≠ 0)
    (diff_on_diff_exists_lem_8 : logNorm δ ≤ L.J) :
    L.MatrixLinearNs1664 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := matrix_linear_eq_lem_13792 basic h_step_hyp_55656 hU hB m hm
  have hx := convex_measure_lt_of_mvpoly_poly_lem hU
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_step_hyp_55656 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [diff_det_eq_of_matrix_lem_6]; exact hδ) (by rw [diff_det_eq_of_matrix_lem_6]; exact diff_on_diff_exists_lem_8)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem matrix_linear_exists_lem_364 : IsCoreArithmeticEqPred1828 := by
  intro house basic diff_eq_of_diff_on_lem_6 order core_arithmetic_exists_lem_1016 wittSubspaceDef_534 h_step_hyp_55656 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_le_hyp_11368 h_mem_hyp_2592 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := convex_measure_lt_of_mvpoly_poly_lem hU
  have matrix_eq_zero_lem_168 := tendsto_log_prime_eventually_lem hU
  have h_mem_hyp_2608 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_le_hyp_11368
  have diff_on_diff_exists_lem_8 : logNorm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have h_step_hyp_51620 := hR.card_le_of_mvpoly_poly_lem_20
  have hW := matrix_linear_eq_lem_6804 basic h_step_hyp_55656 hU hB (by omega) m hmn δ hδ diff_on_diff_exists_lem_8
  have h_eq_hyp_6070 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.matrix_linear_mem_of_mvpoly_poly_lem_134 l
    · change L.x ≤ 3 * L.x
      linarith
  have h_card_hyp_162 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_step_hyp_33364 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_sum_mem_hyp_140 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim z fun _ : Unit => 3 * L.x) (coreArithmeticDef_992 (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred) (c + 2) :=
    matrix_linear_prop_of_card_sum_lem_2 hU _ _ _ _ _ (by omega) h_eq_hyp_6070 (card_le_of_sum_lem_8 order _ h_step_hyp_33364 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have h_eq_hyp_2060 := ((h_step_hyp_55656 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_step_hyp_7150 hW
  have h_cont_hyp_126 : L.ConvexMeasureNs1152 (Sum.elim z fun _ : Unit => 3 * L.x) (absDef_190 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine core_arithmetic_exists_lem_1016 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, val_fld_1424, val_fld_2760⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact val_fld_1424 l
    · rw [val_fld_2760 β]
      simp
  have h_card_lt_hyp : L.ConvexMeasureNs326 (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_card_hyp_162, h_eq_hyp_6070, h_step_hyp_33364, h_sum_mem_hyp_140, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := wittSubspaceDef_534 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (absDef_190 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) h_card_lt_hyp hm1 h_cont_hyp_126
    h_le_hyp_11368 h_mem_hyp_2592 h_eq_hyp_2060
  have hrows : (absDef_190 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => absDef_190 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at hg
  rw [hrows] at hg
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b b' : Unit => sum_eq_lem_32 (fun b => absDef_190 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]
  have h_step_hyp_14074 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_eq_hyp_2888 := matrix_linear_prop_of_card_sum_lem_2 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (coreArithmeticDef_992 (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_eq_hyp_6070
    (card_le_of_sum_lem_8 order _ (fun β => h_step_hyp_33364 _) h_step_hyp_14074) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := diff_eq_of_diff_on_lem_6 L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => absDef_190 w (fun _ _ : Unit => δ) (Sum.inr b))
    (coreArithmeticDef_992 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_eq_hyp_2888 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190])
    (by rw [diff_det_eq_of_matrix_lem_6]; exact hδ)
    (by rw [diff_det_eq_of_matrix_lem_6]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      coreArithmeticDef_992 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = coreArithmeticDef_992 (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [coreArithmeticDef_992]
    · simp [coreArithmeticDef_992, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.MatrixLinearNs1664 (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := core_arithmetic_le_lem_6446 hU
    push_cast
    linarith
  have h_det_eq_hyp_6 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_sum_le_hyp_6 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_step_hyp_55656 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]) h_eq_hyp_6070 (by omega) h_det_eq_hyp_6
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
