import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

variable {A : ConvexMeasureReductionNs} {n : ℕ} (L : CoreArithmeticGeneratorsNs A n)

private theorem core_arithmetic_le_lem_4092 (hU : L.WittSubspaceNs36) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem core_arithmetic_le_lem_218 (hU : L.WittSubspaceNs36) : 0 ≤ L.J := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem core_arithmetic_le_lem_516 (hU : L.WittSubspaceNs36) : 3 * L.x ≤ L.J := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hH := hU.size.2.2.1
  have h_le_hyp_11280 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem core_arithmetic_le_lem_2514 (hU : L.WittSubspaceNs36) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold CoreArithmeticGeneratorsNs.κ₁
  linarith

private theorem core_arithmetic_le_lem_6446 (hU : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  have := core_arithmetic_le_lem_218 L hU
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
  positivity

private theorem mono_eq_lem_2 (hB : CoreArithmeticNs3218) (hU : L.WittSubspaceNs36) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := core_arithmetic_le_lem_218 L hU
    unfold CoreArithmeticGeneratorsNs.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem core_arithmetic_eq_lem_14572 (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P fun _ _ : Unit => (1 : A.CoreArithmeticNs16) := by
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem core_arithmetic_le_lem_848 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem convex_measure_le_lem (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem matrix_linear_prop_of_poly_inj_lem (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem core_arithmetic_le_lem_1642 (hB : CoreArithmeticNs3218) (hD : IsLogLePred68) (hU : L.WittSubspaceNs36) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := core_arithmetic_le_lem_4092 L hU
  have hκ := core_arithmetic_le_lem_2514 L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_not_hyp_146
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652 L.x 0 z := by simp [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652]
    have hb := (hB L hU).1 z (by linarith) (h_not_hyp_146 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact mono_eq_lem_2 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_not_hyp_146
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have h_eq_hyp_4680 := core_arithmetic_le_lem_516 L hU
    have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) deriv_coeff_nat_deg_le_lem_6
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((CoreArithmeticGeneratorsNs.sumDef_10 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have diff_on_diff_exists_lem_8 : Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (CoreArithmeticGeneratorsNs.sumDef_10 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_log_le_hyp_998 : 0 ≤ Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_not_hyp_146 z' (by simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (CoreArithmeticGeneratorsNs.sumDef_10 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_not_hyp_146 z' (by simp only [CoreArithmeticGeneratorsNs.core_arithmetic_prop_lem_3652, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have core_arithmetic_exists_lem_630 := core_arithmetic_le_lem_848 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (convex_measure_le_lem p j)
    have hUc := le_trans (matrix_linear_prop_of_poly_inj_lem (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans core_arithmetic_exists_lem_630 hUc) ih₁ ih₂
    exact mono_eq_lem_2 L hB hU le_rfl core_arithmetic_exists_lem_630 hd

private theorem core_arithmetic_eq_zero_lem_1056 : coreArithmeticDef_992 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [coreArithmeticDef_992]

private theorem core_arithmetic_prop_lem_2188 (k : ℕ) (hk : k < n) :
    coreArithmeticDef_992 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [coreArithmeticDef_992, Pi.single_apply, Fin.ext_iff]

theorem core_arithmetic_eq_lem_478 : IsCoreArithmeticEqPred2848 := by
  intro hB hD A n L hU p z hN hp hz hzJ h_not_hyp_146 j hj
  have hx := core_arithmetic_le_lem_4092 L hU
  have matrix_eq_zero_lem_168 := core_arithmetic_le_lem_218 L hU
  have h_step_hyp_21172 : 0 ≤ z := le_trans (by positivity) hz
  have h_step_hyp_22378 := core_arithmetic_le_lem_6446 L hU
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
  rcases Nat.eq_zero_or_pos j with rfl | h_lt_hyp_1296
  · rw [core_arithmetic_eq_zero_lem_1056]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16))).1
      fun P => core_arithmetic_eq_lem_14572 P
    refine mono_eq_lem_2 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.IsLogPrimeEqPred := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [core_arithmetic_prop_lem_2188 k hk]
    have h := core_arithmetic_le_lem_1642 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_not_hyp_146
    refine mono_eq_lem_2 L hB hU ?_ (matrix_linear_prop_of_poly_inj_lem p ⟨k, hk⟩) h
    have matrix_linear_eq_lem_14132 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have h_le_hyp_2696 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_2696
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul matrix_linear_eq_lem_14132 hzJ h_step_hyp_21172 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC matrix_eq_zero_lem_168
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have artin_galois_eq_lem_4406 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold CoreArithmeticGeneratorsNs.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.IsLogPrimeEqPred =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
      ring
    rw [e1, e2]
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
