module
public import Proofs.MvPolynomial.MvpolyMatrixDet163

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 MvPolynomial aux_sym_5167.aux_sym_10678.Core AuxNs4538

theorem of_card_lem_80 (hSM : matrixDetSumDef_8) (σ : Type) [Fintype σ] (κ m k M : ℕ) [Fintype (auxDef_4999 σ κ)]
    [DecidableEq (auxDef_4999 σ κ)] (hm : 0 < m) (h_step_8481 : Fintype.card (auxDef_4999 σ κ) ≤ M) :
    mvpolyMatrixDetDef_35 σ κ m k (auxDef_26 M m) (auxDef_3846 M) := by
  intro J x v aux_sym_5952 hx aux_sym_6589 h_step_4865 hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (auxDef_4999 σ κ) = N := ⟨_, rfl⟩
  rw [hN] at h_step_8481
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h_step_8481
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_16030 : ((auxDef_26 M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold auxDef_26; push_cast; ring
  rw [h_step_16030] at aux_sym_5952
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have aux_sym_7333 : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_20789 : (N : ℝ) < J := by linarith
  have h_step_21458 : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have h_step_21881 : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have aux_sym_2947 : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have aux_sym_4735 : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have h_step_18364 : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact h_step_21458
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have h_step_50523 : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have h_step_6695 : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have h_step_31711 : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_step_6695
    linarith
  have h_step_32122 : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_step_6695
    linarith
  have h_step_35682 : 0 < B := by exact_mod_cast h_step_32122
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from aux_sym_6589)
  rw [log_eq_lem_16 (show (1 : ℤ) ≤ v from aux_sym_6589)] at h_step_4865 ⊢
  have h_step_1070 : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 h_step_4865
  have aux_sym_6142 : (0 : ℝ) ≤ κ * k := by positivity
  have h_step_338 : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg aux_sym_6142 h_step_35628
    linarith
  have h_step_19878 : J ≤ Real.log v := by linarith
  have h_step_46413 : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg aux_sym_6589.le
  have h_step_7080 : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, h_step_39748⟩ : ∃ ξ : auxDef_4999 σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := exp_eval_le_lem x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [h_step_39748]
    exact h
  have hind : ∀ μ : auxDef_4999 σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra aux_sym_8036
    apply hH
    refine ⟨sumDef_150 μ, ?_, aux_lem_1368 μ,
      ⟨(aux_lem_1368 μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact aux_sym_8036 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← coeff_eq_lem_145 μ i, h0]
      simp
    · intro a
      have h_step_36023 : |((sumDef_150 μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases aux_sym_4676 μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := aux_le_lem_1096 (by positivity) h_step_36023
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [eval_sum_eq_lem_2]
      simpa [h_step_39748] using hsum
  have h_step_33349 : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : auxDef_4999 σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have aux_sym_4200 : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self h_step_35628 hm1)
    have h_step_23965 : (N : ℝ) < Real.exp J := lt_of_lt_of_le h_step_20789 (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul h_step_50523 hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right aux_sym_4200 (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_step_23965 (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := h_step_1070
  have h_step_55444 : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast h_step_33349
  obtain ⟨t, w, ht, aux_sym_6395, hy, hw⟩ := hSM (auxDef_4999 σ κ) ξ v.toNat B h_step_35682 h_step_55444 hind
  rw [hN] at hy hw
  have h_step_2030 : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, aux_sym_2947, div_le_div_iff₀ h_step_32122 (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := h_step_31711
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have h_step_40408 : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', h_step_7080] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left h_step_2030 (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := h_step_40408 b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 aux_sym_4735).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [h_step_39748]
  · rw [hU'] at aux_sym_6395
    exact aux_sym_6395
  ·
    have h_step_49285 := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at h_step_49285
    have h_step_16623 : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast h_step_49285
    apply aux_le_lem_1096 (mul_nonneg (Nat.cast_nonneg _) h_step_46413)
    rw [show ((auxDef_3846 M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold auxDef_3846; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have h_step_28299 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le h_step_8481
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this h_step_28299
      linarith
    have aux_sym_5406 : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 h_step_8481
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := h_step_16623
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) aux_sym_5406 (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self h_step_35628 (by linarith)
        linarith
      apply aux_le_lem_1096 hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact h_step_40408 b i
    ·
      apply aux_le_lem_1096 h_step_46413
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← h_step_7080]
      exact_mod_cast (ht b).le
    ·
      apply aux_le_lem_1096 h_step_46413
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have h_step_19585 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := h_step_1070
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) h_step_35628
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end aux_sym_5167.aux_sym_10678.AuxNs2143
