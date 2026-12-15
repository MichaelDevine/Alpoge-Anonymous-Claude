import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

namespace MatrixLinearNs884

variable {k S : Type} [Field k] [Fintype S] (β : Valuation k ℝ≥0)

theorem log_card_sum_le_lem_2 {ι : Type} (s : Finset ι) (f : ι → k) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ i ∈ s, (β (f i) : ℝ) ≤ E) : (β (∑ i ∈ s, f i) : ℝ) ≤ E := by
  have : β (∑ i ∈ s, f i) ≤ E.toNNReal :=
    β.map_sum_le fun i hi => (Real.le_toNNReal_iff_coe_le hE).mpr (h i hi)
  exact (Real.le_toNNReal_iff_coe_le hE).mp this

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 (m : ℕ) {x y : k} {A B : ℝ} (hx : (β x : ℝ) ≤ A) (hy : (β y : ℝ) ≤ B) :
    (β ((-1) ^ m * x * y) : ℝ) ≤ A * B := by
  rw [map_mul, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, NNReal.coe_mul]
  exact mul_le_mul hx hy (by positivity) (le_trans (by positivity) hx)

theorem det_exists_lem_36 (hM : MatrixDetInjStruct) {r n q : ℕ} (X : Fin r → S → k) (Λ : Fin n → S → k)
    (hΛ : ∀ j π, β (Λ j π) ≤ 1) (ρ : Fin q → Fin r) (τ : Fin q → Fin n)
    (h0 : (Matrix.of fun i j => ∑ π, X (ρ i) π * Λ (τ j) π).det ≠ 0) :
    ∃ C : Fin q → S, β (Matrix.of fun i j => ∑ π, X (ρ i) π * Λ (τ j) π).det ≤
      β (Matrix.of fun i j => X (ρ i) (C j)).det := by
  have e : (Matrix.of fun i j => ∑ π, X (ρ i) π * Λ (τ j) π) =
      ((Matrix.of fun i π => Λ (τ i) π) * Matrix.of fun π j => X (ρ j) π).transpose := by
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  have e' : ∀ C : Fin q → S, (Matrix.of fun i j => X (ρ i) (C j)) =
      ((Matrix.of fun π j => X (ρ j) π).submatrix C id).transpose := by
    intro C
    ext i j
    simp
  rw [e, Matrix.det_transpose] at h0 ⊢
  obtain ⟨C, -, hC⟩ := hM k (Fin q) S β (Matrix.of fun i π => Λ (τ i) π)
    (Matrix.of fun π j => X (ρ j) π) (fun i π => hΛ (τ i) π) h0
  exact ⟨C, by rw [e', Matrix.det_transpose]; exact hC⟩

omit [Fintype S] in
theorem matrix_det_eq_lem_188 {r q : ℕ} (X X' : Fin r → S → k) (a₀ : Fin r) (π₀ : S) (hm : X a₀ π₀ ≠ 0)
    (hX' : ∀ a π, X' a π = X a π - X a π₀ / X a₀ π₀ * X a₀ π) (ρ : Fin q → Fin r) (C : Fin q → S) :
    (Matrix.of fun i j => X (Matrix.vecCons a₀ ρ i) (Matrix.vecCons π₀ C j)).det =
      X a₀ π₀ * (Matrix.of fun i j => X' (ρ i) (C j)).det := by
  let K : Matrix (Fin (q + 1)) (Fin (q + 1)) k := Matrix.of fun i j =>
    Matrix.vecCons (X a₀ (Matrix.vecCons π₀ C j)) (fun i' => X' (ρ i') (Matrix.vecCons π₀ C j)) i
  rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (B := K)
    (Matrix.vecCons 0 fun i => X (ρ i) π₀ / X a₀ π₀) 0 rfl ?_]
  · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have z : ∀ i : Fin q, K i.succ 0 = 0 := fun i => by
      simp [K, hX', div_mul_cancel₀ _ hm]
    simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have e : K.submatrix (Fin.succAbove 0) Fin.succ = Matrix.of fun i j => X' (ρ i) (C j) := by
      ext i j
      simp [K]
    rw [e]
    simp [K]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [K]
    · simp [K, hX']

end MatrixLinearNs884

open MatrixLinearNs884 in
theorem matrix_linear_eq_lem_2748 : MatrixLinearNs884 := by
  intro hP hM k _ β s r n b u Λ θ hθ hΛ core_arithmetic_eq_lem_15176 q σ τ
  set M : Fin r → Fin s × Fin s → k := fun a π => convex_measure_le_lem_54 b (u a) π with h_step_hyp_22732
  change (β (Matrix.of fun i j => ∑ π, M (σ i) π * Λ (τ j) π).det : ℝ) ≤
    Real.exp (θ + artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r - artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1)
  have h_step_hyp_24178 : ∀ a, 0 ≤ matrix_linear_le_lem_4 β a := fun a => by simp [matrix_linear_le_lem_4]
  have h_eq_hyp_9214 : matrix_linear_le_lem_4 β 1 = 1 := by simp [matrix_linear_le_lem_4]
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := fun m => hP k (matrix_linear_le_lem_4 β) s r b u m h_step_hyp_24178 h_eq_hyp_9214
  set D := Real.exp (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r) with hD
  have h_lt_hyp_780 : 0 < D := Real.exp_pos _
  have artin_galois_exists_of_submodule_matrix_lem : ∀ (p : ℕ) (ρ : Fin p → Fin r) (C : Fin p → Fin s × Fin s),
      (β (Matrix.of fun i j => M (ρ i) (C j)).det : ℝ) ≤ D := by
    intro p ρ C
    by_cases hρ : Function.Injective ρ
    · have hp : p ≤ r := by simpa using Fintype.card_le_of_injective ρ hρ
      exact ((witt_subspace_eq_of_mvpoly_poly_lem_350 r).2 _).mp le_rfl p hp ρ C
    · simp only [Function.Injective, not_forall] at hρ
      obtain ⟨i, i', h, coeff_ne_zero_of_val_lem⟩ := hρ
      rw [Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by ext j; simp [h])]
      simp only [map_zero, NNReal.coe_zero]
      exact h_lt_hyp_780.le
  by_cases h_eq_hyp_6070 : ∃ a π, 1 < β (M a π)
  · have : Nonempty (Fin r × (Fin s × Fin s)) := by
      obtain ⟨a, π, -⟩ := h_eq_hyp_6070
      exact ⟨(a, π)⟩
    obtain ⟨⟨a₀, π₀⟩, hmax⟩ := Finite.exists_max fun x : Fin r × (Fin s × Fin s) => β (M x.1 x.2)
    have h_log_hyp_54 : ∀ a π, β (M a π) ≤ β (M a₀ π₀) := fun a π => hmax (a, π)
    have hm1 : 1 < β (M a₀ π₀) := by
      obtain ⟨a, π, h⟩ := h_eq_hyp_6070
      exact h.trans_le (h_log_hyp_54 a π)
    have hm0 : M a₀ π₀ ≠ 0 := fun h => by simp [h] at hm1
    have h_lt_hyp_344 : (0 : ℝ) < β (M a₀ π₀) := by
      have : (1 : ℝ) < β (M a₀ π₀) := by exact_mod_cast hm1
      linarith
    have hp1 : artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1 ≤ Real.log (β (M a₀ π₀)) := by
      refine ((witt_subspace_eq_of_mvpoly_poly_lem_350 1).2 _).mpr fun p hp ρ C => ?_
      rw [Real.exp_log h_lt_hyp_344]
      interval_cases p
      · simp only [Matrix.det_isEmpty, matrix_linear_le_lem_4, map_one, NNReal.coe_one]
        exact_mod_cast hm1.le
      · rw [Matrix.det_unique]
        exact_mod_cast h_log_hyp_54 (ρ default) (C default)
    set c : Fin r → k := fun a => M a π₀ / M a₀ π₀ with hc
    have hcle : ∀ a, β (c a) ≤ 1 := fun a => by
      rw [hc, map_div₀]
      exact div_le_one_of_le₀ (h_log_hyp_54 a π₀) (by positivity)
    set M' : Fin r → Fin s × Fin s → k := fun a π => M a π - c a * M a₀ π with hM'
    set P' : Fin r → Fin n → k := fun a j => ∑ π, M' a π * Λ j π with hP'
    have h_eq_hyp_7050 : ∀ a j, (∑ π, M a π * Λ j π) = P' a j + c a * ∑ π, M a₀ π * Λ j π := by
      intro a j
      simp only [hP', hM', sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    have WittSubspaceNs1172 : ∀ (p : ℕ) (ρ : Fin p → Fin r) (τ' : Fin p → Fin n),
        (β (Matrix.of fun i j => P' (ρ i) (τ' j)).det : ℝ) ≤ D / β (M a₀ π₀) := by
      intro p ρ τ'
      by_cases h0 : (Matrix.of fun i j => P' (ρ i) (τ' j)).det = 0
      · rw [h0, map_zero, NNReal.coe_zero]
        positivity
      obtain ⟨C, hC⟩ := det_exists_lem_36 β hM M' Λ hΛ ρ τ' h0
      have h_step_hyp_18852 := matrix_det_eq_lem_188 M M' a₀ π₀ hm0 (fun a π => rfl) ρ C
      have hK := artin_galois_exists_of_submodule_matrix_lem (p + 1) (Matrix.vecCons a₀ ρ) (Matrix.vecCons π₀ C)
      rw [h_step_hyp_18852, map_mul, NNReal.coe_mul] at hK
      have hC' : (β (Matrix.of fun i j => P' (ρ i) (τ' j)).det : ℝ) ≤
          β (Matrix.of fun i j => M' (ρ i) (C j)).det := by exact_mod_cast hC
      rw [le_div_iff₀ h_lt_hyp_344]
      nlinarith
    have SchemesCurvesNs650 : ∀ (p : ℕ) (ρ : Fin p → Fin r) (τ' : Fin (p + 1) → Fin n),
        (β (Matrix.of fun i j => Matrix.vecCons (∑ π, M a₀ π * Λ (τ' j) π)
          (fun i' => P' (ρ i') (τ' j)) i).det : ℝ) ≤ Real.exp θ * (D / β (M a₀ π₀)) := by
      intro p ρ τ'
      rw [Matrix.det_succ_row_zero]
      refine log_card_sum_le_lem_2 β _ _ (by positivity) fun j _ => supp_tot_deg_le_of_mvpoly_poly_lem_4 β _ ?_ ?_
      · simpa using core_arithmetic_eq_lem_15176 a₀ (τ' j)
      · have e : (Matrix.of fun i j => Matrix.vecCons (∑ π, M a₀ π * Λ (τ' j) π)
            (fun i' => P' (ρ i') (τ' j)) i).submatrix Fin.succ j.succAbove =
            Matrix.of fun i j' => P' (ρ i) (τ' (j.succAbove j')) := by
          ext x y
          simp
        rw [e]
        exact WittSubspaceNs1172 p ρ _
    have h_exp_le_hyp_80 : 1 ≤ Real.exp θ := Real.one_le_exp hθ
    have h_eq_hyp_8532 : 1 ≤ D / β (M a₀ π₀) := by
      rw [le_div_iff₀ h_lt_hyp_344, one_mul]
      have := artin_galois_exists_of_submodule_matrix_lem 1 (fun _ => a₀) (fun _ => π₀)
      rwa [Matrix.det_unique] at this
    have hfin : Real.exp θ * (D / β (M a₀ π₀)) ≤
        Real.exp (θ + artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r - artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1) := by
      have e1 : Real.exp (artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1) ≤ β (M a₀ π₀) :=
        (Real.exp_le_exp.mpr hp1).trans (Real.exp_log h_lt_hyp_344).le
      rw [Real.exp_sub, Real.exp_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h_lt_hyp_780.le (Real.exp_pos _) e1)
        (Real.exp_pos _).le
    refine le_trans ?_ hfin
    cases q with
    | zero =>
      simp only [Matrix.det_isEmpty, map_one, NNReal.coe_one]
      nlinarith
    | succ p =>
      let N : Matrix (Fin (p + 2)) (Fin (p + 2)) k := Matrix.of fun i j =>
        Matrix.vecCons (Matrix.vecCons 1 (fun j' => ∑ π, M a₀ π * Λ (τ j') π) j)
          (fun i' => Matrix.vecCons (-c (σ i')) (fun j' => P' (σ i') (τ j')) j) i
      let N' : Matrix (Fin (p + 2)) (Fin (p + 2)) k := Matrix.of fun i j =>
        Matrix.vecCons (Matrix.vecCons 1 (fun j' => ∑ π, M a₀ π * Λ (τ j') π) j)
          (fun i' => Matrix.vecCons 0 (fun j' => ∑ π, M (σ i') π * Λ (τ j') π) j) i
      have h1 : N'.det = (Matrix.of fun i j => ∑ π, M (σ i) π * Λ (τ j) π).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have z : ∀ i : Fin (p + 1), N' i.succ 0 = 0 := fun i => by simp [N']
        simp only [z, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have e : N'.submatrix (Fin.succAbove 0) Fin.succ =
            Matrix.of fun i j => ∑ π, M (σ i) π * Λ (τ j) π := by
          ext i j
          simp [N']
        rw [e]
        simp [N']
      have h2 : N'.det = N.det := Matrix.det_eq_of_forall_row_eq_smul_add_const
        (Matrix.vecCons 0 fun i => c (σ i)) 0 rfl (by
          intro i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · simp [N, N']
          · simp [N, N']
          · simp [N, N']
          · simpa [N, N'] using h_eq_hyp_7050 (σ i) (τ j))
      rw [← h1, h2, Matrix.det_succ_column_zero]
      refine log_card_sum_le_lem_2 β _ _ (by positivity) fun i _ => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · have hy : (β (N.submatrix (Fin.succAbove 0) Fin.succ).det : ℝ) ≤
            Real.exp θ * (D / β (M a₀ π₀)) := by
          have e : N.submatrix (Fin.succAbove 0) Fin.succ =
              Matrix.of fun i j => P' (σ i) (τ j) := by
            ext x y
            simp [N]
          rw [e]
          exact (WittSubspaceNs1172 _ σ τ).trans (le_mul_of_one_le_left (by positivity) h_exp_le_hyp_80)
        simpa only [one_mul] using supp_tot_deg_le_of_mvpoly_poly_lem_4 β _ (A := 1) (by simp [N]) hy
      · have hx : (β (N i.succ 0) : ℝ) ≤ 1 := by
          simp only [N, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
            Valuation.map_neg]
          exact_mod_cast hcle _
        have hy : (β (N.submatrix i.succ.succAbove Fin.succ).det : ℝ) ≤
            Real.exp θ * (D / β (M a₀ π₀)) := by
          have e : N.submatrix i.succ.succAbove Fin.succ =
              Matrix.of fun x j => Matrix.vecCons (∑ π, M a₀ π * Λ (τ j) π)
                (fun i' => P' (σ (i.succAbove i')) (τ j)) x := by
            ext x y
            refine Fin.cases ?_ (fun x => ?_) x
            · simp [N]
            · simp [N, Fin.succ_succAbove_succ]
          rw [e]
          exact SchemesCurvesNs650 p _ τ
        simpa only [one_mul] using supp_tot_deg_le_of_mvpoly_poly_lem_4 β _ hx hy
  · simp only [not_exists, not_lt] at h_eq_hyp_6070
    have hp1 : artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u 1 ≤ 0 := by
      refine ((witt_subspace_eq_of_mvpoly_poly_lem_350 1).2 0).mpr fun p hp ρ C => ?_
      rw [Real.exp_zero]
      interval_cases p
      · simp [matrix_linear_le_lem_4]
      · rw [Matrix.det_unique]
        exact_mod_cast h_eq_hyp_6070 _ _
    refine le_trans ?_ (Real.exp_le_exp.mpr (by linarith : artin_galois_exists_lem_16 (matrix_linear_le_lem_4 β) b u r ≤ _))
    by_cases h0 : (Matrix.of fun i j => ∑ π, M (σ i) π * Λ (τ j) π).det = 0
    · rw [h0, map_zero, NNReal.coe_zero]
      exact h_lt_hyp_780.le
    obtain ⟨C, hC⟩ := det_exists_lem_36 β hM M Λ hΛ σ τ h0
    exact (NNReal.coe_le_coe.mpr hC).trans (artin_galois_exists_of_submodule_matrix_lem q σ C)

end Arithmetic2.Parshin.Loc
