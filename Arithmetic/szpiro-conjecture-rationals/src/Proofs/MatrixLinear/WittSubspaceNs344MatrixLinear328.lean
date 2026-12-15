module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

open MvPolynomial

namespace MatrixLinearNs1812

def matrixLinearDef_328 {σ : Type} {κ : ℕ} (a : DegStruct σ κ) (s : σ) : Fin (κ + 1) :=
  ⟨a.1 s, Nat.lt_succ_of_le (by have h := Finsupp.le_degree s a.1; rw [a.2] at h; exact h)⟩

theorem inj_prop_lem_136 (σ : Type) (κ : ℕ) :
    Function.Injective (matrixLinearDef_328 : DegStruct σ κ → σ → Fin (κ + 1)) := by
  intro a b h
  apply Subtype.ext
  ext s
  exact congrArg Fin.val (congrFun h s)

theorem card_le_lem_524 (σ : Type) [Fintype σ] (κ : ℕ) : Finite (DegStruct σ κ) :=
  Finite.of_injective _ (inj_prop_lem_136 σ κ)

theorem card_le_lem_392 (σ : Type) [Fintype σ] (κ : ℕ) [Fintype (DegStruct σ κ)] :
    Fintype.card (DegStruct σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective _ (inj_prop_lem_136 σ κ)
  simpa [Fintype.card_fun, Fintype.card_fin] using h

noncomputable def mvpolyPolyDef_886 {σ : Type} {κ : ℕ} [Fintype (DegStruct σ κ)] (μ : DegStruct σ κ → ℤ) : MvPolynomial σ ℤ :=
  ∑ i, monomial i.1 (μ i)

theorem coeff_eq_lem_746 {σ : Type} {κ : ℕ} [Fintype (DegStruct σ κ)] (μ : DegStruct σ κ → ℤ)
    (i : DegStruct σ κ) : (mvpolyPolyDef_886 μ).coeff i.1 = μ i := by
  classical
  unfold mvpolyPolyDef_886
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro e
    exact absurd (Subtype.ext e) hj
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem matrix_linear_mem_of_coeff_lem_4 {σ : Type} {κ : ℕ} [Fintype (DegStruct σ κ)] (μ : DegStruct σ κ → ℤ)
    (a : σ →₀ ℕ) : (mvpolyPolyDef_886 μ).coeff a = 0 ∨ ∃ i, (mvpolyPolyDef_886 μ).coeff a = μ i := by
  classical
  by_cases h : ∃ i : DegStruct σ κ, i.1 = a
  · obtain ⟨i, rfl⟩ := h
    exact Or.inr ⟨i, coeff_eq_lem_746 μ i⟩
  · left
    unfold mvpolyPolyDef_886
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right_iff]
    intro e
    exact absurd ⟨j, e⟩ h

theorem matrix_linear_prop_lem_114 {σ : Type} {κ : ℕ} [Fintype (DegStruct σ κ)] (μ : DegStruct σ κ → ℤ) :
    (mvpolyPolyDef_886 μ).IsHomogeneous κ :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_monomial _ i.2)

theorem sum_eq_lem_146 {σ : Type} {κ : ℕ} [Fintype (DegStruct σ κ)] (μ : DegStruct σ κ → ℤ) (x : σ → ℤ) :
    eval x (mvpolyPolyDef_886 μ) = ∑ i, μ i * eval x (monomial i.1 1) := by
  unfold mvpolyPolyDef_886
  rw [map_sum]
  simp [eval_monomial]

theorem log_abs_le_lem_10 {v : ℤ} (core_arithmetic_eq_lem_15176 : 1 ≤ v) : artinGaloisDef v = Real.log v := by
  have h : (1 : ℝ) ≤ v := by exact_mod_cast core_arithmetic_eq_lem_15176
  show Real.log (max 1 |(v : ℝ)|) = _
  rw [abs_of_nonneg (by linarith), max_eq_right h]

theorem log_le_of_abs_lem_2 {x : ℤ} {A : ℝ} (hA : 0 ≤ A) (h : |(x : ℝ)| ≤ Real.exp A) : artinGaloisDef x ≤ A := by
  show Real.log (max 1 |(x : ℝ)|) ≤ A
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hA) h

theorem exp_deg_abs_le_lem {σ : Type} (x : σ → ℤ) (a : σ →₀ ℕ) (T : ℝ)
    (hx : ∀ s, artinGaloisDef (x s) ≤ T) : |((eval x (monomial a 1) : ℤ) : ℝ)| ≤ Real.exp (a.degree * T) := by
  rw [eval_monomial, one_mul, Finsupp.prod, Int.cast_prod, Finset.abs_prod]
  have hs : ∀ s, |(x s : ℝ)| ≤ Real.exp T := fun s =>
    (le_max_right _ _).trans
      ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 |(x s : ℝ)|))).1 (hx s))
  calc ∏ s ∈ a.support, |((x s ^ a s : ℤ) : ℝ)| ≤ ∏ s ∈ a.support, Real.exp T ^ a s := by
        apply Finset.prod_le_prod₀ (fun s _ => abs_nonneg _)
        intro s _
        rw [Int.cast_pow, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hs s) _
    _ = Real.exp (a.degree * T) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
        rfl

def artinGaloisDef_10 (M m : ℕ) : ℕ := (2 * m * M + 1) * (M + 1) ^ 2 + 1

def matrixLinearDef_436 (M : ℕ) : ℕ := M.factorial + M

end MatrixLinearNs1812

open MatrixLinearNs1812 in
theorem matrix_linear_eq_lem_12426 : MatrixLinearNs1812 := by
  intro hSM σ _ κ m k hm
  have : Finite (DegStruct σ κ) := card_le_lem_524 σ κ
  let : Fintype (DegStruct σ κ) := Fintype.ofFinite _
  let : DecidableEq (DegStruct σ κ) := Classical.decEq _
  have h_step_hyp_9646 : Fintype.card (DegStruct σ κ) ≤ (κ + 1) ^ Fintype.card σ := card_le_lem_392 σ κ
  generalize (κ + 1) ^ Fintype.card σ = M at h_step_hyp_9646
  refine ⟨artinGaloisDef_10 M m, matrixLinearDef_436 M, ‹_›, ‹_›, ?_⟩
  intro J x v matrix_eq_zero_lem_168 hx core_arithmetic_eq_lem_15176 h_step_hyp_5540 hH
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (DegStruct σ κ) = N := ⟨_, rfl⟩
  rw [hN] at h_step_hyp_9646
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast h_step_hyp_9646
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_finrank_le_hyp_52 : ((artinGaloisDef_10 M m : ℕ) : ℝ) = 2 * m * M * (M + 1) ^ 2 + (M + 1) ^ 2 + 1 := by
    unfold artinGaloisDef_10; push_cast; ring
  rw [h_finrank_le_hyp_52] at matrix_eq_zero_lem_168
  have hP0 : (0 : ℝ) ≤ 2 * m * M * (M + 1) ^ 2 := by positivity
  have prop_fld_1538 : (0 : ℝ) ≤ M := by positivity
  have hQ : (M : ℝ) + 1 ≤ (M + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
  have hJ1 : 1 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h_le_hyp_5780 : (N : ℝ) < J := by linarith
  have h_mem_hyp_1720 : (N : ℝ) * (N + 1) ^ 2 * (2 * m) ≤ J := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ M * (M + 1) ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith [show (M : ℝ) * (M + 1) ^ 2 * (2 * m) = 2 * m * M * (M + 1) ^ 2 by ring]
  have h_le_hyp_6076 : ((N : ℝ) + 1) ^ 2 ≤ 2 * J := by
    have : ((N : ℝ) + 1) ^ 2 ≤ (M + 1) ^ 2 := by gcongr
    linarith
  obtain ⟨X, hX⟩ : ∃ X, Real.exp (J / (2 * m)) = X := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, Real.exp (J / (4 * m)) = E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ⌊Real.exp (J / m)⌋₊ = B := ⟨_, rfl⟩
  have hX2 : X ^ 2 = Real.exp (J / m) := by
    rw [← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have val_fld_1674 : E ^ 2 = X := by
    rw [← hE, ← hX, sq, ← Real.exp_add]; congr 1; field_simp; ring
  have val_fld_2826 : 1 ≤ E := by rw [← hE]; exact Real.one_le_exp (by positivity)
  have hc0 : (0 : ℝ) ≤ N * (N + 1) ^ 2 := by positivity
  have h_card_eq_hyp_30 : (N : ℝ) * (N + 1) ^ 2 + 1 ≤ X := by
    have h1 : (N : ℝ) * (N + 1) ^ 2 ≤ J / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]; exact h_mem_hyp_1720
    have h2 := Real.add_one_le_exp (J / (2 * m))
    rw [hX] at h2
    linarith
  have h_eq_hyp_8844 : (B : ℝ) ≤ Real.exp (J / m) := by rw [← hB]; exact Nat.floor_le (Real.exp_pos _).le
  have h_exp_hyp_22 : Real.exp (J / m) < B + 1 := by rw [← hB]; exact Nat.lt_floor_add_one _
  have hX1 : 1 ≤ X := by linarith
  have h_subset_hyp_160 : (N : ℝ) * (N + 1) ^ 2 * X ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ X - N * (N + 1) ^ 2 by linarith)
      (by linarith : (0 : ℝ) ≤ X)
    have h3 : X * (X - N * (N + 1) ^ 2) = X ^ 2 - N * (N + 1) ^ 2 * X := by ring
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_exp_hyp_22
    linarith
  have h_lt_hyp_1298 : (0 : ℝ) < B := by
    have h1 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : X ^ 2 < B + 1 := by rw [hX2]; exact h_exp_hyp_22
    linarith
  have h_lt_hyp_1470 : 0 < B := by exact_mod_cast h_lt_hyp_1298
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from core_arithmetic_eq_lem_15176)
  rw [log_abs_le_lem_10 (show (1 : ℤ) ≤ v from core_arithmetic_eq_lem_15176)] at h_step_hyp_5540 ⊢
  have h_exp_hyp_2 : Real.exp ((κ * k + 2) * J) ≤ v := (Real.le_log_iff_exp_le (by linarith)).1 h_step_hyp_5540
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ κ * k := by positivity
  have h_log_le_hyp_6 : 2 * J ≤ Real.log v := by
    have h1 : ((κ : ℝ) * k + 2) * J = κ * k * J + 2 * J := by ring
    have h2 : (0 : ℝ) ≤ κ * k * J := mul_nonneg core_arithmetic_exists_lem_758 h_lt_hyp_1466
    linarith
  have h_lt_hyp_794 : J ≤ Real.log v := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log v := by linarith
  have hU' : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg core_arithmetic_eq_lem_15176.le
  have h_le_hyp_1910 : ((v.toNat : ℕ) : ℝ) = v := by rw [← Int.cast_natCast, hU']
  obtain ⟨ξ, h_step_hyp_45016⟩ : ∃ ξ : DegStruct σ κ → ℤ, ξ = fun i => eval x (monomial i.1 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, Real.exp (κ * (k * J)) = P := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [← hP]; exact Real.one_le_exp (by positivity)
  have hξ : ∀ i, |(ξ i : ℝ)| ≤ P := by
    intro i
    have h := exp_deg_abs_le_lem x i.1 (k * J) hx
    rw [i.2, hP] at h
    rw [h_step_hyp_45016]
    exact h
  have hind : ∀ μ : DegStruct σ κ → ℤ, (∀ i, |μ i| ≤ (B : ℤ)) → ∑ i, μ i * ξ i = 0 → μ = 0 := by
    intro μ hμ hsum
    by_contra coeff_ne_zero_of_val_lem
    apply hH
    refine ⟨mvpolyPolyDef_886 μ, ?_, matrix_linear_prop_lem_114 μ,
      ⟨(matrix_linear_prop_lem_114 μ).totalDegree_le, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
        by_contra h
        exact coeff_ne_zero_of_val_lem (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
      intro h0
      apply hi
      rw [← coeff_eq_lem_746 μ i, h0]
      simp
    · intro a
      have h_step_hyp_40776 : |((mvpolyPolyDef_886 μ).coeff a : ℝ)| ≤ Real.exp (J / m) := by
        rcases matrix_linear_mem_of_coeff_lem_4 μ a with h | ⟨i, h⟩
        · rw [h]; simp only [Int.cast_zero, abs_zero]; exact (Real.exp_pos _).le
        · rw [h]
          have : |(μ i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hμ i
          linarith
      have h := log_le_of_abs_lem_2 (by positivity) h_step_hyp_40776
      rw [le_div_iff₀ hm0] at h
      linarith
    · rw [sum_eq_lem_146]
      simpa [h_step_hyp_45016] using hsum
  have h_sum_mem_hyp_98 : (B : ℝ) * ∑ i, |(ξ i : ℝ)| < v := by
    have hs : ∑ i, |(ξ i : ℝ)| ≤ N * P := by
      calc ∑ i, |(ξ i : ℝ)| ≤ ∑ _i : DegStruct σ κ, P := Finset.sum_le_sum (fun i _ => hξ i)
        _ = N * P := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
    have matrix_linear_eq_lem_5150 : Real.exp (J / m) ≤ Real.exp J := Real.exp_le_exp.2 (div_le_self h_lt_hyp_1466 hm1)
    have h_finrank_exp_le_hyp : (N : ℝ) < Real.exp J := lt_of_lt_of_le h_le_hyp_5780 (by linarith [Real.add_one_le_exp J])
    calc (B : ℝ) * ∑ i, |(ξ i : ℝ)| ≤ Real.exp (J / m) * (N * P) :=
          mul_le_mul h_eq_hyp_8844 hs (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ Real.exp J * (N * P) := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_5150 (by positivity)
      _ < Real.exp J * (Real.exp J * P) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_finrank_exp_le_hyp (by linarith)) (Real.exp_pos _)
      _ = Real.exp ((κ * k + 2) * J) := by rw [← hP, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ v := h_exp_hyp_2
  have h_sum_mem_hyp_162 : (B : ℤ) * ∑ i, |ξ i| < ((v.toNat : ℕ) : ℤ) := by
    rw [hU']
    exact_mod_cast h_sum_mem_hyp_98
  obtain ⟨t, w, ht, diff_det_eq_of_matrix_lem_6, hy, hw⟩ := hSM (DegStruct σ κ) ξ v.toNat B h_lt_hyp_1470 h_sum_mem_hyp_162 hind
  rw [hN] at hy hw
  have h_eq_hyp_322 : ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ 1 := by
    have hs : √((N : ℝ) / B) ≤ 1 / ((N + 1) * E) := by
      rw [show (1 : ℝ) / ((N + 1) * E) = √((1 / ((N + 1) * E)) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      rw [div_pow, one_pow, mul_pow, val_fld_1674, div_le_div_iff₀ h_lt_hyp_1298 (by positivity)]
      calc (N : ℝ) * (((N : ℝ) + 1) ^ 2 * X) = (N : ℝ) * ((N : ℝ) + 1) ^ 2 * X := by ring
        _ ≤ (B : ℝ) := h_subset_hyp_160
        _ = 1 * (B : ℝ) := by ring
    calc ((N : ℝ) + 1) * √((N : ℝ) / B) * E ≤ (N + 1) * (1 / ((N + 1) * E)) * E := by gcongr
      _ = 1 := by field_simp
  have h_submodule_mem_hyp_62 : ∀ b i, |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ v := by
    intro b i
    have h := hy b i
    rw [hU', h_le_hyp_1910] at h
    calc |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| * E ≤ (v * ((N + 1) * √((N : ℝ) / B))) * E :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = v * ((N + 1) * √((N : ℝ) / B) * E) := by ring
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by linarith)
      _ = v := mul_one _
  have hyv : ∀ b i, |((t b : ℤ) * ξ i + v * w b i)| ≤ v := by
    intro b i
    have h := h_submodule_mem_hyp_62 b i
    have h0 := abs_nonneg ((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)
    have : |((((t b : ℤ) * ξ i + v * w b i : ℤ)) : ℝ)| ≤ v := (le_mul_of_one_le_right h0 val_fld_2826).trans h
    exact_mod_cast this
  refine ⟨fun b => (t b : ℤ), w, fun b i => (t b : ℤ) * ξ i + v * w b i, ?_, ?_, ?_, ?_⟩
  · intro b i
    simp only [h_step_hyp_45016]
  · rw [hU'] at diff_det_eq_of_matrix_lem_6
    exact diff_det_eq_of_matrix_lem_6
  ·
    have h_det_ne_zero_hyp_56 := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i) (x := v)
      (fun b i => by rw [AbsoluteValue.abs_apply, Matrix.of_apply]; exact hyv b i)
    rw [AbsoluteValue.abs_apply, hN, nsmul_eq_mul] at h_det_ne_zero_hyp_56
    have h_det_hyp_34 : |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)| ≤
        (N.factorial : ℝ) * (v : ℝ) ^ N := by exact_mod_cast h_det_ne_zero_hyp_56
    apply log_le_of_abs_lem_2 (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_998)
    rw [show ((matrixLinearDef_436 M : ℕ) : ℝ) = (M.factorial : ℝ) + M by unfold matrixLinearDef_436; push_cast; ring]
    rw [add_mul, Real.exp_add, Real.exp_nat_mul (Real.log v) M, Real.exp_log (by linarith)]
    have h_log_hyp_282 : 1 ≤ Real.log v := by linarith
    have hf1 : (N.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le h_step_hyp_9646
    have hf2 : (M.factorial : ℝ) + 1 ≤ Real.exp (M.factorial * Real.log v) := by
      have h1 := Real.add_one_le_exp (M.factorial : ℝ)
      have h2 : Real.exp (M.factorial : ℝ) ≤ Real.exp (M.factorial * Real.log v) := by
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ M.factorial := by positivity
        exact le_mul_of_one_le_right this h_log_hyp_282
      linarith
    have deriv_coeff_nat_deg_le_lem_6 : (v : ℝ) ^ N ≤ (v : ℝ) ^ M := pow_le_pow_right₀ hv1 h_step_hyp_9646
    calc |(((Matrix.of fun b i => (t b : ℤ) * ξ i + v * w b i).det : ℤ) : ℝ)|
        ≤ (N.factorial : ℝ) * (v : ℝ) ^ N := h_det_hyp_34
      _ ≤ Real.exp (M.factorial * Real.log v) * (v : ℝ) ^ M :=
          mul_le_mul (by linarith) deriv_coeff_nat_deg_le_lem_6 (by positivity) (Real.exp_pos _).le
  · intro b i
    refine ⟨?_, ?_, ?_⟩
    ·
      have hA : 0 ≤ Real.log v - J / (4 * m) := by
        have : J / (4 * m) ≤ J := div_le_self h_lt_hyp_1466 (by linarith)
        linarith
      apply log_le_of_abs_lem_2 hA
      rw [Real.exp_sub, Real.exp_log (by linarith), hE, le_div_iff₀ (by linarith)]
      exact h_submodule_mem_hyp_62 b i
    ·
      apply log_le_of_abs_lem_2 h_log_le_hyp_998
      rw [Real.exp_log (by linarith), Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← h_le_hyp_1910]
      exact_mod_cast (ht b).le
    ·
      apply log_le_of_abs_lem_2 h_log_le_hyp_998
      rw [Real.exp_log (by linarith)]
      have hw' : |(w b i : ℝ)| ≤ |(ξ i : ℝ)| + ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hw b i
      have h_exp_le_hyp_34 : P * Real.exp (2 * J) ≤ v := by
        calc P * Real.exp (2 * J) = Real.exp ((κ * k + 2) * J) := by
              rw [← hP, ← Real.exp_add]; congr 1; ring
          _ ≤ v := h_exp_hyp_2
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * J)) (by linarith : (0 : ℝ) ≤ P)
      have h2 := mul_nonneg (sub_nonneg.2 hP1) h_lt_hyp_1466
      have h3 : P * (2 * J + 1) = 2 * (P * J) + P := by ring
      have h4 : (P - 1) * J = P * J - J := by ring
      linarith [hξ i]

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
