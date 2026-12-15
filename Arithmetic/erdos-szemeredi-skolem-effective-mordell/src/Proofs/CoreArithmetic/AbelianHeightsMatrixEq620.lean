module
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart46
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix302

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g M : ℕ}

private lemma matrix_eq_lem_620 {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem core_arithmetic_eq_of_matrix_lem_262 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * sumMatrixDef_6 τ' d₁ d₂ (P *ᵥ w) =
      s * sumMatrixDef_6 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    sumMatrixDef_6 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * sumMatrixDef_6 τ m₁ m₂ z := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← core_arithmetic_eq_lem_15176] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have witt_subspace_prop_lem_538 : z + τ *ᵥ m₁ + m₂ = z + v := by rw [core_arithmetic_eq_lem_15176]; abel
  have linear_recurrence_eq_lem_486 := matrix_linear_eq_of_matrix_lem_712 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have linear_recurrence_eq_lem_500 := matrix_linear_eq_of_matrix_lem_712 hτ' d₁ d₂ (P *ᵥ (z + v))
  have linear_recurrence_eq_lem_844 := matrix_linear_eq_of_matrix_lem_712 hτ m₁ m₂ z
  rw [hw] at linear_recurrence_eq_lem_500
  rw [witt_subspace_prop_lem_538] at linear_recurrence_eq_lem_844
  have e2 := matrix_eq_lem_620 linear_recurrence_eq_lem_500
  have matrix_linear_eq_lem_662 := matrix_eq_lem_620 linear_recurrence_eq_lem_844
  have matrix_linear_eq_lem_9940 : sumMatrixDef_6 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * sumMatrixDef_6 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [linear_recurrence_eq_lem_486, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have ArtinGaloisNs2390 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have CoreArithmeticNs2740 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have MatrixLinearNs2454 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have PolynomialRingsNs136 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := matrix_linear_eq_of_matrix_lem_204 hτ' _ _
  have PolynomialRingsNs1328 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := matrix_linear_eq_of_matrix_lem_204 hN _ _
  have MatrixLinearNs1934 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [core_arithmetic_eq_lem_15176, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * ArtinGaloisNs2390 + (Real.pi * I) * PolynomialRingsNs136 + (Real.pi * I) * S1 +
      (Real.pi * I) * CoreArithmeticNs2740 + (2 * Real.pi * I) * MatrixLinearNs2454 + (Real.pi * I) * PolynomialRingsNs1328 + (Real.pi * I) * MatrixLinearNs1934
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        sumMatrixDef_6 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma core_arithmetic_eq_of_matrix_lem_484 (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, matrixDef_872, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem core_arithmetic_eq_of_matrix_lem_100 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : CoreArithmeticNs3768 g M) :
    ∃ k l : Fin g → ℤ,
      matrixDef_872 M (matrixDef_72 γ hM c).1 + matrixDef_858 k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      matrixDef_872 M (matrixDef_72 γ hM c).2 + matrixDef_858 l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_872 M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := matrixMatrixDef_302 γ *ᵥ IsCoreArithmeticLtPred28 c +
    ((2 * t / 2 : ℕ) : ℤ) • matrixDef_914 γ with hV
  have hres := core_arithmetic_eq_lem_5662 hM V
  have h_ne_zero_hyp_806 : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((matrixDef_72 γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, matrixMatrixDef_302, IsCoreArithmeticLtPred28, matrixDef_914,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have log_height_le_lem_26 := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at log_height_le_lem_26
    have hc := congrArg (fun s : ℤ => (s : ℂ)) log_height_le_lem_26
    have matrix_linear_exists_lem_1318 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, core_arithmetic_eq_of_matrix_lem_484, matrixDef_872, matrixDef_858]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((matrixDef_72 γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, matrixMatrixDef_302, IsCoreArithmeticLtPred28, matrixDef_914,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have log_height_le_lem_26 := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at log_height_le_lem_26
    have hc := congrArg (fun s : ℤ => (s : ℂ)) log_height_le_lem_26
    have matrix_linear_exists_lem_1318 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, core_arithmetic_eq_of_matrix_lem_484, matrixDef_872, matrixDef_858]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem core_arithmetic_eq_lem_25414 (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ matrixDef_858 l)) ^ (8 * M ^ 2) = 1 := by
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hXY : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) =
      ((∑ j, X j * Y j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hab : (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) =
      ((∑ j, a j * b j : ℤ) : ℂ) / M ^ 2 := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have hXe : (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) =
      ((∑ j, X j * e j : ℤ) : ℂ) / (2 * M) := by
    simp only [dotProduct]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have h_sum_eq_hyp_28 : (fun j => (r j : ℂ) / M) ⬝ᵥ matrixDef_858 l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, matrixDef_858]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, h_sum_eq_hyp_28, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma core_arithmetic_eq_lem_958 (a : Fin g → Fin M) :
    matrixDef_872 M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [matrixDef_872]

theorem abs_eq_lem_1322 : IsPolynomialRingsEqPred988 := by
  intro hact hmem h_mem_hyp_2074 hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | h_lt_hyp_2154
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : matrixMatrixDef_50 γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l artin_galois_exists_lem_838 using fun c => core_arithmetic_eq_of_matrix_lem_100 γ h_lt_hyp_2154 hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at artin_galois_exists_lem_838
  let π := matrixDef_262 hγ h_lt_hyp_2154
  let K : CoreArithmeticNs3768 g M → ℂ := fun c =>
    (D *ᵥ matrixDef_872 M c.1 - C *ᵥ matrixDef_872 M c.2) ⬝ᵥ
        (A *ᵥ matrixDef_872 M c.2 - B *ᵥ matrixDef_872 M c.1) / 2 -
      matrixDef_872 M c.1 ⬝ᵥ matrixDef_872 M c.2 / 2 +
      (D *ᵥ matrixDef_872 M c.1 - C *ᵥ matrixDef_872 M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - matrixDef_872 M (π c).1 ⬝ᵥ matrixDef_858 (l c))),
    fun c => ?_, fun T hT => core_arithmetic_prop_of_matrix_lem_114 hγ h_lt_hyp_2154 hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ matrixDef_872 M c.1 - C *ᵥ matrixDef_872 M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, core_arithmetic_eq_of_matrix_lem_484, core_arithmetic_eq_of_matrix_lem_484]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ matrixDef_872 M c.2 - B *ᵥ matrixDef_872 M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, core_arithmetic_eq_of_matrix_lem_484, core_arithmetic_eq_of_matrix_lem_484]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, core_arithmetic_eq_lem_958 c.1, core_arithmetic_eq_lem_958 c.2, core_arithmetic_eq_lem_958 (π c).1, hd₂]
    exact core_arithmetic_eq_lem_25414 h_lt_hyp_2154 _ _ _ _ _ _ _
  obtain ⟨hT, h_step_hyp_34436, h_step_hyp_15192, h_mem_hyp_1184, hPQ, h_supp_mem_hyp_60⟩ := det_eq_of_matrix_lem_96 hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := core_arithmetic_eq_of_matrix_lem_564 hact h_mem_hyp_2074 hnz hγ hτ
  simp only [matrixDetMatrixDef_22, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at h_step_hyp_15192 h_mem_hyp_1184 hPQ h_supp_mem_hyp_60 hs h_step_hyp_34436
  set P := (matrixMatrixDef_46 γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, h_step_hyp_34436, fun z c => ?_⟩
  have hx : matrixMatrixDef_50 γ τ *ᵥ (D *ᵥ matrixDef_872 M c.1 - C *ᵥ matrixDef_872 M c.2) + (A *ᵥ matrixDef_872 M c.2 - B *ᵥ matrixDef_872 M c.1) =
      P *ᵥ (τ *ᵥ matrixDef_872 M c.1 + matrixDef_872 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_mem_hyp_1184, h_step_hyp_15192, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := h_supp_mem_hyp_60.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ matrixDef_872 M c.1 - C *ᵥ matrixDef_872 M c.2) = matrixDef_872 M c.1 - N *ᵥ (τ *ᵥ matrixDef_872 M c.1 + matrixDef_872 M c.2) := by
    have h_step_hyp_50370 : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_hyp_50370, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      sumMatrixDef_6 (matrixMatrixDef_50 γ τ) d₁ d₂ (P *ᵥ w) = s * sumMatrixDef_6 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := core_arithmetic_eq_of_matrix_lem_262 hτ.1 hT.1 h_supp_mem_hyp_60 d₁ d₂ s hs'
    (matrixDef_872 M c.1) (matrixDef_872 M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := artin_galois_exists_lem_838 c
  rw [← h1, ← h2, matrix_linear_eq_of_matrix_lem_388, matrix_linear_eq_of_matrix_lem_910] at hgen
  rw [matrix_linear_eq_of_matrix_lem_1186, matrix_linear_eq_of_matrix_lem_1186,
    show π c = matrixDef_72 γ h_lt_hyp_2154 c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (matrixDef_872 M (matrixDef_72 γ h_lt_hyp_2154 c).1 ⬝ᵥ matrixDef_858 (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end Arithmetic2.AbelianHeights
