module
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.Matrix.MatrixDetComplexEq24
public import Proofs.Matrix.MatrixFinset5

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g M : ℕ}

private lemma exp_eq_of_complex_lem_4 {a b X : ℂ} (h : a = exp X * b) : b = exp (-X) * a := by
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exp_of_matrix_complex_lem_3 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (hN : N.IsSymm) (d₁ d₂ : Fin g → ℂ) (s : ℂ)
    (hs : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) * matrixComplexExpDef_12 τ' d₁ d₂ (P *ᵥ w) =
      s * matrixComplexExpDef_12 τ 0 0 w)
    (m₁ m₂ x y z : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    matrixComplexExpDef_12 τ' (x + d₁) (y + d₂) (P *ᵥ z) =
      s * exp (2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂)) *
        exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * matrixComplexExpDef_12 τ m₁ m₂ z := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, v = τ *ᵥ m₁ + m₂ := ⟨_, rfl⟩
  rw [← aux_sym_6589] at hx hy
  have hw : P *ᵥ (z + v) + τ' *ᵥ d₁ + d₂ = P *ᵥ z + τ' *ᵥ (x + d₁) + (y + d₂) := by
    rw [mulVec_add, ← hx, mulVec_add]; abel
  have aux_sym_6080 : z + τ *ᵥ m₁ + m₂ = z + v := by rw [aux_sym_6589]; abel
  have aux_sym_5336 := exp_of_matrix_complex_lem_7 hτ' (x + d₁) (y + d₂) (P *ᵥ z)
  have aux_sym_5555 := exp_of_matrix_complex_lem_7 hτ' d₁ d₂ (P *ᵥ (z + v))
  have aux_sym_9236 := exp_of_matrix_complex_lem_7 hτ m₁ m₂ z
  rw [hw] at aux_sym_5555
  rw [aux_sym_6080] at aux_sym_9236
  have e2 := exp_eq_of_complex_lem_4 aux_sym_5555
  have aux_sym_755 := exp_eq_of_complex_lem_4 aux_sym_9236
  have aux_sym_7858 : matrixComplexExpDef_12 τ' d₁ d₂ (P *ᵥ (z + v)) =
      exp (Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v))) * (s * matrixComplexExpDef_12 τ 0 0 (z + v)) := by
    rw [← hs, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [aux_sym_5336, e2, aux_sym_7858, aux_sym_755]
  have hP : ∀ u, x ⬝ᵥ P *ᵥ u = m₁ ⬝ᵥ u - u ⬝ᵥ N *ᵥ v := by
    intro u
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ v) u]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ v - x ⬝ᵥ y := by
    have := congrArg (x ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination this
  have aux_sym_8303 : d₁ ⬝ᵥ P *ᵥ v = d₁ ⬝ᵥ τ' *ᵥ x + d₁ ⬝ᵥ y := by
    have := congrArg (d₁ ⬝ᵥ ·) hx
    simp only [dotProduct_add] at this
    linear_combination -this
  have aux_sym_7370 : x ⬝ᵥ P *ᵥ v = m₁ ⬝ᵥ v - v ⬝ᵥ N *ᵥ v := hP v
  have aux_sym_9301 : x ⬝ᵥ P *ᵥ z = m₁ ⬝ᵥ z - z ⬝ᵥ N *ᵥ v := hP z
  have aux_sym_448 : x ⬝ᵥ τ' *ᵥ d₁ = d₁ ⬝ᵥ τ' *ᵥ x := eq_of_complex_lem_152 hτ' _ _
  have aux_sym_6087 : v ⬝ᵥ N *ᵥ z = z ⬝ᵥ N *ᵥ v := eq_of_complex_lem_152 hN _ _
  have aux_sym_7618 : m₁ ⬝ᵥ v = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by rw [aux_sym_6589, dotProduct_add]
  have key : Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂))) =
      2 * Real.pi * I * (x ⬝ᵥ y / 2 - m₁ ⬝ᵥ m₂ / 2 + x ⬝ᵥ d₂) +
        Real.pi * I * (z ⬝ᵥ N *ᵥ z) := by
    simp only [dotProduct_add, add_dotProduct, mulVec_add]
    linear_combination (-2 * Real.pi * I) * aux_sym_8303 + (Real.pi * I) * aux_sym_448 + (Real.pi * I) * S1 +
      (Real.pi * I) * aux_sym_7370 + (2 * Real.pi * I) * aux_sym_9301 + (Real.pi * I) * aux_sym_6087 + (Real.pi * I) * aux_sym_7618
  calc _ = s * exp (Real.pi * I * ((x + d₁) ⬝ᵥ τ' *ᵥ (x + d₁)) +
        2 * Real.pi * I * ((x + d₁) ⬝ᵥ (P *ᵥ z + (y + d₂))) +
      -(Real.pi * I * (d₁ ⬝ᵥ τ' *ᵥ d₁) + 2 * Real.pi * I * (d₁ ⬝ᵥ (P *ᵥ (z + v) + d₂))) +
      Real.pi * I * ((z + v) ⬝ᵥ N *ᵥ (z + v)) +
      -(Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ (z + m₂)))) *
        matrixComplexExpDef_12 τ m₁ m₂ z := by
          simp only [Complex.exp_add]; ring
    _ = _ := by rw [key, Complex.exp_add]; ring

private lemma complex_of_matrix_lem_45 (X : Matrix (Fin g) (Fin g) ℤ) (a : Fin g → Fin M) :
    X.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M a =
      fun j => ((X *ᵥ fun i => ((a i : ℕ) : ℤ)) j : ℂ) / M := by
  ext j
  simp only [mulVec, dotProduct, complexDef_611, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem complex_exists_of_matrix_lem (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (h2 : 2 ∣ M) (c : aux_sym_10374 g M) :
    ∃ k l : Fin g → ℤ,
      complexDef_611 M (matrixDef_23 γ hM c).1 + complexDef_594 k =
          γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M c.1 -
            γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M c.2 +
            (fun j => ((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j : ℂ) / 2) ∧
      complexDef_611 M (matrixDef_23 γ hM c).2 + complexDef_594 l =
          γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M c.2 -
            γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_611 M c.1 +
            (fun j => ((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j : ℂ) / 2) := by
  obtain ⟨t, rfl⟩ := h2
  have ht : 2 * t / 2 = t := by omega
  set V := matrixDef_356 γ *ᵥ aux_sym_4021 c +
    ((2 * t / 2 : ℕ) : ℤ) • auxDef_14152 γ with hV
  have hres := aux_eq_lem_3746 hM V
  have h_step_22929 : ((2 * t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨fun j => V (Sum.inl j) / (2 * t : ℕ), fun j => V (Sum.inr j) / (2 * t : ℕ), ?_, ?_⟩
  · ext j
    have h1 : (((matrixDef_23 γ hM c).1 j : ℕ) : ℤ) = V (Sum.inl j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inl j)
    have h2' : V (Sum.inl j) = (γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j -
        (γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j := by
      simp only [hV, ht, matrixDef_356, aux_sym_4021, auxDef_14152,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
    have aux_sym_2075 := Int.emod_add_mul_ediv (V (Sum.inl j)) (2 * t : ℕ)
    rw [← h1, h2'] at aux_sym_2075
    have hc := congrArg (fun s : ℤ => (s : ℂ)) aux_sym_2075
    have aux_sym_9449 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, complex_of_matrix_lem_45, complexDef_611, complexDef_594]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc
  · ext j
    have h1 : (((matrixDef_23 γ hM c).2 j : ℕ) : ℤ) = V (Sum.inr j) % (2 * t : ℕ) :=
      congrFun hres (Sum.inr j)
    have h2' : V (Sum.inr j) = (γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j -
        (γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j + (t : ℤ) * (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j := by
      simp only [hV, ht, matrixDef_356, aux_sym_4021, auxDef_14152,
        fromBlocks_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inr, neg_mulVec]
      simp [Function.comp_def, sub_eq_add_neg]
      ring
    have aux_sym_2075 := Int.emod_add_mul_ediv (V (Sum.inr j)) (2 * t : ℕ)
    rw [← h1, h2'] at aux_sym_2075
    have hc := congrArg (fun s : ℤ => (s : ℂ)) aux_sym_2075
    have aux_sym_9449 : (t : ℂ) ≠ 0 := by
      have : t ≠ 0 := by omega
      exact_mod_cast this
    simp only [Pi.add_apply, Pi.sub_apply, complex_of_matrix_lem_45, complexDef_611, complexDef_594]
    rw [h2']
    push_cast at hc ⊢
    field_simp
    linear_combination hc

private theorem complex_exp_eq_lem_39 (hM : 0 < M) (X Y a b e r l : Fin g → ℤ) :
    exp (2 * Real.pi * I *
      ((fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (Y j : ℂ) / M) / 2 -
        (fun j => (a j : ℂ) / M) ⬝ᵥ (fun j => (b j : ℂ) / M) / 2 +
        (fun j => (X j : ℂ) / M) ⬝ᵥ (fun j => (e j : ℂ) / 2) -
        (fun j => (r j : ℂ) / M) ⬝ᵥ complexDef_594 l)) ^ (8 * M ^ 2) = 1 := by
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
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
  have h_step_32379 : (fun j => (r j : ℂ) / M) ⬝ᵥ complexDef_594 l = ((∑ j, r j * l j : ℤ) : ℂ) / M := by
    simp only [dotProduct, complexDef_594]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [hXY, hab, hXe, h_step_32379, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨4 * (∑ j, X j * Y j) - 4 * (∑ j, a j * b j) + 4 * M * (∑ j, X j * e j) -
    8 * M * (∑ j, r j * l j), ?_⟩
  push_cast
  field_simp
  ring


private lemma complex_eq_lem_33 (a : Fin g → Fin M) :
    complexDef_611 M a = fun j => ((((a j : ℕ) : ℤ)) : ℂ) / M := by
  ext j; simp [complexDef_611]

theorem aux_lem_28329 : auxDef_8486 := by
  intro hact hmem h_step_26873 hnz g M hM γ hγ
  rcases Nat.eq_zero_or_pos M with rfl | h_step_52482
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
      fun τ hτ => ⟨1, 1, 0, one_ne_zero, by simp, fun z c => ?_⟩⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have h : matrixComplexDef_22 γ τ = τ := Subsingleton.elim _ _
      simp [h]
    · exact (c.1 ⟨0, hg⟩).elim0
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) with hA
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) with hB
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) with hC
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) with hD
  set d₁ : Fin g → ℂ := fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₁
  set d₂ : Fin g → ℂ := fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2 with hd₂
  choose k l aux_sym_8910 using fun c => complex_exists_of_matrix_lem γ h_step_52482 hM c
  simp only [← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at aux_sym_8910
  let π := matrixDef_92 hγ h_step_52482
  let K : aux_sym_10374 g M → ℂ := fun c =>
    (D *ᵥ complexDef_611 M c.1 - C *ᵥ complexDef_611 M c.2) ⬝ᵥ
        (A *ᵥ complexDef_611 M c.2 - B *ᵥ complexDef_611 M c.1) / 2 -
      complexDef_611 M c.1 ⬝ᵥ complexDef_611 M c.2 / 2 +
      (D *ᵥ complexDef_611 M c.1 - C *ᵥ complexDef_611 M c.2) ⬝ᵥ d₂
  refine ⟨π, fun c => exp (2 * Real.pi * I * (K c - complexDef_611 M (π c).1 ⬝ᵥ complexDef_594 (l c))),
    fun c => ?_, fun T hT => of_matrix_finset_lem_7 hγ h_step_52482 hM T hT, fun τ hτ => ?_⟩
  ·
    have hX : D *ᵥ complexDef_611 M c.1 - C *ᵥ complexDef_611 M c.2 = fun j =>
        (((γ.toBlocks₂₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) - γ.toBlocks₂₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hD, hC, complex_of_matrix_lem_45, complex_of_matrix_lem_45]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    have hY : A *ᵥ complexDef_611 M c.2 - B *ᵥ complexDef_611 M c.1 = fun j =>
        (((γ.toBlocks₁₁ *ᵥ fun i => ((c.2 i : ℕ) : ℤ)) - γ.toBlocks₁₂ *ᵥ fun i => ((c.1 i : ℕ) : ℤ)) j : ℂ) / M := by
      rw [hA, hB, complex_of_matrix_lem_45, complex_of_matrix_lem_45]
      ext j; simp only [Pi.sub_apply]; push_cast; ring
    simp only [K]
    rw [hX, hY, complex_eq_lem_33 c.1, complex_eq_lem_33 c.2, complex_eq_lem_33 (π c).1, hd₂]
    exact complex_exp_eq_lem_39 h_step_52482 _ _ _ _ _ _ _
  obtain ⟨hT, h_step_30355, h_step_13420, h_step_14665, hPQ, h_step_38299⟩ := det_eq_of_matrix_complex_lem_8 hact hγ hτ
  obtain ⟨s, hs0, hs⟩ := complex_exp_ne_zero_of_matrix_lem hact h_step_26873 hnz hγ hτ
  simp only [matrixComplexDef_197, ← hA, ← hB, ← hC, ← hD, ← hd₁, ← hd₂] at h_step_13420 h_step_14665 hPQ h_step_38299 hs h_step_30355
  set P := (matrixComplexDef_19 γ τ)⁻¹ᵀ with hP
  set N := Cᵀ * P with hN
  refine ⟨s, P, N, hs0, h_step_30355, fun z c => ?_⟩
  have hx : matrixComplexDef_22 γ τ *ᵥ (D *ᵥ complexDef_611 M c.1 - C *ᵥ complexDef_611 M c.2) + (A *ᵥ complexDef_611 M c.2 - B *ᵥ complexDef_611 M c.1) =
      P *ᵥ (τ *ᵥ complexDef_611 M c.1 + complexDef_611 M c.2) := by
    rw [mulVec_add, mulVec_mulVec, h_step_14665, h_step_13420, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec]
    abel
  have e2 : Pᵀ * C = N := by
    have h := h_step_38299.eq
    simp only [hN, transpose_mul, transpose_transpose] at h
    exact h
  have e1 : Pᵀ * D + N * τ = 1 := by
    have h := congrArg Matrix.transpose hPQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e2] at h
    exact h
  have hy : Pᵀ *ᵥ (D *ᵥ complexDef_611 M c.1 - C *ᵥ complexDef_611 M c.2) = complexDef_611 M c.1 - N *ᵥ (τ *ᵥ complexDef_611 M c.1 + complexDef_611 M c.2) := by
    have h_step_44587 : Pᵀ * D = 1 - N * τ := eq_sub_of_add_eq e1
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_44587, e2, sub_mulVec, one_mulVec, mulVec_add,
      ← mulVec_mulVec]
    abel
  have hs' : ∀ w, exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) *
      matrixComplexExpDef_12 (matrixComplexDef_22 γ τ) d₁ d₂ (P *ᵥ w) = s * matrixComplexExpDef_12 τ 0 0 w := by
    intro w; rw [mul_comm]; exact hs w
  have hgen := exp_of_matrix_complex_lem_3 hτ.1 hT.1 h_step_38299 d₁ d₂ s hs'
    (complexDef_611 M c.1) (complexDef_611 M c.2) _ _ z hx hy
  obtain ⟨h1, h2⟩ := aux_sym_8910 c
  rw [← h1, ← h2, eq_of_matrix_complex_lem_79, exp_of_matrix_complex_lem_11] at hgen
  rw [eq_of_matrix_complex_lem_252, eq_of_matrix_complex_lem_252,
    show π c = matrixDef_23 γ h_step_52482 c from rfl]
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (2 * Real.pi * I * (complexDef_611 M (matrixDef_23 γ h_step_52482 c).1 ⬝ᵥ complexDef_594 (l c))))
  rw [hgen]
  simp only [K, mul_sub, Complex.exp_sub]
  field_simp
  rfl

end aux_sym_5167.aux_sym_6953
