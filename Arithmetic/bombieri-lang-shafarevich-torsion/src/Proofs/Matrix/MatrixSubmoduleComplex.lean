module
public import Proofs.MvPolynomial.MvpolyMatrixDet64
public import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixComplexExpDef_12 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ τ *ᵥ (complexDef_594 n + α)) +
    2 * Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ (z + β)))

def complexDef_611 (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem eq_of_matrix_complex_lem_252 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) :
    aux_sym_3667 M τ z c = matrixComplexExpDef_12 τ (complexDef_611 M c.1) (complexDef_611 M c.2) z := by
  unfold aux_sym_3667 matrixComplexExpDef_12
  rfl

theorem eq_of_matrix_complex_lem_79 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : matrixComplexExpDef_12 τ (α + complexDef_594 k) β z = matrixComplexExpDef_12 τ α β z := by
  unfold matrixComplexExpDef_12
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ τ *ᵥ (complexDef_594 n + α)) +
      2 * Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : complexDef_594 (n + k) + α = complexDef_594 n + (α + complexDef_594 k) := by
    ext j; simp [complexDef_594]; ring
  rw [this]

theorem exp_of_matrix_complex_lem_11 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : matrixComplexExpDef_12 τ α (β + complexDef_594 l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ complexDef_594 l)) * matrixComplexExpDef_12 τ α β z := by
  unfold matrixComplexExpDef_12
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (complexDef_594 n ⬝ᵥ complexDef_594 l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [complexDef_594, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ τ *ᵥ (complexDef_594 n + α)) +
        2 * Real.pi * I * ((complexDef_594 n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ complexDef_594 l)) *
        exp (2 * Real.pi * I * (complexDef_594 n ⬝ᵥ complexDef_594 l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem eq_of_complex_lem_152 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem exp_of_matrix_complex_lem_7 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : matrixComplexExpDef_12 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        matrixComplexExpDef_12 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold matrixComplexExpDef_12
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := eq_of_complex_lem_152 hτ α (complexDef_594 n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem exp_of_matrix_complex_lem_5 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : matrixComplexExpDef_12 τ α β (z + complexDef_594 n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complexDef_594 n)) * matrixComplexExpDef_12 τ α β z := by
  rw [← exp_of_matrix_complex_lem_11]
  have hz : z + complexDef_594 n + β = z + (β + complexDef_594 n) := by abel
  unfold matrixComplexExpDef_12
  rw [hz]

theorem exp_of_matrix_complex_lem_9 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : matrixComplexExpDef_12 τ α β (z + τ *ᵥ complexDef_594 n) =
      exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n)) -
        2 * Real.pi * I * (complexDef_594 n ⬝ᵥ (z + β))) * matrixComplexExpDef_12 τ α β z := by
  unfold matrixComplexExpDef_12
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n)) -
        2 * Real.pi * I * (complexDef_594 n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((complexDef_594 m + α) ⬝ᵥ τ *ᵥ (complexDef_594 m + α)) +
        2 * Real.pi * I * ((complexDef_594 m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have aux_sym_6589 : complexDef_594 (m + n) = complexDef_594 m + complexDef_594 n := by
    ext j; simp [complexDef_594]
  have h1 := eq_of_complex_lem_152 hτ (complexDef_594 m) (complexDef_594 n)
  have h2 := eq_of_complex_lem_152 hτ α (complexDef_594 n)
  rw [aux_sym_6589]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma eq_of_matrix_complex_lem_69 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    matrixComplexExpDef_11 1 τ u = matrixComplexExpDef_12 τ 0 0 := by
  ext z
  unfold matrixComplexExpDef_11 matrixComplexExpDef_12
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((complexDef_594 m + 0) ⬝ᵥ τ *ᵥ (complexDef_594 m + 0)) +
      2 * Real.pi * I * ((complexDef_594 m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = complexDef_594 (m + u) := by
    ext j; simp [complexDef_594]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma eq_of_matrix_complex_lem_164 (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (matrixComplexExpDef_11 1 τ) = {matrixComplexExpDef_12 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, eq_of_matrix_complex_lem_69]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem complex_eq_of_matrix_deriv_lem_2 (h_step_26873 : matrixSubmoduleComplexDef_6) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + complexDef_594 n) = exp (2 * Real.pi * I * (α ⬝ᵥ complexDef_594 n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ complexDef_594 n) =
      exp (-(Real.pi * I * (complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n)) -
        2 * Real.pi * I * (complexDef_594 n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * matrixComplexExpDef_12 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have aux_sym_8385 : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((aux_sym_8385.const_mul _).const_add _).neg.cexp.mul hf'
  have h_step_21305 : matrixComplexDerivDef_6 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + complexDef_594 m - e - β = (w - e - β) + complexDef_594 m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ complexDef_594 m - e - β = (w - e - β) + τ *ᵥ complexDef_594 m := by abel
      have hs := eq_of_complex_lem_152 hτ.1 α (complexDef_594 m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := h_step_26873 g 1 τ one_pos hτ h h_step_21305
  rw [eq_of_matrix_complex_lem_164, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [exp_of_matrix_complex_lem_7 hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def aux_decl_974 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma complex_eq_lem_715 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((aux_decl_974 M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [aux_decl_974]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma complex_lem_317 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      complexDef_611 M (aux_decl_974 M hM u) + complexDef_594 (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [complexDef_611, complexDef_594, complex_eq_lem_715]
  rw [hu]
  field_simp

theorem complex_exp_of_matrix_lem_14 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    matrixComplexExpDef_12 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (complexDef_611 M (aux_decl_974 M hM u) ⬝ᵥ complexDef_594 (fun j => v j / (M : ℤ)))) *
        aux_sym_3667 M τ z (aux_decl_974 M hM u, aux_decl_974 M hM v) := by
  rw [complex_lem_317 M hM u, complex_lem_317 M hM v,
    eq_of_matrix_complex_lem_79, exp_of_matrix_complex_lem_11, eq_of_matrix_complex_lem_252]

theorem complex_deriv_of_matrix_lem_18 (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (matrixComplexExpDef_12 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : matrixComplexExpDef_12 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (complexDef_611 M (aux_decl_974 M hM u) ⬝ᵥ complexDef_594 (fun j => v j / (M : ℤ)))) *
        aux_sym_3667 M τ z (aux_decl_974 M hM u, aux_decl_974 M hM v) := by
    ext z; exact complex_exp_of_matrix_lem_14 M hM τ u v z
  rw [h]
  exact (MeasurableMeasureNs59.complex_deriv_lem_25 hτ.2 _).const_mul _

theorem complex_deriv_of_matrix_lem_33 (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      matrixComplexExpDef_12 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (complex_deriv_of_matrix_lem_18 M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end aux_sym_5167.aux_sym_6953
