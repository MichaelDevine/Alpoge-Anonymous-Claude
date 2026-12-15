module
public import Proofs.MatrixLinear.AbelianHeightsMatrixExistsPred124
public import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def sumMatrixDef_6 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ τ *ᵥ (matrixDef_858 n + α)) +
    2 * Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ (z + β)))

def matrixDef_872 (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem matrix_linear_eq_of_matrix_lem_1186 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g M) :
    matrixDef_362 M τ z c = sumMatrixDef_6 τ (matrixDef_872 M c.1) (matrixDef_872 M c.2) z := by
  unfold matrixDef_362 sumMatrixDef_6
  rfl

theorem matrix_linear_eq_of_matrix_lem_388 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : sumMatrixDef_6 τ (α + matrixDef_858 k) β z = sumMatrixDef_6 τ α β z := by
  unfold sumMatrixDef_6
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ τ *ᵥ (matrixDef_858 n + α)) +
      2 * Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : matrixDef_858 (n + k) + α = matrixDef_858 n + (α + matrixDef_858 k) := by
    ext j; simp [matrixDef_858]; ring
  rw [this]

theorem matrix_linear_eq_of_matrix_lem_910 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : sumMatrixDef_6 τ α (β + matrixDef_858 l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 l)) * sumMatrixDef_6 τ α β z := by
  unfold sumMatrixDef_6
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ matrixDef_858 l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [matrixDef_858, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ τ *ᵥ (matrixDef_858 n + α)) +
        2 * Real.pi * I * ((matrixDef_858 n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 l)) *
        exp (2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ matrixDef_858 l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem matrix_linear_eq_of_matrix_lem_204 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem matrix_linear_eq_of_matrix_lem_712 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : sumMatrixDef_6 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        sumMatrixDef_6 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold sumMatrixDef_6
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := matrix_linear_eq_of_matrix_lem_204 hτ α (matrixDef_858 n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem matrix_linear_eq_of_matrix_lem_544 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : sumMatrixDef_6 τ α β (z + matrixDef_858 n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 n)) * sumMatrixDef_6 τ α β z := by
  rw [← matrix_linear_eq_of_matrix_lem_910]
  have hz : z + matrixDef_858 n + β = z + (β + matrixDef_858 n) := by abel
  unfold sumMatrixDef_6
  rw [hz]

theorem matrix_linear_eq_of_matrix_lem_770 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : sumMatrixDef_6 τ α β (z + τ *ᵥ matrixDef_858 n) =
      exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n)) -
        2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ (z + β))) * sumMatrixDef_6 τ α β z := by
  unfold sumMatrixDef_6
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n)) -
        2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((matrixDef_858 m + α) ⬝ᵥ τ *ᵥ (matrixDef_858 m + α)) +
        2 * Real.pi * I * ((matrixDef_858 m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have core_arithmetic_eq_lem_15176 : matrixDef_858 (m + n) = matrixDef_858 m + matrixDef_858 n := by
    ext j; simp [matrixDef_858]
  have h1 := matrix_linear_eq_of_matrix_lem_204 hτ (matrixDef_858 m) (matrixDef_858 n)
  have h2 := matrix_linear_eq_of_matrix_lem_204 hτ α (matrixDef_858 n)
  rw [core_arithmetic_eq_lem_15176]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma matrix_linear_eq_of_matrix_lem_340 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    sumMatrixDef_4 1 τ u = sumMatrixDef_6 τ 0 0 := by
  ext z
  unfold sumMatrixDef_4 sumMatrixDef_6
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((matrixDef_858 m + 0) ⬝ᵥ τ *ᵥ (matrixDef_858 m + 0)) +
      2 * Real.pi * I * ((matrixDef_858 m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = matrixDef_858 (m + u) := by
    ext j; simp [matrixDef_858]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma matrix_linear_eq_of_matrix_lem_756 (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (sumMatrixDef_4 1 τ) = {sumMatrixDef_6 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, matrix_linear_eq_of_matrix_lem_340]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem matrix_linear_eq_of_diff_matrix_lem (h_mem_hyp_2074 : IsSubmoduleMatrixLtPred) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + matrixDef_858 n) = exp (2 * Real.pi * I * (α ⬝ᵥ matrixDef_858 n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ matrixDef_858 n) =
      exp (-(Real.pi * I * (matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n)) -
        2 * Real.pi * I * (matrixDef_858 n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * sumMatrixDef_6 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have matrixLinearDef_1242 : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((matrixLinearDef_1242.const_mul _).const_add _).neg.cexp.mul hf'
  have h_step_hyp_24042 : IsDiffSubmoduleMatrixEqPred 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + matrixDef_858 m - e - β = (w - e - β) + matrixDef_858 m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ matrixDef_858 m - e - β = (w - e - β) + τ *ᵥ matrixDef_858 m := by abel
      have hs := matrix_linear_eq_of_matrix_lem_204 hτ.1 α (matrixDef_858 m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := h_mem_hyp_2074 g 1 τ one_pos hτ h h_step_hyp_24042
  rw [matrix_linear_eq_of_matrix_lem_756, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [matrix_linear_eq_of_matrix_lem_712 hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def polynomialRingsDef_1170 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma matrix_linear_eq_lem_13218 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((polynomialRingsDef_1170 M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [polynomialRingsDef_1170]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma matrix_linear_eq_lem_11618 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      matrixDef_872 M (polynomialRingsDef_1170 M hM u) + matrixDef_858 (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [matrixDef_872, matrixDef_858, matrix_linear_eq_lem_13218]
  rw [hu]
  field_simp

theorem matrix_linear_eq_of_matrix_lem_314 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    sumMatrixDef_6 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (matrixDef_872 M (polynomialRingsDef_1170 M hM u) ⬝ᵥ matrixDef_858 (fun j => v j / (M : ℤ)))) *
        matrixDef_362 M τ z (polynomialRingsDef_1170 M hM u, polynomialRingsDef_1170 M hM v) := by
  rw [matrix_linear_eq_lem_11618 M hM u, matrix_linear_eq_lem_11618 M hM v,
    matrix_linear_eq_of_matrix_lem_388, matrix_linear_eq_of_matrix_lem_910, matrix_linear_eq_of_matrix_lem_1186]

theorem diff_eq_of_matrix_lem_16 (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (sumMatrixDef_6 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : sumMatrixDef_6 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (matrixDef_872 M (polynomialRingsDef_1170 M hM u) ⬝ᵥ matrixDef_858 (fun j => v j / (M : ℤ)))) *
        matrixDef_362 M τ z (polynomialRingsDef_1170 M hM u, polynomialRingsDef_1170 M hM v) := by
    ext z; exact matrix_linear_eq_of_matrix_lem_314 M hM τ u v z
  rw [h]
  exact (MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 _).const_mul _

theorem diff_eq_of_matrix_lem_28 (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      sumMatrixDef_6 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (diff_eq_of_matrix_lem_16 M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end Arithmetic2.AbelianHeights
