module
public import Proofs.MatrixLinear.MatrixLinearNs1664CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Matrix

private lemma padic_norm_sum_le_of_prime_lem (p : Nat.Primes) {α : Type*} (s : Finset α) (F : α → ℚ)
    (h : ∀ i ∈ s, padicNorm p (F i) ≤ 1) : padicNorm p (∑ i ∈ s, F i) ≤ 1 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact padicNorm.sum_le hs h

private lemma padic_norm_le_of_prime_lem_6 (p : Nat.Primes) (z : ℤ) {x : ℚ} (hx : padicNorm p x ≤ 1) :
    padicNorm p ((z : ℚ) * x) ≤ 1 := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [padicNorm.mul]
  calc padicNorm p (z : ℚ) * padicNorm p x ≤ 1 * 1 := mul_le_mul (padicNorm.of_int z) hx (padicNorm.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem det_eq_lem_260 : IsMatrixLinearEqPred1028 := by
  intro transfer lattice κ _ _ M M' ε hfin diff_det_eq_of_matrix_lem_6 hdet' hε
  obtain ⟨B, hB, h_step_hyp_25968⟩ := lattice κ M hfin diff_det_eq_of_matrix_lem_6
  set r := Fintype.card κ
  let σ : κ ≃ Fin r := Fintype.equivFin κ
  let C : Matrix κ κ ℝ := (M' * B).map (Rat.cast : ℚ → ℝ)
  have hCB : IsUnit (M' * B).det := by
    rw [det_mul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdet' hB)
  have hC : IsUnit C.det := by
    have h : C.det = (((M' * B).det : ℚ) : ℝ) := (RingHom.map_det (Rat.castHom ℝ) (M' * B)).symm
    rw [h]; exact isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr hCB.ne_zero)
  let L : (Fin r → ℝ) →ₗ[ℝ] (κ → ℝ) := C.mulVecLin ∘ₗ LinearMap.funLeft ℝ ℝ σ
  let N : Seminorm ℝ (Fin r → ℝ) := (normSeminorm ℝ (κ → ℝ)).comp L
  have hN : ∀ x, N x = ‖C *ᵥ (x ∘ σ)‖ := fun x => rfl
  have h_step_hyp_57466 : ∀ x, N x = 0 → x = 0 := by
    intro x hx
    rw [hN, norm_eq_zero] at hx
    have h1 : x ∘ σ = 0 := by
      have h2 := congrArg (fun v => C⁻¹ *ᵥ v) hx
      simpa [mulVec_mulVec, nonsing_inv_mul _ hC] using h2
    funext i
    simpa using congrFun h1 (σ.symm i)
  by_cases core_arithmetic_eq_lem_7230 : ∀ θ : Fin r → ℤ, θ ≠ 0 → ∃ x, N x ≤ 1 ∧ ε ≤ |∑ a, θ a * x a|
  · right
    obtain ⟨e, he, heN⟩ := transfer r N ε hε h_step_hyp_57466 core_arithmetic_eq_lem_7230
    let E : Matrix κ κ ℚ := fun a b => (e (σ b) (σ a) : ℚ)
    refine ⟨B * E, ?_, ?_, ?_⟩
    · have hE : E.det ≠ 0 := by
        have h1 : E = ((Matrix.of e).transpose.map (Int.cast : ℤ → ℚ)).submatrix σ σ := by
          ext a b; simp [E]
        have h2 : ((Matrix.of e).transpose.map (Int.cast : ℤ → ℚ)).det = (((Matrix.of e).transpose.det : ℤ) : ℚ) :=
          (RingHom.map_det (Int.castRingHom ℚ) _).symm
        rw [h1, det_submatrix_equiv_self, h2, det_transpose]
        exact_mod_cast he
      rw [det_mul]; exact mul_ne_zero hB hE
    · intro q a b
      rw [← Matrix.mul_assoc, mul_apply]
      refine padic_norm_sum_le_of_prime_lem q _ _ fun c _ => ?_
      show padicNorm q ((M q * B) a c * (e (σ b) (σ c) : ℚ)) ≤ 1
      rw [mul_comm]; exact padic_norm_le_of_prime_lem_6 q _ (h_step_hyp_25968 q a c).1
    · intro a b
      have key : (((M' * (B * E)) a b : ℚ) : ℝ) = (C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a := by
        rw [← Matrix.mul_assoc, mul_apply]
        simp [C, E, mulVec, dotProduct]
      rw [key]
      calc |(C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a|
          = ‖(C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)) a‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖C *ᵥ ((fun i => (e (σ b) i : ℝ)) ∘ σ)‖ := norm_le_pi_norm _ a
        _ = N (fun i => (e (σ b) i : ℝ)) := (hN _).symm
        _ ≤ 3 ^ r / ε := heN (σ b)
  · left
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨core_arithmetic_exists_lem_50, h_ne_zero_hyp_2022, h_step_hyp_47216⟩ := core_arithmetic_eq_lem_7230
    let t : κ → ℚ := fun c => (core_arithmetic_exists_lem_50 (σ c) : ℚ)
    have h_ne_zero_hyp_2002 : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    refine ⟨vecMul t B⁻¹, ?_, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_hyp_2022
      have ht : t = 0 := by
        have h1 := congrArg (fun v => vecMul v B) h0
        simpa [vecMul_vecMul, nonsing_inv_mul _ h_ne_zero_hyp_2002] using h1
      funext i
      have h2 := congrFun ht (σ.symm i)
      simpa [t] using h2
    · intro q a
      rw [vecMul_vecMul, ← Matrix.mul_inv_rev]
      simp only [vecMul, dotProduct]
      refine padic_norm_sum_le_of_prime_lem q _ _ fun c _ => ?_
      exact padic_norm_le_of_prime_lem_6 q _ (h_step_hyp_25968 q c a).2
    · intro a
      rw [vecMul_vecMul, ← Matrix.mul_inv_rev]
      set D := (M' * B)⁻¹ with hD
      let x : Fin r → ℝ := fun i => (D (σ.symm i) a : ℝ)
      have hx : N x ≤ 1 := by
        rw [hN]
        have h1 : C *ᵥ (x ∘ σ) = fun c => (((1 : Matrix κ κ ℚ) c a : ℚ) : ℝ) := by
          funext c
          have h2 : (M' * B) * D = 1 := mul_nonsing_inv _ hCB
          rw [← h2, mul_apply]
          simp [C, x, mulVec, dotProduct]
        rw [h1]
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun c => ?_
        rw [Real.norm_eq_abs, one_apply]
        split_ifs <;> simp
      have hsum : ∑ i, (core_arithmetic_exists_lem_50 i : ℝ) * x i = ((vecMul t D a : ℚ) : ℝ) := by
        rw [← Equiv.sum_comp σ (fun i => (core_arithmetic_exists_lem_50 i : ℝ) * x i)]
        simp [t, x, vecMul, dotProduct]
      rw [← hsum]
      exact (h_step_hyp_47216 x hx).le

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
