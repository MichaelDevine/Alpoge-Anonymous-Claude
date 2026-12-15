import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

namespace MatrixLinearNs790

open Matrix Complex

private lemma core_arithmetic_eq_lem_20458 {ι : Type} (N m : ℕ) (hm : 0 < m) (a : ι → ℤ) :
    matrix_linear_exists_lem (N * m) ((m : ℤ) • a) = matrix_linear_exists_lem N a := by
  funext i
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [matrix_linear_exists_lem, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_comm (m : ℝ), mul_div_mul_right _ _ hm']

private lemma core_arithmetic_eq_of_matrix_lem_206 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (N : ℕ) (hN : 0 < N) (a b : ι → ℤ) :
    artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2 = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / ((2 * N ^ 2 : ℕ) : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [artinGaloisDef_26, matrix_linear_exists_lem, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private lemma core_arithmetic_iff_lem_586 (n : ℕ) (hn : 0 < n) (k : ℤ) :
    complexAnalyticDef_42 ((k : ℝ) / (n : ℝ)) = 1 ↔ (n : ℤ) ∣ k := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold complexAnalyticDef_42
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨j, hj⟩
    push_cast at hj
    have h1 : (k : ℂ) / n = j := by
      apply mul_left_cancel₀ two_pi_I_ne_zero
      rw [hj]
      ring
    rw [div_eq_iff hn'] at h1
    exact ⟨j, by exact_mod_cast (h1.trans (mul_comm _ _))⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    push_cast
    field_simp

theorem polynomial_rings_eq_lem_1542 : CoreArithmeticNs100 := by
  intro ι _ _ E θ σ u N hN
  refine ⟨fun m hm h => ?_, fun hE hC => ?_⟩
  · obtain ⟨⟨κ, e, h1⟩, h2⟩ := h
    refine ⟨⟨κ, e, fun a => ?_⟩, fun a b => ?_⟩
    · have := h1 ((m : ℤ) • a)
      simpa only [mulVec_smul, core_arithmetic_eq_lem_20458 N m hm] using this
    · have := h2 ((m : ℤ) • a) ((m : ℤ) • b)
      simpa only [mulVec_smul, core_arithmetic_eq_lem_20458 N m hm] using this
  · obtain ⟨-, h2⟩ := hC
    set n : ℕ := 2 * N ^ 2 with hn
    have core_arithmetic_le_lem_1142 : 0 < n := by positivity
    have : NeZero n := ⟨core_arithmetic_le_lem_1142.ne'⟩
    have key : ∀ a b : ι → ℤ, (n : ℤ) ∣ (u *ᵥ a) ⬝ᵥ E *ᵥ (u *ᵥ b) → (n : ℤ) ∣ a ⬝ᵥ E *ᵥ b := by
      intro a b h
      have h3 := h2 a b
      simp only [core_arithmetic_eq_of_matrix_lem_206 E N hN] at h3
      rw [(core_arithmetic_iff_lem_586 n core_arithmetic_le_lem_1142 _).2 h, ← map_one σ] at h3
      exact (core_arithmetic_iff_lem_586 n core_arithmetic_le_lem_1142 _).1 (σ.injective h3)
    have dvd_iff : ∀ k : ℤ, (n : ℤ) ∣ k ↔ (k : ZMod n) = 0 :=
      fun k => (ZMod.intCast_zmod_eq_zero_iff_dvd k n).symm
    have lift : ∀ w : ι → ZMod n, ∃ a : ι → ℤ, (fun i => (a i : ZMod n)) = w :=
      fun w => ⟨fun i => ((w i).val : ℤ), by funext i; simp⟩
    have schemes_curves_eq_of_matrix_lem_28 : ∀ (A : Matrix ι ι ℤ) (a : ι → ℤ),
        (fun i => ((A *ᵥ a) i : ZMod n)) = A.map (Int.cast : ℤ → ZMod n) *ᵥ fun i => (a i : ZMod n) := by
      intro A a
      funext i
      simp only [mulVec, dotProduct, Matrix.map_apply]
      push_cast
      rfl
    have matrix_linear_mem_lem_2164 : ∀ a b : ι → ℤ, ((a ⬝ᵥ E *ᵥ b : ℤ) : ZMod n) =
        (fun i => (a i : ZMod n)) ⬝ᵥ E.map (Int.cast : ℤ → ZMod n) *ᵥ fun i => (b i : ZMod n) := by
      intro a b
      rw [← schemes_curves_eq_of_matrix_lem_28]
      simp only [dotProduct]
      push_cast
      rfl
    have h_le_hyp_2016 : IsUnit (E.map (Int.cast : ℤ → ZMod n)) := by
      rw [isUnit_iff_isUnit_det]
      have : (E.map (Int.cast : ℤ → ZMod n)).det = ((E.det : ℤ) : ZMod n) :=
        ((Int.castRingHom (ZMod n)).map_det E).symm
      rw [this]
      exact hE.map (Int.castRingHom (ZMod n))
    have inj : Function.Injective (u.map (Int.cast : ℤ → ZMod n)).mulVec := by
      intro x y hxy
      obtain ⟨a, ha⟩ := lift (x - y)
      have h0 : u.map (Int.cast : ℤ → ZMod n) *ᵥ (x - y) = 0 := by
        rw [mulVec_sub, hxy, sub_self]
      have hua : ∀ b : ι → ℤ, (n : ℤ) ∣ a ⬝ᵥ E *ᵥ b := fun b =>
        key a b (by rw [dvd_iff, matrix_linear_mem_lem_2164, schemes_curves_eq_of_matrix_lem_28 u a, ha, h0, zero_dotProduct])
      have core_arithmetic_eq_lem_15176 : vecMul (x - y) (E.map (Int.cast : ℤ → ZMod n)) = 0 := by
        funext i
        obtain ⟨b, hb⟩ := lift (Pi.single i 1)
        have h4 := (dvd_iff _).1 (hua b)
        rw [matrix_linear_mem_lem_2164, ha, hb, dotProduct_mulVec, dotProduct_single, mul_one] at h4
        exact h4
      exact sub_eq_zero.1 (vecMul_injective_of_isUnit h_le_hyp_2016 (by simp only [core_arithmetic_eq_lem_15176, zero_vecMul]))
    have h_step_hyp_16730 : IsUnit (u.map (Int.cast : ℤ → ZMod n)) :=
      mulVec_surjective_iff_isUnit.1 (Finite.surjective_of_injective inj)
    rw [isUnit_iff_isUnit_det,
      show (u.map (Int.cast : ℤ → ZMod n)).det = ((u.det : ℤ) : ZMod n) from
        ((Int.castRingHom (ZMod n)).map_det u).symm,
      ZMod.coe_int_isUnit_iff_isCoprime] at h_step_hyp_16730
    have hn' : ((n : ℕ) : ℤ) = 2 * (N : ℤ) ^ 2 := by rw [hn]; push_cast; rfl
    rw [hn'] at h_step_hyp_16730
    exact h_step_hyp_16730.symm

end MatrixLinearNs790
