module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix UpperHalfPlane

namespace CoreArithmeticNs4018

private lemma abs_le_lem_1294 {v : Fin 3 → ℤ} (core_arithmetic_eq_lem_15176 : v ⬝ᵥ v ≤ 38) (i : Fin 3) : |v i| ≤ 6 := by
  simp only [dotProduct, Fin.sum_univ_three] at core_arithmetic_eq_lem_15176
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_self_nonneg (v 1)
  have h2 := mul_self_nonneg (v 2)
  have hi : v i * v i ≤ 38 := by fin_cases i <;> simp <;> nlinarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma core_arithmetic_eq_of_zmod_lem_38 {p : ℕ} (hp : 20 ≤ p) {v w : Fin 3 → ℤ} (core_arithmetic_eq_lem_15176 : v ⬝ᵥ v ≤ 38)
    (hw : w ⬝ᵥ w ≤ 38) (h : (fun i => (v i : ZMod p)) = fun i => (w i : ZMod p)) : v = w := by
  funext i
  have hd : (p : ℤ) ∣ w i - v i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h i)
  have h_eq_hyp_7176 := abs_le_lem_1294 core_arithmetic_eq_lem_15176 i
  have hwi := abs_le_lem_1294 hw i
  have hlt : |w i - v i| < p := by
    have : (20 : ℤ) ≤ p := by exact_mod_cast hp
    rw [abs_lt] at *; rw [abs_le] at h_eq_hyp_7176 hwi; constructor <;> linarith
  linarith [Int.eq_zero_of_abs_lt_dvd hd hlt]

private lemma polynomial_rings_exists_lem_4 (h : IsHasSumPrimeNormExistsPred) {p n : ℕ} [Fact p.Prime]
    {κ : (Fin 3 → ℤ) → ℤ} (hp : 20 ≤ p) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    (hκ : IsCoprimeSumExistsPred2 n κ) (v₀ : Fin 3 → ℤ) (core_arithmetic_eq_lem_15176 : v₀ ⬝ᵥ v₀ = 2 * n) (core_arithmetic_eq_lem_23628 : (6 : ℤ) ∣ ∑ i, v₀ i) :
    ∃ (x : Fin 3 → ZMod p) (τ : ℍ), matrixDef_484 κ τ x ≠ 0 := by
  have h_le_hyp_14880 : (2 * n : ℤ) ≤ 38 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨b, hb, polynomial_rings_eq_lem_496⟩ := h p n κ hp hn hκ (fun i => (v₀ i : ZMod p))
  have h_ne_zero_hyp_44 : b 0 = κ v₀ := by
    rw [polynomial_rings_eq_lem_496, finsum_eq_single _ v₀]
    · rw [finsum_eq_if, ite_eq_left ⟨core_arithmetic_eq_lem_15176, rfl⟩]
    · intro w hw
      rw [finsum_eq_if, ite_eq_right]
      rintro ⟨core_arithmetic_exists_lem_718, hwx⟩
      exact hw (core_arithmetic_eq_of_zmod_lem_38 hp (core_arithmetic_exists_lem_718 ▸ h_le_hyp_14880) (core_arithmetic_eq_lem_15176 ▸ h_le_hyp_14880) hwx)
  have h_le_hyp_5262 : κ v₀ ≠ 0 := by
    intro h0
    have := hκ.1 v₀
    rw [ite_eq_left ⟨core_arithmetic_eq_lem_23628, by rw [core_arithmetic_eq_lem_15176]⟩, h0] at this
    norm_num at this
  refine ⟨fun i => (v₀ i : ZMod p), ?_⟩
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsum : ∀ τ : ℍ, HasSum (fun m => (b m : ℂ) • Function.Periodic.qParam p τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) := by
    intro τ
    simpa [smul_eq_mul, core_arithmetic_eq_lem_7230 τ] using (hb τ).2
  have ht := tendsto_atImInfty_of_hasSum_qExpansion hpos hsum
  have h_step_hyp_49946 : ((b 0 : ℤ) : ℂ) = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact h_le_hyp_5262 (by rw [← h_ne_zero_hyp_44]; exact_mod_cast h_step_hyp_49946)

end CoreArithmeticNs4018

open CoreArithmeticNs4018 in
theorem abs_eq_lem_1220 (h : IsHasSumPrimeNormExistsPred) : IsMatrixNeZeroPred6 := by
  intro p n _ κ hp hn hκ
  rcases hn with rfl | rfl | rfl | rfl
  · exact polynomial_rings_exists_lem_4 h hp (by norm_num) hκ ![1, -1, 0] (by decide) (by decide)
  · exact polynomial_rings_exists_lem_4 h hp (by norm_num) hκ ![3, 2, 1] (by decide) (by decide)
  · exact polynomial_rings_exists_lem_4 h hp (by norm_num) hκ ![4, -3, -1] (by decide) (by decide)
  · exact polynomial_rings_exists_lem_4 h hp (by norm_num) hκ ![6, 1, -1] (by decide) (by decide)

end Arithmetic2.Variants.MatrixLinearNs12
