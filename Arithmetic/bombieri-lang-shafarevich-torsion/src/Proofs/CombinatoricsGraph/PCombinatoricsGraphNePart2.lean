import Proofs.CombinatoricsGraph.CoreArithmeticNs1418Const
import Proofs.CoreArithmetic.PSumEq34

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.P
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.CoreArithmeticNs4000
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)
variable {g : ℕ}

theorem combinatorics_graph_ne_zero_of_sum_lem_6 {Λ : ℕ} (hΛ : 0 < Λ) {m : ℤ} (h : ¬ (Λ : ℤ) ∣ m) : ∑ b : Fin Λ, ex (m * ((b : ℕ) / Λ)) = 0 := by
  have h_eq_hyp_7516 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.ne'
  have tensorPower : ∀ b : ℕ, ex (m * (b / Λ)) = ex (m / Λ) ^ b := fun b => by
    rw [ex, ex, ← exp_nat_mul]; congr 1; ring
  have ne : ex (m / Λ) ≠ 1 := fun e => by
    obtain ⟨n, hn⟩ := complex_analytic_eq_lem_138 e
    rw [div_eq_iff h_eq_hyp_7516] at hn
    exact h ⟨n, by rw [mul_comm]; exact_mod_cast hn⟩
  simp only [tensorPower]
  rw [Fin.sum_univ_eq_sum_range (fun b => ex (m / Λ) ^ b), geom_sum_eq ne, ← tensorPower, div_self h_eq_hyp_7516, mul_one, artin_galois_ne_zero_lem_124, sub_self, zero_div]

theorem matrix_linear_mem_lem_244 (core_arithmetic_iff_lem_726 : IsConvexLtPred) : IsSumExistsPred40 := by
  rintro g _ k c hM ⟨Λ, rfl⟩
  have hΛ : 0 < Λ := by omega
  have h_eq_hyp_7516 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hΛ.ne'
  let D : (Fin g → Fin Λ) → MatrixLinearNs1568 g (2 * Λ) := fun β => Sum.elim
    (fun j => ⟨c (.inl j) % 2 + 2 * β j, by have := (β j).2; omega⟩) fun j => ⟨c (.inr j) % 2, by omega⟩
  let a : Fin g → ℝ := fun j => -((c (.inr j) % 2 : ℕ) : ℝ) / (2 * Λ : ℕ)
  let b : Fin g → ℝ := fun j => ((c (.inl j) % 2 : ℕ) : ℝ) / (2 * Λ : ℕ)
  let w : (Fin g → Fin Λ) → MatrixLinearNs774 g := fun β j => 2 * Real.pi * I * ((β j : ℕ) / Λ)
  let y : (Fin g → Fin Λ) → ℂ := fun β => complexAnalyticDef_58 (w β) (fun j => -(a j + k j)) / Λ ^ g
  have hT : ∀ β, ∃ p, ∀ F v, sumDef_210 (2 * Λ) (D β) F v = ex p * matrix_linear_le_lem_2338 1 a b (fun u => F u * complexAnalyticDef_58 (w β) u) v := fun β =>
    ⟨_, fun F v => congrArg _ (tsum_congr fun n => by
      change F (fun j => a j + (1 : ℕ) * n j) * ex ((fun j => (a j : ℂ) + (1 : ℕ) * n j) ⬝ᵥ sym v *ᵥ (fun j => a j + (1 : ℕ) * n j) / 2 +
        (fun j => (a j : ℂ) + (1 : ℕ) * n j) ⬝ᵥ fun j => ((((c (.inl j) % 2 + 2 * β j : ℕ) : ℝ) / (2 * Λ : ℕ) : ℝ) : ℂ)) = _
      dsimp only
      generalize (fun j => (a j : ℂ) + (1 : ℕ) * n j) = u
      rw [mul_assoc, complexAnalyticDef_58, ex, ex, ← exp_add]
      congr 2
      generalize u ⬝ᵥ sym v *ᵥ u = q
      simp only [dotProduct, mul_add, Finset.mul_sum]
      rw [add_left_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w, b]
      generalize c (.inl j) % 2 = δ
      push_cast; field_simp; ring)⟩
  choose p hp using hT
  obtain ⟨z, z₁, z₂⟩ := sum_eq_lem_34 D fun β => y β * ex (-p β)
  refine ⟨z, fun d hd => ?_, fun F hF v core_arithmetic_eq_lem_15176 => ?_⟩
  · obtain ⟨β, rfl⟩ := z₁ d hd
    rintro (j | j) <;> simp [D]
  rw [z₂, Finset.sum_congr rfl fun β _ => by rw [hp, mul_assoc, ← mul_assoc (ex _), ← artin_galois_eq_lem_10166, neg_add_cancel, torus_fourier_ne_zero_lem, one_mul],
    ← CombinatoricsGraphNs120.core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 ((core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.1 1 a b one_pos) core_arithmetic_eq_lem_15176 Finset.univ y fun β => combinatorics_graph_eq_lem_4396 core_arithmetic_iff_lem_726 hF (combinatorics_graph_eq_lem_3748 core_arithmetic_iff_lem_726 _)]
  have ch : ∀ (n : Fin g → ℤ) (f : ℂ), ∑ β, y β * (f * complexAnalyticDef_58 (w β) fun j => a j + (1 : ℕ) * n j) =
      f * ((∏ j, ∑ β : Fin Λ, ex ((n j - k j : ℤ) * ((β : ℕ) / Λ))) / Λ ^ g) := fun n f => by
    rw [Fintype.prod_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, complexAnalyticDef_58, ex, ← exp_sum]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add, ← add_dotProduct]
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, Pi.add_apply]
    push_cast; ring
  have inj : Function.Injective fun (n : Fin g → ℤ) j => k j + Λ * n j := fun n n' h => funext fun j =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hΛ.ne') (add_left_cancel (congrFun h j))
  simp only [CoreArithmeticNs1748, matrix_linear_le_lem_2338, ch]
  refine Eq.trans ?_ (inj.tsum_eq fun n hn => ?_)
  · refine tsum_congr fun n => ?_
    beta_reduce
    have e : (fun j => ((k j - (c (.inr j) % 2 : ℕ) / (2 * Λ : ℕ) : ℝ) : ℂ) + (2 * Λ / 2 : ℕ) * n j) =
        fun j => (a j : ℂ) + (1 : ℕ) * (k j + Λ * n j : ℤ) := funext fun j => by
      rw [Nat.mul_div_cancel_left _ two_pos]
      simp only [a]
      generalize c (.inr j) % 2 = δ
      push_cast; ring
    have one : ∀ j (β : Fin Λ), ex ((k j + Λ * n j - k j : ℤ) * ((β : ℕ) / Λ)) = 1 := fun j β =>
      (complex_analytic_exists_lem_2 (b := 0) (n j * (β : ℕ)) (by push_cast; field_simp; ring)).trans torus_fourier_ne_zero_lem
    simp only [e, one, Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self (pow_ne_zero g h_eq_hyp_7516), b]
  · by_contra h
    obtain ⟨j, hj⟩ : ∃ j, ¬ (Λ : ℤ) ∣ n j - k j := by
      by_contra! H
      choose m hm using H
      exact h ⟨m, funext fun j => by have := hm j; simp only; omega⟩
    refine hn (mul_eq_zero_of_left (mul_eq_zero_of_right _ (div_eq_zero_iff.2 (Or.inl ?_))) _)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (combinatorics_graph_ne_zero_of_sum_lem_6 hΛ hj)

end CoreArithmeticNs1418.P
