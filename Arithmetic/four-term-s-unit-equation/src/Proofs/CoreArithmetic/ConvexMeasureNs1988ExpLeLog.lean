import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.ConvexMeasureNs1988
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem exp_le_of_log_prime_lem (n : ℕ) {artinGaloisDef_1300 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ artinGaloisDef_1300) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * artinGaloisDef_1300) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp artinGaloisDef_1300 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp artinGaloisDef_1300 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * artinGaloisDef_1300) := by rw [← Real.exp_nat_mul]

theorem core_arithmetic_eq_lem_13412 : IsCoreArithmeticEqPred1226 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_13192, h_step_hyp_10822, -, -, -, -, -, -, -, -, -, h_step_hyp_34918, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold ConvexMeasureNs1988
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := h_step_hyp_13192 Z z π hC _ hq
  obtain ⟨E, hE⟩ := h_step_hyp_10822 ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, h_step_hyp_34918 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact exp_le_of_log_prime_lem n P (S.hP P hP).2

theorem core_arithmetic_eq_lem_18360 : IsCoreArithmeticEqPred2176 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_le_hyp_6800, h_mem_hyp_444, -, -, -, -, h_eq_hyp_3928, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold ConvexMeasureNs1988 at hF ⊢
  refine h_le_hyp_6800 S _ _ _ _ (h_mem_hyp_444 S _ _ _ _ hF (h_eq_hyp_3928 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, h_step_hyp_1214 _ Z E p α γ β χ hE hαγ hu⟩

theorem core_arithmetic_eq_lem_2680 : IsCoreArithmeticEqPred772 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_46282, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_le_hyp_6800, h_mem_hyp_444, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold ConvexMeasureNs1988 at hF ⊢
  refine h_le_hyp_6800 S _ _ _ _ (h_mem_hyp_444 S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, h_step_hyp_46282 _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.ConvexMeasureNs1988
