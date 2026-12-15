module
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmeticLe

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406

theorem core_arithmetic_eq_zero_lem_716 (γ e : ℝ) (N : ℕ) : card_exists_lem_2 γ e (N + 1) = matrixLinearDef_20 γ e (card_exists_lem_2 γ e N) :=
  Function.iterate_succ_apply' (matrixLinearDef_20 γ e) N 0

theorem core_arithmetic_eq_zero_lem_488 (γ e : ℝ) : card_exists_lem_2 γ e 0 = 0 := rfl

theorem mono_abs_le_lem_28 (γ e : ℝ) (N : ℕ) : 0 ≤ card_exists_lem_2 γ e N := by
  cases N with
  | zero => rw [core_arithmetic_eq_zero_lem_488]
  | succ N => rw [core_arithmetic_eq_zero_lem_716]; exact polynomial_rings_le_lem_10 _ _ _

theorem abs_eq_zero_of_mono_lem (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => card_exists_lem_2 γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [core_arithmetic_eq_zero_lem_488, core_arithmetic_eq_zero_lem_488]
  | succ N ih => rw [core_arithmetic_eq_zero_lem_716, core_arithmetic_eq_zero_lem_716]; exact core_arithmetic_le_lem_100 h ih

theorem core_arithmetic_eq_zero_lem_310 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : card_exists_lem_2 γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [core_arithmetic_eq_zero_lem_716, ih]
    funext i
    simp only [matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, IsCoreArithmeticIffPred82, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem abs_le_lem_1796 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : card_exists_lem_2 (τ * γ) (τ * e) N = τ • card_exists_lem_2 γ e N := by
  induction N with
  | zero => rw [core_arithmetic_eq_zero_lem_488, core_arithmetic_eq_zero_lem_488, smul_zero]
  | succ N ih => rw [core_arithmetic_eq_zero_lem_716, core_arithmetic_eq_zero_lem_716, ih, core_arithmetic_eq_lem_10344 hτ]

theorem core_arithmetic_le_lem_5970 (γ e : ℝ) (N i : ℕ) :
    0 ≤ card_exists_lem_2 γ e N i - card_exists_lem_2 γ e N (i + 1) ∧ card_exists_lem_2 γ e N i - card_exists_lem_2 γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [core_arithmetic_eq_zero_lem_488]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [core_arithmetic_eq_zero_lem_716]; exact core_arithmetic_le_lem_4422 ih i

theorem cont_eq_lem_284 (γ e : ℝ) (N : ℕ) : Antitone (card_exists_lem_2 γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(core_arithmetic_le_lem_5970 γ e N i).1]

theorem abs_eq_of_cont_lem (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => card_exists_lem_2 γ e N i := by
  induction N generalizing i with
  | zero => simp only [core_arithmetic_eq_zero_lem_488, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [core_arithmetic_eq_zero_lem_716, matrixLinearDef_20, convexMeasureDef_308, convexMeasureDef_146, IsCoreArithmeticIffPred82]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end AnalyticZeroFree.WittSubspaceNs8
