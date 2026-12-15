module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.MatrixLinear.IntegralMatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private lemma abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := core_arithmetic_eq_lem_4820 G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have h_step_hyp_62540 : n + n ≤ G^[1] n := (h_step_hyp_16020 0 n n n h0 h0).1
  have h_step_hyp_59336 : 2 ^ n ≤ G^[1] n := (h_step_hyp_16020 0 n n n h0 h0).2.2.2.1
  have h_step_hyp_34306 : 2 ^ n * n ≤ G^[2] n := (h_step_hyp_16020 1 n _ _ h_step_hyp_59336 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (h_step_hyp_16020 2 n _ _ h_step_hyp_34306 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (h_step_hyp_16020 1 n _ _ h_step_hyp_62540 h_step_hyp_62540).2.2.2.2.1
  have h_step_hyp_50878 : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (h_step_hyp_16020 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (h_step_hyp_16020 1 n _ _ h1 h_step_hyp_62540).2.2.1
  have h_step_hyp_2706 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (h_step_hyp_16020 4 n _ _ h_step_hyp_50878 (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have h_step_hyp_21606 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (h_step_hyp_16020 5 n _ _ h_step_hyp_2706 (h_step_hyp_62540.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := h_step_hyp_21606
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem core_arithmetic_exists_lem_326 : IsWittSubspaceEqPred1208 := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact deriv_coprime_le_of_coeff_lem m (by omega) _ (abelian_heights_le_lem_6 hGG' m (by omega)) φ H hsq hH

end Corollaries.Integral
