import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart5

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville

theorem log_le_lem_54 (x : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef x := by
  unfold Arithmetic2.artinGaloisDef
  exact Real.log_nonneg (le_max_left _ _)

theorem core_arithmetic_eq_lem_2314 : IsCoreArithmeticLePred52 := by
  intro T Q J q y e h_le_hyp_2188 matrix_eq_zero_lem_168 hV r hr f hf
  have h := (hV.norm_lt_of_prime_lem r hr).1 f hf
  have ht := (h_le_hyp_2188.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := log_le_lem_54 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 matrix_eq_zero_lem_168.le, ?_⟩
  rw [div_le_one matrix_eq_zero_lem_168]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ matrix_eq_zero_lem_168.le
    linarith
  linarith [h.2.2]

theorem core_arithmetic_eq_zero_lem_482 : IsPrimeLePred46 := by
  intro q J hq matrix_eq_zero_lem_168 hle
  by_contra coeff_ne_zero_of_val_lem
  have h0 : J = 0 := le_antisymm (not_lt.mp coeff_ne_zero_of_val_lem) matrix_eq_zero_lem_168
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem abs_le_lem_1204 : CoreArithmeticStruct434 := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end Arithmetic2.E.CoreArithmeticNs2322
