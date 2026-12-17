import Proofs.Computability.PrimeComputable

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249

theorem aux_le_lem_351 (x : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 x := by
  unfold aux_sym_5167.aux_sym_17
  exact Real.log_nonneg (le_max_left _ _)

theorem aux_lem_3146 : auxDef_1956 := by
  intro T Q J q y e h_step_8023 aux_sym_5952 hV r hr f hf
  have h := (hV.aux_sym_734 r hr).1 f hf
  have ht := (h_step_8023.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := aux_le_lem_351 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 aux_sym_5952.le, ?_⟩
  rw [div_le_one aux_sym_5952]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ aux_sym_5952.le
    linarith
  linarith [h.2.2]

theorem aux_lem_14919 : primeDef_60 := by
  intro q J hq aux_sym_5952 hle
  by_contra aux_sym_8036
  have h0 : J = 0 := le_antisymm (not_lt.mp aux_sym_8036) aux_sym_5952
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem aux_lem_16589 : listSumDef_11 := by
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

end aux_sym_5167.E.AuxNs3967
