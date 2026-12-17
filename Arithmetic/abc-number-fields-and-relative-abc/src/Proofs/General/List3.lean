import Proofs.Prime.PrimeMod16

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249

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
