import Proofs.CoreArithmetic.MatrixLinearNs768WittSubspaceNs958
import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322

namespace Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.E Arithmetic2.V.EffectiveForm

def linearRecurrenceDef_166 : ℕ → ℕ := jump^[9] fun b => ack (4 * b + 21) (b + 5)

theorem computable_eq_lem_470 (h : IsComputableEqPred2) : Computable linearRecurrenceDef_166 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (jump^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact all 9

theorem core_arithmetic_le_lem_2058 (b : ℕ) : tac_step_30 (jump^[4] (jump^[4] (baseBound constantZero blockSize))) b ≤ ack (4 * b + 21) (b + 5) := by
  rw [tac_step_30, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  refine ((abs_le_lem_224 combinatorics_graph_le_lem_394 _ b).trans (abs_le_lem_322 _ 5 b)).trans (ack_le_ack ?_ ?_) <;> omega

theorem core_arithmetic_prop_lem_500 (k : CoreArithmeticStruct526) (s : CoreArithmeticStruct78) (t : CoreArithmeticStruct94) (base : CoreArithmeticNs2410) (core_arithmetic_eq_lem_13418 : IsCoreArithmeticEqPred1730)
    (abelian_heights_prop_lem_146 : IsCardLePred14 constantZero) (pass : IsCardLePred122 blockSize) : IsCoreArithmeticEqPred762 linearRecurrenceDef_166 := by
  obtain ⟨h₀, hc⟩ := base constantZero blockSize abelian_heights_prop_lem_146 pass
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  have hA := core_arithmetic_le_lem_2058
  have mono : Monotone fun b => ack (4 * b + 21) (b + 5) := fun _ _ h => ack_le_ack (by omega) (by omega)
  rw [linearRecurrenceDef_166, nine]
  generalize baseBound constantZero blockSize = G at h₀ hc hA
  have core_arithmetic_prop_lem_1676 : CoreArithmeticNs3494 (jump^[4] G) WittSubspaceNs958 := fun _ h => core_arithmetic_eq_lem_13418 _ _ ⟨h₀, h⟩ hc
  have loc := core_arithmetic_prop_lem_3522 k s (h₀.abs_le_lem_2052 4) (core_arithmetic_eq_lem_1850 core_arithmetic_prop_lem_1676)
  have h₈ := (h₀.abs_le_lem_2052 4).abs_le_lem_2052 4
  obtain ⟨hC, hle, -⟩ := t.tac_step_30 s.mono _ h₈
  have good : CoreArithmeticNs3170 fun b => ack (4 * b + 21) (b + 5) := ⟨mono, fun b => (hC.2 b).trans (hA b)⟩
  have free := core_arithmetic_eq_lem_8364 k s t h₈ loc _ hA
  replace loc : CoreArithmeticNs3494 (fun b => ack (4 * b + 21) (b + 5)) Local2 :=
    fun _ h => loc _ fun b => ((hle b).trans (hA b)).trans (h b)
  exact matrix_linear_prop_lem_2180 k t ((good.abs_le_lem_2052 _).abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 (good.abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 good loc _) _)
    (core_arithmetic_prop_lem_3270 k s t (good.abs_le_lem_2052 _) (core_arithmetic_eq_lem_15268 good loc _) (core_arithmetic_prop_lem_2096 k s t good loc free))

end Arithmetic2.V.MatrixLinearNs768
