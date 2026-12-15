import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmeticLe
import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2256CoreArithmetic1314
import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256

open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.PolynomialRingsNs1904 Arithmetic2.AbelianHeights.CoreArithmeticNs58 Arithmetic2.V.EffectiveForm Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232 CoreArithmeticNs2522
open Arithmetic2.ArtinGaloisNs1256 (matrixLinearDef_1368 core_arithmetic_le_lem_1762)

variable {m m' c b x : ℕ}

theorem abs_le_lem_1840 (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem core_arithmetic_le_lem_4616 (hm : 4 ≤ m) : CoreArithmeticNs3170 (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (core_arithmetic_le_lem_1762 b).trans (abs_le_lem_1840 hm 5 b)⟩

theorem core_arithmetic_le_lem_6598 (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := core_arithmetic_le_lem_4616 hm
  hx.trans ((h.core_arithmetic_le_lem_3712 (h.up (hc.trans (h.core_arithmetic_le_lem_134 b)) (by omega))).trans
    (combinatorics_graph_le_lem_828 hm (fun _ => le_rfl) b))

theorem witt_subspace_le_lem_258 (k : ℕ) : E.constantZero k ≤ (ack 5)^[5] k := by
  have h := core_arithmetic_le_lem_4616 (le_refl 4)
  have small : E.CoreArithmeticNs3956.Below 0 (k + 20) 0 k :=
    E.CoreArithmeticNs3956.core_arithmetic_le_lem_2822 (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.constantZero k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.CoreArithmeticNs3956.core_arithmetic_eq_lem_11924 (by omega) small) (abs_le_lem_2360 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 k) (sum_le_lem_896 h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine core_arithmetic_le_lem_6598 le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact combinatorics_graph_eq_lem_408 h h₃ h₂

theorem core_arithmetic_le_lem_2278 (t : ℕ) : matrixLinearDef_1368 t ≤ (ack 10)^[5] t := abs_le_lem_224 core_arithmetic_le_lem_1762 6 t

theorem core_arithmetic_le_lem_1086 (t : ℕ) : sumDef_410 (sumDef_392 IsLogAbsLePred) t ≤ (ack 14)^[5] t := by
  have h := core_arithmetic_le_lem_4616 (show 4 ≤ 10 by omega)
  have base : ∀ b, matrixLinearDef_1368 b + ∑ j ∈ Finset.range (b + 1), sumDef_392 IsLogAbsLePred j ≤ (ack 11)^[5] b :=
    fun b => core_arithmetic_le_lem_6598 (by omega) (h.log_le_lem_14 (h.up (i := 1) (core_arithmetic_le_lem_2278 b) (by omega))
      (log_card_sum_le_lem_2 h (n := 2 + 1) 4992 (h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 b) (sum_le_lem_896 h (by omega) le_rfl)) fun _ hi =>
        core_arithmetic_le_lem_4828 h (fun _ _ _ hx hy => h.up (core_arithmetic_le_lem_396 h hx hy) (by omega)) hi)) (by omega)
  have h₁ := combinatorics_graph_le_lem_828 (by omega) base
  have h₂ := combinatorics_graph_le_lem_828 (by omega) h₁
  have h₃ := combinatorics_graph_le_lem_828 (by omega) h₂ t
  rwa [sumDef_410, Function.iterate_succ_apply' jump, Function.iterate_succ_apply' jump, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : CoreArithmeticNs3170 H)
include h

theorem core_arithmetic_le_lem_4732 (hS : IsCombinatoricsGraphLePred48 H b 4 S) (hB : IsCombinatoricsGraphLePred48 H b 1 E.constantZero) (hG : IsCombinatoricsGraphLePred48 H b 1 G) (hG₁ : IsCombinatoricsGraphLePred48 H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    coreArithmeticDef_2018 S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold coreArithmeticDef_2018
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply core_arithmetic_le_lem_3720 h | apply core_arithmetic_le_lem_2004 h
    | apply core_arithmetic_le_lem_3012 h | apply core_arithmetic_le_lem_6532 h | apply core_arithmetic_le_lem_950 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem abs_le_lem_1754 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : coreArithmeticDef_248 x y ≤ H^[n + 604] b := by
  unfold coreArithmeticDef_248 coreArithmeticDef_2498
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega)
    | apply core_arithmetic_le_lem_2806 h | apply core_arithmetic_le_lem_5006 h | apply core_arithmetic_le_lem_1782 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

end

theorem core_arithmetic_le_lem_6366 (g n : ℕ) : coreArithmeticDef_248 g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (core_arithmetic_le_lem_6598 le_rfl (abs_le_lem_1754 (core_arithmetic_le_lem_4616 le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (abs_le_lem_322 5 5 _)

theorem core_arithmetic_le_lem_4932 (g n M d : ℕ) : coreArithmeticDef_300 g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := core_arithmetic_le_lem_4616 (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (core_arithmetic_le_lem_6598 (by omega) (core_arithmetic_le_lem_4732 h (fun _ _ hx => ?_)
    (combinatorics_graph_eq_lem_408 h fun t => (witt_subspace_le_lem_258 t).trans (abs_le_lem_1840 (by omega) 5 t))
    (combinatorics_graph_eq_lem_408 h fun t => (core_arithmetic_le_lem_2278 t).trans (abs_le_lem_1840 (by omega) 5 t))
    (combinatorics_graph_eq_lem_408 h fun t => (combinatorics_graph_le_lem_828 (m := 11) (by omega) (combinatorics_graph_le_lem_828 (by omega) core_arithmetic_le_lem_2278) t).trans
      (abs_le_lem_1840 (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (abs_le_lem_322 15 5 _)
  exact h.tensor_liouville_le_lem_8 (sum_le_lem_896 h (by omega) (by omega)) (h.up (combinatorics_graph_eq_lem_408 h core_arithmetic_le_lem_1086 hx) (by omega))

theorem computable_eq_lem_556 : Computable₂ coreArithmeticDef_248 :=
  computable_prop_lem_90 computable_eq_lem_602 (.const 4) computable_eq_lem_910

theorem core_arithmetic_eq_lem_2126 : IsLogHeightDiscrFinrankLePred2 coreArithmeticDef_248 fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(core_arithmetic_eq_lem_22082 g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((core_arithmetic_eq_lem_22082 g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (core_arithmetic_le_lem_4932 g n M d)))⟩

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256
