import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmetic710
import Proofs.CoreArithmetic.CoreArithmeticNs2256AbsLe1840
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart5
import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogEq
import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
import Proofs.WittSubspace.CoreArithmeticNs3310InfPlaceFin
import Proofs.PolynomialRings.CoreArithmeticNs3310MvpolyPoly456
import Proofs.AbelianHeights.TensorLiouvilleTellNsMvpolyPolySupp
import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmetic2204
import Proofs.PolynomialRings.CoreArithmeticNs1848ConvexMeasureLe

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.MatrixLinearNs2836 Arithmetic2.AbelianHeights.PolynomialRingsNs1904 Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256 CoreArithmeticNs2522

theorem core_arithmetic_le_lem_6142 {e e' : ℕ → ℕ} (h : IsMvpolyPolyInfPlaceLePred e e) (le : ∀ g, e g ≤ e' g) : IsMvpolyPolyInfPlaceLePred e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem core_arithmetic_le_lem_6160 {K : ℕ → ℕ} (h : CoreArithmeticNs3170 K) (g : ℕ) : V.SharpForm.wittSubspaceDef_714 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.tensor_liouville_le_lem_8 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.core_arithmetic_le_lem_134 g))
    (by omega)) (h.artin_galois_le_of_nat_deg_lem (h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 g) (sum_le_lem_896 h (by omega) le_rfl))
      (sum_le_lem_896 h (by omega) (by omega)))
  h.up (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_770 a))))) (by omega)

theorem core_arithmetic_eq_lem_2360 {K : ℕ → ℕ} (h : CoreArithmeticNs3170 K) : CoreArithmeticNs3494 (jump K) IsCoreArithmeticEqPred366 := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.core_arithmetic_le_lem_572 i fun _ => le_rfl
  Variants.PolynomialRingsNs966.CoreArithmeticNs1848.core_arithmetic_eq_lem_5430 Variants.PolynomialRingsNs966.CoreArithmeticNs1848.abs_eq_lem_732 V.PolynomialRingsNs106.witt_subspace_eq_lem_1648 _ _
    (h.core_arithmetic_le_lem_572 2 fun b => (h.core_arithmetic_le_lem_926 (by norm_num) b).trans (hG b))
    (TensorLiouvilleTellNs.abelian_heights_le_lem_824 _ _ (L 1) (finrank_lt_lem_22 _ _ (L 0)) (core_arithmetic_le_lem_6142 V.SharpForm.core_arithmetic_eq_lem_7970.1 (core_arithmetic_le_lem_6160 h)))
    (CoreArithmeticNs3310.witt_subspace_eq_lem_1618 _ _ (L 1)) (CoreArithmeticNs3310.polynomial_rings_eq_lem_416 _ _ (L 1))

theorem norm_le_of_sum_lem_22 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := core_arithmetic_le_lem_4616 hm
  core_arithmetic_le_lem_6598 hm (combinatorics_graph_eq_lem_408 h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.log_le_lem_14 (h.core_arithmetic_le_lem_262 2 t) (sum_le_lem_896 h (by omega) le_rfl))) (by omega)

theorem core_arithmetic_eq_lem_19794 : WittSubspaceWeightNs2 (ack 13)^[5] := by
  have h := core_arithmetic_le_lem_4616 (show 4 ≤ 12 by omega)
  have sumDef_256 : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → IsCombinatoricsGraphLePred48 (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (combinatorics_graph_eq_lem_408 h (fun t => (hF t).trans (abs_le_lem_1840 hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨core_arithmetic_le_lem_4616 (by omega), fun G hG => core_arithmetic_eq_lem_2360 h G fun b =>
    (combinatorics_graph_le_lem_828 (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (core_arithmetic_le_lem_2278 b).trans (abs_le_lem_1840 (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact core_arithmetic_le_lem_6598 (by omega) (core_arithmetic_le_lem_950 h (sumDef_256 _ (by omega) witt_subspace_le_lem_258)
      (sumDef_256 _ (by omega) core_arithmetic_le_lem_2278)
      (sumDef_256 _ (by omega) (combinatorics_graph_le_lem_828 (m := 11) (by omega) (combinatorics_graph_le_lem_828 (by omega) core_arithmetic_le_lem_2278)))
      (sumDef_256 _ (by omega) core_arithmetic_le_lem_2278) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact core_arithmetic_le_lem_6598 (by omega) (core_arithmetic_le_lem_2004 h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.log_le_lem_14 (h.up (le (by omega)) (by omega)) (sum_le_lem_896 h (by omega) le_rfl))) (by omega)
  · exact core_arithmetic_le_lem_6598 (by omega) (core_arithmetic_le_lem_4828 h (fun _ _ _ hx hy => h.up (core_arithmetic_le_lem_396 h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem core_arithmetic_le_lem_956 {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    jump^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact combinatorics_graph_le_lem_828 (m := m + i) (by omega) ih b

theorem core_arithmetic_eq_lem_6210 (S : MatrixLinearNs2836.WittSubspaceNs1034) {M₃ : ℕ → ℕ → ℕ}
    (hA : IsWittSubspaceEqPred2 M₃) : IsLogHeightDiscrFinrankLePred (coreArithmeticDef_806 M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := core_arithmetic_eq_lem_1610 core_arithmetic_eq_lem_19794 S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (core_arithmetic_le_lem_956 (m := 16) (by omega) (core_arithmetic_le_lem_956 (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (abs_le_lem_322 22 5 _)

theorem core_arithmetic_le_lem_1394 {H : ℕ → ℕ} (h : CoreArithmeticNs3170 H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    coreArithmeticDef_806 M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.abelian_heights_le_lem_2 (h.log_le_lem_14 hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (sum_le_lem_896 h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold coreArithmeticDef_806 MatrixLinearNs2836.coreArithmeticDef_2498 wittSubspaceDef_444 matrix_linear_le_lem_536
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply m
    | apply core_arithmetic_le_lem_5006 h | apply core_arithmetic_le_lem_1782 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_234 {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    coreArithmeticDef_806 M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (core_arithmetic_le_lem_6598 (m := 7) (by omega) (core_arithmetic_le_lem_1394 (core_arithmetic_le_lem_4616 (by omega))
    (fun g n => (hM g n).trans (norm_le_of_sum_lem_22 (m := 6) (by omega) _)) g n) (by omega)).trans (abs_le_lem_322 8 5 _)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
