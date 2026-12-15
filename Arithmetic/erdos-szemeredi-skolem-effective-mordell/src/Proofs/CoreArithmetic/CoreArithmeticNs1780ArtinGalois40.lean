import Proofs.CoreArithmetic.CoreArithmeticNs1452CoreArithmeticEqPart2
import Proofs.AbelianHeights.DualMatrixSumIff

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs3868 Arithmetic2.V.EffectiveForm Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256
open Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452 CoreArithmeticNs2522
open scoped Nat

noncomputable def artinGaloisDef_40 (g n : ℕ) : ℕ :=
  8 * coreArithmeticDef_806 coreArithmeticDef_2434 (8 * g) n * (coreArithmeticDef_2684 (8 * g) * coreArithmeticDef_2684 (8 * g))

theorem witt_subspace_le_lem_176 (g n : ℕ) : 0 < artinGaloisDef_40 g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (core_arithmetic_eq_lem_24328 _ n).1) (Nat.mul_pos (core_arithmetic_eq_lem_22830 _).1 (core_arithmetic_eq_lem_22830 _).1)

theorem core_arithmetic_eq_lem_13626 : CoreArithmeticNs316 (fun g => coreArithmeticDef_2684 g * coreArithmeticDef_2684 g) fun g M => IsLogLePred84 g M :=
  (abelian_heights_eq_lem_2872 (core_arithmetic_eq_lem_13538 core_arithmetic_eq_lem_13762.matrix_linear_dvd_of_ideal_prime_lem core_arithmetic_eq_lem_13762.mvpoly_poly_exists_lem_94 core_arithmetic_eq_lem_13762.form core_arithmetic_eq_lem_972 core_arithmetic_eq_lem_19230
    (artin_galois_eq_lem_2508 core_arithmetic_eq_lem_13762.matrix_linear_dvd_of_ideal_prime_lem core_arithmetic_eq_lem_972) (schemes_curves_eq_lem_3280 core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_10388 (core_arithmetic_eq_lem_1664 core_arithmetic_eq_lem_972)))
    abelian_heights_exists_lem_4 core_arithmetic_eq_lem_23268 _ _ _ _ _ core_arithmetic_eq_lem_22830 (fun g => (core_arithmetic_eq_lem_22830 g).1) fun g M hM hd =>
      complex_analytic_eq_lem_588 g M hM ((core_arithmetic_eq_lem_22830 g).2 M hM hd).2.2.2.2.1).mono log_le_lem_298

theorem abelian_heights_le_lem_322 {H : ℕ → ℕ} (h : CoreArithmeticNs3170 H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    abelianHeightsDef_84 R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.abelian_heights_le_lem_2 (h.log_le_lem_14 hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply two hM | apply combinatorics_graph_eq_lem_408 h h₁
      | apply combinatorics_graph_eq_lem_408 h h₂ | apply combinatorics_graph_eq_lem_408 h h₃ | apply h.tensor_liouville_le_lem_8
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.log_le_lem_14 (i := 31) (h.log_le_lem_14 (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : ArtinGaloisNs2628.IsFinrankNeZeroPred (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold ArtinGaloisNs2628.IsFinrankNeZeroPred
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
      | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62
  unfold abelianHeightsDef_84 ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2
  generalize ArtinGaloisNs2628.IsFinrankNeZeroPred (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply two hN | apply two hδ
    | apply combinatorics_graph_eq_lem_408 h hC | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_3178 (g n d : ℕ) : abelianHeightsDef_84 artinGaloisDef_40 (fun t => ack 23 (t + 5)) g n d +
    IsLogLePred84 (8 * g) (artinGaloisDef_40 g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := core_arithmetic_eq_lem_18994
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (norm_le_of_sum_lem_22 (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (core_arithmetic_le_lem_6598 (m := 26) (by omega) (abelian_heights_le_lem_322 (C₁ := fun t => ack 23 (t + 5)) (core_arithmetic_le_lem_4616 (by omega))
    (fun g n => up (core_arithmetic_le_lem_234 core_arithmetic_le_lem_6824 g n) (by omega))
    (fun g M => up ((computable_le_lem_28.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (core_arithmetic_eq_lem_10350 g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) core_arithmetic_le_lem_2098 core_arithmetic_eq_lem_15916
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (core_arithmetic_eq_lem_15916 g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (abs_le_lem_322 27 5 _)

theorem core_arithmetic_eq_lem_2900 : IsMvpolyPolyMatrixExistsPred122 ∧ IsMvpolyPolyMatrixExistsPred114 ∧ IsMvpolyPolyMatrixExistsPred108 :=
  ⟨core_arithmetic_prop_lem_2088 core_arithmetic_lt_lem_848.2 core_arithmetic_lt_lem_848.1 core_arithmetic_eq_lem_14574
      core_arithmetic_eq_lem_17254, core_arithmetic_prop_lem_2058 core_arithmetic_lt_lem_848.2 core_arithmetic_eq_lem_14574,
    polynomial_rings_eq_lem_3768 (core_arithmetic_prop_lem_214 core_arithmetic_lt_lem_848.1 core_arithmetic_eq_lem_14574
      core_arithmetic_eq_lem_17254) diff_eq_lem_64 mvpoly_poly_exists_lem_62 core_arithmetic_exists_lem_246
      mvpoly_poly_eq_lem_2238 core_arithmetic_eq_lem_21388⟩

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1780
