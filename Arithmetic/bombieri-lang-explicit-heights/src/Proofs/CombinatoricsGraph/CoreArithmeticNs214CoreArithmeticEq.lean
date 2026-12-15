module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214MvpolyPolyExists
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214AbsLe2380
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CountCombinatoricsGraphLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs214CardExists128
import Proofs.CoreArithmetic.CoreArithmeticNs214CoreArithmeticNs3298

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

lemma CombinatoricsGraphNs820.core_arithmetic_eq_lem_114 : CombinatoricsGraphNs820 hyp D D 0 1 1 := core_arithmetic_iff_lem_104.2 fun c => ⟨c + 1, 0, CoreArithmeticNs1660.core_arithmetic_eq_lem_114 c⟩

lemma CombinatoricsGraphNs820.trans {e e' l l' w w'} (h : CombinatoricsGraphNs820 hyp D D' e l w) (h' : CombinatoricsGraphNs820 hyp D' D'' e' l' w') (h_ne_zero_hyp_608 : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : CombinatoricsGraphNs820 hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine core_arithmetic_iff_lem_104.2 fun c => ?_
  obtain ⟨a, f, first⟩ := core_arithmetic_iff_lem_104.1 h c
  obtain ⟨b, g, second⟩ := core_arithmetic_iff_lem_104.1 h' a
  obtain ⟨m, t, hc⟩ := core_arithmetic_exists_lem_1354 h_ne_zero_hyp_608 hl hw0 a b
  exact ⟨t, g + f, first.trans second hc h_ne_zero_hyp_608 hw0.le hw⟩

theorem combinatorics_graph_exists_lem_322 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : CombinatoricsGraphNs820 hyp D (Σ _ : D, Fin r) 0 2 1 :=
  core_arithmetic_iff_lem_104.2 fun c => (combinatorics_graph_exists_lem_308 D hr c).imp fun t h => ⟨0, h⟩

theorem convexMeasureDef_344 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    CombinatoricsGraphNs820 hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := combinatorics_graph_exists_lem_170 hh D hD
  exact ⟨IsMvpolyPolyExistsPred176 D (Fin σ), inferInstance, pos, size, core_arithmetic_iff_lem_104.2 move⟩

theorem combinatorics_graph_prop_lem_1518 (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BitHypercube k) {f₁ : G₁ → Equiv.Perm (BitHypercube k)}
    {fl : G → Equiv.Perm (BitHypercube k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → IsCombinatoricsGraphPropPred20 𝓕 p j fl β ld)
    (hR : ConvexMeasureGenNs f₁ (card G) β (ld + 1) lam) : CombinatoricsGraphNs820 hyp D (MatrixLinearNs1698 G₁ G) 1 (192 * lam + 24) 1 :=
  core_arithmetic_iff_lem_104.2 (combinatorics_graph_exists_lem_288 D hk port hh hR)

lemma prod_mem_of_submodule_lem_12 {e l w} (h : CombinatoricsGraphNs820 hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, ConvexMeasureNs1308 hyp D c f e := by
  obtain ⟨c, f, move⟩ := core_arithmetic_iff_lem_104.1 h 0
  obtain ⟨C, hC⟩ := move.prod_mem_of_submodule_lem_12 hl hw
  exact ⟨C, f, hC⟩

private lemma CombinatoricsGraphStruct38 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → MatrixLinearNs1970 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      CombinatoricsGraphNs820 hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using CombinatoricsGraphNs820.core_arithmetic_eq_lem_114⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', log_eq_lem_128, combinatorics_graph_eq_of_matrix_lem_96⟩ := convexMeasureDef_344 hh D' pos
    refine ⟨D'', inferInstance, pos', log_eq_lem_128.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans combinatorics_graph_eq_of_matrix_lem_96 (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma matrix_linear_le_lem_1742 {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have core_arithmetic_eq_lem_23394 : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact core_arithmetic_eq_lem_192 exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul core_arithmetic_eq_lem_23394 hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma core_arithmetic_eq_lem_24890 {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ BitHypercube k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have h_step_hyp_26760 : card (Σ _ : D, Fin r) = card D * r := by simp
  have h_step_hyp_63312 : card (BitHypercube k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [h_step_hyp_26760]
    nlinarith
  · rw [Fintype.card_prod, h_step_hyp_26760, h_step_hyp_63312, Fintype.card_bool]
    linarith

theorem combinatorics_graph_le_lem_1572 (hC : CoreArithmeticNs848) : IsCombinatoricsGraphExistsPred2 := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have det_eq_lem_278 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG h_le_hyp_10348 hβ h_diff_hyp_84 => ?_⟩
  obtain ⟨f₁, core_arithmetic_eq_lem_23394⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ h_diff_hyp_84
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have h_card_le_hyp_308 : card (MatrixLinearNs1698 (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_exists_lem_128, Fintype.card_fin]
    ring
  have h_lt_hyp_1344 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := CombinatoricsGraphStruct38 (hyp := fun 𝓕 p j => MatrixLinearNs1970 𝓕 p j ∧ IsCombinatoricsGraphPropPred20 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (MatrixLinearNs1698 (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := core_arithmetic_eq_lem_24890 pos (matrix_linear_le_lem_1742 (by norm_num) hk h_le_hyp_10348 (h_card_le_hyp_308 ▸ size))
  have round := (stars.trans (combinatorics_graph_exists_lem_322 D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (combinatorics_graph_prop_lem_1518 _ fill port (fun _ _ _ => And.right) core_arithmetic_eq_lem_23394) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := prod_mem_of_submodule_lem_12 round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
