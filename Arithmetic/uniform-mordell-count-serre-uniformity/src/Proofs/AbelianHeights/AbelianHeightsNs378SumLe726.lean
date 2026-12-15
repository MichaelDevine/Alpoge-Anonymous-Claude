module

public import Proofs.AbelianHeights.AbelianHeightsNs378AbelianHeights306
public import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Real AbcStatement Height Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma sum_le_lem_726 (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (abelian_heights_le_lem_870 x y).trans (by linarith [log_two_lt_d9])

private lemma abelian_heights_le_of_sum_lem_2 (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * sumDef_416 f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ sum_le_lem_726 _ _
    _ = 2 * M * sumDef_416 f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          sumDef_416, ← Finset.mul_sum]
        ring

private lemma sum_le_lem_1402 (e e' : Fin M → K) :
    ∑ j, ht (abelianHeightsDef_186 e e' j) ≤
      (2 * M + 1) * (sumDef_416 e + sumDef_416 e') + 2 * M ^ 2 := by
  simp only [abelianHeightsDef_186, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := abelian_heights_le_of_sum_lem_2 e
  have h' := abelian_heights_le_of_sum_lem_2 e'
  simp only [sumDef_416] at h h' ⊢
  linarith

private lemma sum_le_lem_342 (e : Fin M → K) (x : K) :
    ∑ l, ht (coreArithmeticDef_2142 e x l) ≤ (M + 1) * ht x + sumDef_416 e + M := by
  simp only [coreArithmeticDef_2142, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact sum_le_lem_726 _ _
    _ = (M + 1) * ht x + sumDef_416 e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, sumDef_416]
        ring

private lemma discr_abs_le_lem_22 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem abelian_heights_le_lem_474 : IsAbelianHeightsEqPred1172 := by
  intro h_step_hyp_26934 h_step_hyp_47216 G M t hM hG K _ _ e e' T hK he matrix_linear_eq_zero_lem_1192 hT
  have h_le_hyp_15442 : 2 * M ^ 2 + 3 * M + 2 ≤ abelianHeightsDef_646 M t := Nat.le_add_left _ _
  obtain ⟨x, h_step_hyp_16180, hx, hS⟩ :=
    h_step_hyp_26934 G (abelianHeightsDef_646 M t) M K e e' T hG h_le_hyp_15442 (by rw [hK]; omega) hT
  refine ⟨x, h_step_hyp_16180, hx, ?_⟩
  have hE := h_step_hyp_47216 M K e e' x _ hM he matrix_linear_eq_zero_lem_1192 hx hS
  have diff_on_diff_exists_lem_8 : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [diff_on_diff_exists_lem_8, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := sum_le_lem_1402 e e'
  have hQ := sum_le_lem_342 e x
  set S := ht x + sumDef_416 e + sumDef_416 e'
  set A := ∑ j, ht (abelianHeightsDef_186 e e' j) + ∑ l, ht (coreArithmeticDef_2142 e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := discr_abs_le_lem_22
  have hS0 : 0 ≤ S := by
    have := log_height_le_lem_88 x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ log_height_le_lem_88 (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ log_height_le_lem_88 (e' a)
    simp only [S, sumDef_416]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := log_height_le_lem_88 x
    have : 0 ≤ sumDef_416 e' := Finset.sum_nonneg fun a _ ↦ log_height_le_lem_88 (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (abelianHeightsDef_646 M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [abelianHeightsDef_646]
  have core_arithmetic_eq_lem_1284 : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < abelianHeightsDef_646 M t + 1 := by positivity
  have h1 : A / (abelianHeightsDef_646 M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (abelianHeightsDef_646 M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (abelianHeightsDef_646 M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL core_arithmetic_eq_lem_1284 (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((abelianHeightsDef_646 M t : ℝ) + 1) * (2 * ∑ j, ht (abelianHeightsDef_186 e e' j) +
      2 * ∑ l, ht (coreArithmeticDef_2142 e x l)) = 2 * (A / (abelianHeightsDef_646 M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + sumDef_416 e + sumDef_416 e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have h_le_hyp_724 : (0 : ℝ) ≤ G (abelianHeightsDef_646 M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL core_arithmetic_eq_lem_1284.le
  rw [hgoal]
  push_cast
  linarith

end Corollaries.AbelianHeightsNs378
