module

public import Proofs.Measure.MeasureMatrixDetLe7
import Proofs.Matrix.MatrixSubmoduleLog2
import Proofs.Measure.MeasureMatrixSubmoduleLe6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem aux_sym_176 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : matrixDef_16 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.matrixLogDef_4 S' t' ≤ d.matrixLogDef_4 S t + aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log N +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') :=
  AuxNs3892.aux_sym_176 d hS hS' hN hg h₁ h₂ h₃
theorem aux_sym_9805 (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ :
    Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.matrixLogDef_4 S t₁ + d.matrixLogDef_4 S' t₂ - aux_sym_9945 (Fintype.card ι + Fintype.card ι') ≤
      d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  AuxNs3892.aux_sym_9805 d hS hS' t₃ h₁ h₂
theorem matrix_log_lem_2 [DecidableEq ι] (hS : A.AuxNs457 S) (hS' : A.AuxNs457 S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t (x • t')) +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.matrixLogDef_4 (aux_decl_764 S S') (Matrix.fromCols t t') +
        d.matrixLogDef_4 (aux_decl_764 S S' ⊓ AuxStruct26.Sub.aux_sym_254 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  AuxNs3892.matrix_log_lem_2 d hS hS' t t' hx
theorem matrix_card_le_lem_11 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.AuxNs457 X) :
    d.matrixLogDef_4 X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ aux_sym_9945 (Fintype.card ι +
      Fintype.card ι') :=
  AuxNs3892.matrix_card_le_lem_11 d hX
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem aux_eq_zero_lem_503 (h₀ : A.AuxNs457 S₀) : d.aux_decl_785 S₀ t ⊥ = 0 :=
  d.eq_zero_of_matrix_lem_27 (AuxNs3892.aux_lem_16520 h₀ aux_sym_9692) (eq_bot_iff.2 (AuxStruct26.Sub.iff_of_matrix_lem_7.2
    inf_le_right))
theorem aux_eq_lem_10458 : d.aux_decl_785 S₀ t ⊤ = d.matrixLogDef_4 S₀ t := by
  simp [aux_decl_785]
theorem log_card_le_lem_99 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.AuxNs457 U) {q :
    ℚ} (hq : 0 < q)
    (hn : matrixDef_16 t q) : |d.aux_decl_785 S₀ t U - (d.matrixLogDef_4 S₀ t - d.matrixLogDef_4 (aux_decl_764 S₀ U) (Matrix.fromCols t (q •
      1)) +
      aux_sym_3844.aux_sym_6360 U * Real.log q)| ≤ 3 * aux_sym_9945 (2 * Fintype.card ι + 1) :=
  AuxNs3892.log_card_le_lem_99 d h₀ ht hU hq hn
theorem log_card_le_of_matrix_lem_7 (h₀ : A.AuxNs457 S₀) (hS' : A.AuxNs457 S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrixDef_16 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ AuxStruct26.Sub.aux_sym_254 (t' - q • (t * g))
      ⊥) :
    d.matrixLogDef_4 S' t' ≤ d.aux_decl_785 S₀ t (S'.map t') + aux_sym_3844.aux_sym_6360 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * aux_sym_9945 (Fintype.card ι + Fintype.card ι') :=
  AuxNs3892.log_card_le_of_matrix_lem_7 d h₀ hS' hq hg h₁ h₂
theorem log_card_le_lem_114 (h₀ : A.AuxNs457 S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.AuxNs457 U)
    (hU' : A.AuxNs457 U') :
    (d.aux_decl_785 S₀ t U + d.deg U) + (d.aux_decl_785 S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ *
      A.auxDef_9267 ℓ U U' -
      4 * Fintype.card ι ≤ (d.aux_decl_785 S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.aux_decl_785 S₀ t (U ⊓ U') + d.deg
        (U ⊓ U')) :=
  AuxNs3892.log_card_le_lem_114 d h₀ ht hU hU'
theorem _root_.aux_sym_4249.aux_sym_279.aux_lem_21374 {z : A.M.F} (hz : A.AuxNs1526 z) (R : ℕ) : A.AuxNs457 (auxDef_3996 z R)
    :=
  aux_lem_25029 fun _ => hz.2 _
theorem _root_.aux_sym_4249.aux_sym_279.aux_eq_lem_753 {z : A.M.F} {R : ℕ} (hz : aux_sym_10033.AuxNs2652 z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((auxDef_3996 z R).map (matrixDef_321 x R) : A.M.Sub Unit) = ⊤ :=
  AuxNs3892.aux_eq_lem_753 hz hx
theorem log_le_lem_195 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.AuxNs1526 z → aux_sym_10033.AuxNs2652 z R
    → 1 ≤ |x| →
    d.matrixLogDef_4 (auxDef_3996 z R) (matrixDef_321 x R) ≤ z.aux_sym_181 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 *
      R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => AuxNs3892.log_le_lem_195 d hfin hz hx⟩
end AuxNs273
end aux_sym_4249
