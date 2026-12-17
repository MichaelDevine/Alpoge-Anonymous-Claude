module
public import Proofs.Measure.MeasurableMeasureSubmodule5
public import Proofs.Measure.MeasureFilterEnnrealLe7
public import Proofs.WittVector.WittMatrixDet25

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N : AuxNs5727 M}

theorem of_nnreal_lem_419 {D : ℕ} {c : ℝ} {y : M.F} (h : N.aux_sym_122 p D c y) (A : ℝ≥0) :
    N.aux_sym_122 p D (max c 0) (y.aux_decl_133 A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (AuxStruct26.Sub.aux_eq_lem_4588 _).le.trans bot_le
    | (exfalso; linarith)

theorem eq_of_nnreal_lem_194 (u : (aux_sym_340 M)ˣ) (A : ℝ≥0) (y : M.F) :
    auxDef_4375 u • y.aux_decl_133 A = (auxDef_4375 u • y).aux_decl_133 A := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [AuxNs723.aux_sym_10291, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525, AuxNs723.aux_sym_10291]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem of_nnreal_lem_305 {L : Type} [aux_sym_7861 L] {x y : aux_sym_6440 L} {c : ℝ} (hc : 0 ≤ c) (h : aux_sym_7087 x y c)
    (A : ℝ≥0) : aux_sym_7087 (x.aux_decl_133 A) (y.aux_decl_133 A) c := by
  have key : ∀ {z w : aux_sym_6440 L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.aux_decl_133 A).step a ≤ (w.aux_decl_133 A).step (a - c) := by
    intro z w hzw a
    rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end aux_sym_10207.AuxNs829.AuxNs5758
