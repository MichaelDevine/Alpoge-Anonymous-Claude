module

public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureMatrixZmodEq20
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem aux_le_lem_9314 (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89 aux_sym_3513
  rcases Nat.eq_zero_or_pos (aux_sym_637 β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_637 β r + 2 * r by omega)

theorem of_zmod_lem_162 {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → AuxStruct302 w (ZMod Q))
    (X : aux_sym_1797 → aux_sym_4585 Φ β r → ZMod Q) (hX : AuxNs2909 X) :
    (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 F)).Y X =
      (AuxStruct302.aux_decl_151 fun x : aux_sym_4585 Φ β r => AuxStruct302.smul (nnrealDef_89 β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, h_step_50765, hsub, -, -⟩ := finset_sum_eq_lem_153 hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => nnreal_eq_lem_69 _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]
      exact ⟨AuxNs3846.smul (aux_lem_17726 ((F x.1).mean _ (hU x))) a,
        (aux_lem_5172 _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : aux_sym_4585 Φ β r, nnrealDef_89 β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨nnrealDef_89 β r x.2, 0, by rw [aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]⟩
  show aux_sym_4518 Finset.univ (fun l => nnrealDef_89 β r l • aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    aux_sym_4518 Finset.univ fun x : aux_sym_4585 Φ β r => nnrealDef_89 β r x.2 • (F x.1).Y fun o => X o x
  rw [finset_eq_lem_45 h_step_50765 _ hu]
  exact aux_eq_lem_11186 fun l _ => aux_sym_9833.aux_sym_670 _ _ _

end aux_sym_10207.AuxNs200.AuxNs1530
