module
public import Proofs.Metric.ZmodDistSqrtLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_sym_383 {A : aux_sym_279} {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) (g' : Matrix (Fin 2) (Fin 2) ℚ) (hg' : g'.det ≠ 0)
    (hap : ∀ u, D.g u 0 0 * g' 0 1 ≠ D.g u 0 1 * g' 0 0) (y : A.M.F) (R : ℕ) (hy : aux_sym_10033.AuxNs2652 y R) :
    ∃ D' : aux_sym_10033.AuxStruct29 A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧ (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧
      (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧ D'.g (Fin.last k) = g' ∧ D'.z (Fin.last k) = y ∧
      D'.R (Fin.last k) = R := by
  have aux_sym_6395 : ∀ v : Fin (k + 1), (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v).det ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simpa using hg'
    | cast u => simpa using D.det u
  have h_step_5882 : Pairwise fun v w : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 0 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 1 ≠
        Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 1 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 0 := by
    intro v w hvw
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact absurd rfl hvw
      | cast u =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h
        exact hap u (by linear_combination -h)
    | cast u =>
      induction w using Fin.lastCases with
      | last => simpa using hap u
      | cast u' =>
        simp only [Fin.snoc_castSucc]
        exact D.aux_sym_6434 fun h => hvw (by rw [h])
  refine ⟨⟨Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g', aux_sym_6395, h_step_5882, Fin.snoc (α := fun _ => A.M.F) D.z y,
    Fin.snoc (α := fun _ => ℕ) D.R R, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simpa using hy
    | cast u => simpa using D.int u
  all_goals first | (intro u; simp) | simp

theorem aux_exists_lem_117 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (aux_sym_5944 : AuxNs2909 Z) : ∃ B : aux_sym_788, B.Is Z := by
  have hloc : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep Z (fun _ : aux_sym_1797 => ()) := by
    refine ⟨aux_sym_5944.1, hloc, fun c z => ?_⟩
    simp [aux_sym_297]
  obtain ⟨B, hB, -⟩ := aux_sym_5944.aux_lem_17258 hind
  exact ⟨B, hB⟩

end aux_sym_10207.AuxNs124.AuxNs3147
