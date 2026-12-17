module

public import Proofs.Metric.ZmodPrimeDist30
public import Proofs.Measure.MeasureSubgroupZmodEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.AuxNs214.NnrealListNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs214

variable {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W)

theorem eq_of_nnreal_lem_361 {Γ : Type} {B : aux_sym_788} {G : aux_sym_1797 → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.aux_decl_62 (aux_sym_314 c.W' B ϱ y) = aux_sym_314 W B ϱ (c.aux_decl_62 y) := by
  simp only [aux_sym_314, c.aux_eq_lem_1073, c.eq_of_nnreal_lem_250, aux_sym_788.aux_sym_191, c.aux_sym_5140, aux_sym_9833.eq_of_finset_lem_386 c B.I,
    aux_sym_788.Is.top (W := c.W') hB, aux_sym_788.Is.top (W := W) hB, c.aux_eq_lem_12468 hG]

theorem eq_of_nnreal_lem_380 {r : ℕ} (B : Fin (r + 1) → aux_sym_788) {Γ : Fin (r + 1) → Type} {G : ∀ l, aux_sym_1797 → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.aux_decl_62 (nnrealListDef c.W' B ϱ y) = nnrealListDef W B ϱ (c.aux_decl_62 y) := by
  unfold nnrealListDef
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, eq_of_nnreal_lem_361 c (hB k) (hG k)]

end aux_sym_10207.AuxNs214.NnrealListNs
