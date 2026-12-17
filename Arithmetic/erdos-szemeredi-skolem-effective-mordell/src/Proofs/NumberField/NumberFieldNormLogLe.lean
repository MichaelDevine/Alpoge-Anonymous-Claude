module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

private theorem prod_le_lem_17 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem aux_sym_8067 (hL : AuxNs1230) (hW : numberFieldNormLogDef_2) {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k}
    {q s : ℕ} (𝒜 : V.AuxStruct20 q s) (D : V.AuxNs84) (l : V.AuxNs5602) (f : Fin (q + 1) → V.K)
    (hl : D.numberFieldNormLogDef_8 l) (hf : ∀ i, D.auxDef_9563 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.AuxStruct13 F) (w : aux_sym_9762 F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.aux_decl_382 → (∀ j, w.norm (P.aux_sym_42 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.aux_sym_42 (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.aux_sym_9165 i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (prod_le_lem_17 hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end aux_sym_5167.AuxNs416.AuxNs973
