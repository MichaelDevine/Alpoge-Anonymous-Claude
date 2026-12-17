module
public import Proofs.Metric.ZmodDistLog12
public import Proofs.ZMod.ZmodFinsetCard35
public import Proofs.Metric.DistLogNnrealEq6
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Matrix.MatrixEnnrealNnrealEq7
public import Proofs.Measure.MeasureMatrixDet34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem aux_eq_lem_9758 {A : aux_sym_279} {y : A.M.F} (h : y.aux_sym_181 = 0) : y.aux_sym_2728 = y := by
  have h1 := aux_sym_9833.dist_eq_lem_156 y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem aux_eq_zero_lem_1234 {K : Type} [Field K] (W : AuxStruct53 K) {Γ : Type} {Z : aux_sym_1797 → Γ} (h : Loc Z) :
    (aux_sym_9505 W Z).aux_sym_181 = 0 :=
  (W.aux_eq_zero_lem_665 (aux_lem_15041 h)).1

theorem eq_zero_of_nnreal_lem_7 {A : aux_sym_279} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (aux_sym_4646 A.toAuxStruct53 Z t).aux_sym_181 = 0 := by
  unfold aux_sym_4646
  rw [aux_sym_9833.of_finset_lem_230]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [aux_sym_6440.aux_sym_1080, aux_eq_zero_lem_1234 A.toAuxStruct53 (hL j), mul_zero]

theorem log_card_eq_lem_8 {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ} (h : AuxNs2909 Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem aux_eq_zero_lem_1258 {K : Type} [Field K] (W : AuxStruct53 K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, aux_sym_1797 → Γ α} (aux_sym_5944 : AuxNs2970 Z) {β α : σ} (aux_sym_8036 : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    aux_sym_6129 (aux_sym_9505 W (f ∘ Z β)) (aux_sym_9505 W (Z α)) = 0 := by
  obtain ⟨g, I, hd, h_step_32633⟩ := aux_sym_5944.aux_lem_24768
  have hL : Loc (f ∘ Z β) := (aux_sym_5944.1 β).comp f
  rw [← aux_sym_5245 g, aux_sym_7913 g hL, aux_sym_7913 g (aux_sym_5944.1 α)]
  have h1 : DependsOn (aux_decl_574 g (f ∘ Z β)) (I β : Set aux_sym_247) := fun _ _ hxy => congrArg f (h_step_32633 β hxy)
  exact (aux_sym_9780 (of_finset_lem_76 h1 (h_step_32633 α) (hd aux_sym_8036))).2

end aux_sym_9833
