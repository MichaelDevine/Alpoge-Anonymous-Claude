module

public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Measure.MeasurePolyMatrixDefs4
import Proofs.Matrix.MatrixMod10
import Proofs.Topology.FilterFinsetCardLe
import Proofs.Matrix.MatrixMod2
import Proofs.Matrix.MatrixEq4

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

omit [Infinite K] in
theorem AuxStruct330.aux_lem_6381 (S : AuxStruct330 M) : ∃ S' : AuxNs2888 M, S'.toAuxStruct330 = S := by
  obtain ⟨ρ, hu, aux_sym_6589, ht⟩ := S.aux_lem_93
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (aux_sym_6589 β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem AuxStruct330.aux_lem_7111 (S : AuxStruct330 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.AuxNs99 O ∧
    aux_sym_3844.aux_sym_6360 O ≤ ε ∧ S.toAuxStruct56.aux_decl_218 n ≤ O ∧ S.toAuxStruct56.aux_sym_117 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.aux_le_lem_1450 hε
  exact ⟨S.aux_decl_195 N, N, S.aux_lem_25224 N, hN, S.aux_le_lem_1293 N, S.aux_le_lem_3875 N⟩
namespace AuxNs2888
variable (S : AuxNs2888 M)
omit [Infinite K]
theorem aux_lem_26669 {T : M.Sub Unit} (h : S.AuxNs99 T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (auxDef_1167 (A := K)) ∪ Set.range auxDef_6312) :=
    subgroup_eq_of_local_ring_lem (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.aux_sym_8972 α ▸ h.aux_lem_17413 α
    · exact S.aux_sym_6488 β ▸ h.aux_lem_6788 β
  | one => simpa using Stab.aux_sym_62 T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.aux_decl_130
theorem aux_eq_lem_3808 : S.aux_sym_1808 (0 : K) = S.toAuxStruct56.aux_decl_88 :=
  aux_eq_lem_9383 fun _ => ((S.aux_sym_8972 0).trans S.aux_lem_11450.aux_lem_29722).symm ▸ Stab.aux_sym_62 _
theorem aux_eq_lem_10382 : S.aux_sym_1808 OnePoint.infty = S.toAuxStruct56.w' := by
  have hu : ∀ α, S.ρ (auxDef_1167 α) = S.aux_sym_10153 α := fun α => Units.ext (S.aux_sym_8972 α)
  have aux_sym_6589 : ∀ β, S.ρ (auxDef_6312 β) = S.aux_sym_4028 β := fun β => Units.ext (S.aux_sym_6488 β)
  have e : S.ρ (auxDef_7944 OnePoint.infty) = aux_sym_4088 S.aux_sym_10153 S.aux_sym_4028 1 := by simp only [aux_eq_lem_353, aux_sym_4088, map_mul, hu, aux_sym_6589]
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_1808, aux_eq_lem_7525, e]
  exact congrFun (S.aux_eq_lem_13062 one_ne_zero) _
theorem aux_eq_lem_15108 (a : ℝ) : (S.aux_sym_1808 (1 : K)).step a = (S.toAuxStruct56.aux_decl_218 ⌈a - 1 / 2⌉).linearMapDef_4 (S.u 1) := by
  rw [aux_sym_1808, aux_eq_lem_7525, ← S.aux_sym_8972]
  rfl
theorem aux_eq_lem_5287 (g : SpecialLinearGroup (Fin 2) K) : aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 = S.aux_sym_1808 (aux_sym_177 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := aux_eq_lem_11508 _ (aux_eq_zero_lem_439 g)
  have fix : aux_decl_795 (S.ρ (auxDef_11672 t * auxDef_6312 β)) S.toAuxStruct56.aux_decl_88 = S.toAuxStruct56.aux_decl_88 := aux_eq_lem_9383 fun a => by
    rw [map_mul, Units.val_mul, S.fld_561, S.aux_sym_6488]
    exact (S.toAuxStruct56.aux_lem_27254 _ _).mul ((S.aux_lem_31039 β).aux_sym_472 _)
  rw [aux_sym_1808, ← congrArg (aux_decl_795 (S.ρ (auxDef_7944 _))) fix, ← aux_eq_lem_9250, ← map_mul, ← e, mul_inv_cancel_left]
private theorem aux_lem_5438 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.aux_sym_1808 s = aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 ∧ S.aux_sym_1808 s' = aux_decl_795 (S.ρ g) S.toAuxStruct56.w' := by
  obtain ⟨g, rfl, rfl⟩ := aux_eq_lem_7902 h
  refine ⟨g, (S.aux_eq_lem_5287 g).symm, ?_⟩
  have e := S.aux_eq_lem_5287 (g * auxDef_7944 OnePoint.infty)
  rw [map_mul, aux_eq_lem_9250, ← aux_sym_1808, S.aux_eq_lem_10382] at e
  simpa [aux_eq_lem_6199, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem aux_lem_28589 {s s' : OnePoint K} (h : s ≠ s') : aux_sym_6440.aux_sym_9799 (S.aux_sym_1808 s) (S.aux_sym_1808 s') := by
  obtain ⟨g, e, e'⟩ := S.aux_lem_5438 h
  rw [e, e']
  exact aux_lem_22052 _ S.toAuxStruct56.aux_lem_14833
theorem aux_lem_13534 {T : M.Sub Unit} (hT : S.AuxNs99 T) {s s' : OnePoint K} (h : s ≠ s') :
    aux_sym_6440.AuxNs6352 (S.aux_sym_1808 s) (S.aux_sym_1808 s') T := by
  obtain ⟨g, e, e'⟩ := S.aux_lem_5438 h
  rw [e, e']
  exact aux_lem_23458 (S.aux_lem_26669 hT g) ((S.toAuxStruct56.aux_iff_lem_110 T).2 hT.1)
theorem aux_lem_10713 {O : M.Sub Unit} (hO : S.AuxNs99 O) {n : ℕ} (h₁ : S.toAuxStruct56.aux_decl_218 n ≤ O) (h₂ : S.toAuxStruct56.aux_sym_117 (-n) ≤ O) :
    ∃ S' : AuxNs2888 (aux_sym_273 ⊤ O le_top), S'.toAuxStruct56.AuxNs1071 n ∧ (∀ s, S'.aux_sym_1808 s = aux_decl_647 ⊤ O le_top (S.aux_sym_1808 s)) ∧
      ∀ T, S.AuxNs99 T → S'.AuxNs99 (aux_sym_81 ⊤ O le_top Unit T) :=
  ⟨S.aux_decl_310 hO (S.aux_lem_26669 hO), S.toAuxStruct56.aux_lem_8652 hO.1 h₁ h₂, S.aux_eq_lem_4856 hO _, fun _ => hO.aux_decl_310⟩
end AuxNs2888
end aux_sym_4249.aux_sym_1256
