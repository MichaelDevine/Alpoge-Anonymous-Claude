module
public import Proofs.Polynomial.PolyFinsetCoeffEqZero3

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open AuxStruct26
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem le_of_finset_lem_30 {J : Type} (s : Finset J) (A : J → M.Sub Unit) {c : ℝ}
    (h : ∀ j, aux_sym_3844.aux_sym_6360 (A j) ≤ c) : aux_sym_3844.aux_sym_6360 (s.sup A) ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_3844.aux_eq_zero_lem_1398]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [aux_sym_3844.aux_le_lem_6733 (A j) (s.sup A), h j]

namespace AuxStruct330
variable (S : AuxStruct330 M) (N : ℕ)

def aux_decl_195 : M.Sub Unit := ⨆ i, ((S.toAuxStruct56.aux_decl_218 N).linearMapDef_4 (S.u 1)).linearMapDef_4 (S.π i)

theorem i_sup_eq_lem_19 : S.aux_decl_195 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, aux_decl_375 (S.U m * S.π l) := by
  rw [aux_decl_195, S.toAuxStruct56.aux_eq_lem_4787, S.aux_lem_11450.i_sup_eq_lem_39]

theorem i_sup_eq_lem_16 : S.aux_decl_195 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, aux_decl_375 (S.V m * S.π l) := by
  rw [aux_decl_195, S.join, S.toAuxStruct56.aux_eq_lem_1936, S.aux_decl_608.i_sup_eq_lem_39]

theorem aux_lem_25224 [Infinite K] : S.AuxNs99 (S.aux_decl_195 N) := by
  have hU := S.aux_lem_11450.i_sup_mem_lem_4 (Set.Ici (N : ℤ))
  have hV := (S.aux_decl_608.i_sup_mem_lem_4 (Set.Iio (-N : ℤ))).2
  exact ⟨fun i => S.i_sup_eq_lem_19 N ▸ hU.1 i, fun l => ⟨S.i_sup_eq_lem_19 N ▸ hU.2 l, S.i_sup_eq_lem_16 N ▸ hV l⟩⟩

theorem aux_le_lem_1293 : S.toAuxStruct56.aux_decl_218 N ≤ S.aux_decl_195 N := by
  rw [i_sup_eq_lem_19]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Ici.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.U_zero, one_mul]

theorem aux_le_lem_3875 : S.toAuxStruct56.aux_sym_117 (-N) ≤ S.aux_decl_195 N := by
  rw [i_sup_eq_lem_16]
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (Set.mem_Iio.2 hl) (le_iSup_of_le 0 ?_)
  rw [S.aux_sym_10124, one_mul]

theorem aux_eq_lem_7127 (i : ℤ) : aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_sym_117 (-i)) = aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 i) := by
  rw [← aux_eq_lem_3998 (S.aux_decl_608.aux_sym_303 1), ← aux_eq_lem_3998 (S.aux_lem_11450.aux_sym_303 1) (S.toAuxStruct56.aux_decl_218 i)]
  exact congrArg aux_sym_3844.aux_sym_6360 (S.join i).symm

theorem aux_le_lem_2473 : aux_sym_3844.aux_sym_6360 (S.aux_decl_195 N) ≤ (2 * N + 2) * aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 N) := by
  set P := (S.toAuxStruct56.aux_decl_218 N).linearMapDef_4 (S.u 1)
  have hP : ∀ i, aux_sym_3844.aux_sym_6360 (P.linearMapDef_4 (S.π i)) ≤ aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 N) := fun i =>
    (aux_sym_3844.aux_le_lem_635 _ _).trans (aux_sym_3844.aux_le_lem_635 _ _)
  have le : S.aux_decl_195 N ≤ S.toAuxStruct56.aux_decl_218 N ⊔ S.toAuxStruct56.aux_sym_117 (-N) ⊔
      (Finset.Ico (-N : ℤ) N).sup fun i => P.linearMapDef_4 (S.π i) := by
    refine iSup_le fun i => ?_
    by_cases h₁ : (N : ℤ) ≤ i
    · exact le_sup_of_le_left (le_sup_of_le_left ((aux_le_lem_3203 _ _).trans (S.toAuxStruct56.aux_le_lem_8385 h₁)))
    by_cases h₂ : i < -N
    · exact le_sup_of_le_left
        (le_sup_of_le_right ((aux_le_lem_3203 _ _).trans (S.toAuxStruct56.aux_le_lem_8084 h₂)))
    exact le_sup_of_le_right
      (Finset.le_sup (f := fun i => P.linearMapDef_4 (S.π i)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
  have card : ((Finset.Ico (-N : ℤ) N).card : ℝ) = 2 * N := by
    rw [Int.card_Ico, show ((N : ℤ) - -N).toNat = 2 * N by omega]
    push_cast
    ring
  calc aux_sym_3844.aux_sym_6360 (S.aux_decl_195 N) ≤ _ := aux_sym_3844.aux_le_lem_1915 le
    _ ≤ aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 N) + aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_sym_117 (-N)) +
        (Finset.Ico (-N : ℤ) N).card * aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 N) :=
      (aux_sym_3844.aux_le_lem_6733 _ _).trans (add_le_add (aux_sym_3844.aux_le_lem_6733 _ _) (le_of_finset_lem_30 _ _ hP))
    _ = _ := by rw [card, S.aux_eq_lem_7127]; ring

theorem aux_le_lem_1450 {ε : ℝ} (hε : 0 < ε) : ∃ N, aux_sym_3844.aux_sym_6360 (S.aux_decl_195 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    ((S.toAuxStruct56.tendsto_nhds_lem_244.const_mul 4).eventually (ge_mem_nhds (by rwa [mul_zero])))).exists
  refine ⟨N, (S.aux_le_lem_2473 N).trans (le_trans ?_ h₂)⟩
  have : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  nlinarith [mul_nonneg (sub_nonneg.2 this) (aux_sym_3844.aux_le_lem_9167 (S.toAuxStruct56.aux_decl_218 N))]
end AuxStruct330
end aux_sym_4249.aux_sym_1256
