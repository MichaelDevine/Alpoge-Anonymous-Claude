module

public import Proofs.Polynomial.PolyFinsetCoeffEqZero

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

theorem i_sup_eq_lem_19 : S.aux_decl_195 N = ⨆ l ∈ Set.Ici (N : ℤ), ⨆ m, aux_decl_375 (S.U m * S.π l) := S.aux_lem_11450.i_sup_eq_lem_39 _

theorem i_sup_eq_lem_16 : S.aux_decl_195 N = ⨆ l ∈ Set.Iio (-N : ℤ), ⨆ m, aux_decl_375 (S.V m * S.π l) := by
  rw [aux_decl_195, S.join]
  exact S.aux_decl_608.i_sup_eq_lem_39 _

theorem aux_lem_25224 [Infinite K] : S.AuxNs99 (S.aux_decl_195 N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [i_sup_eq_lem_19]
    exact (S.aux_lem_11450.i_sup_mem_lem_4 _).1 i
  · rw [i_sup_eq_lem_19]
    exact (S.aux_lem_11450.i_sup_mem_lem_4 _).2 l
  · rw [i_sup_eq_lem_16]
    exact (S.aux_decl_608.i_sup_mem_lem_4 _).2 l

theorem aux_le_lem_1293 : S.toAuxStruct56.aux_decl_218 N ≤ S.aux_decl_195 N := by
  rw [i_sup_eq_lem_19]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])

theorem aux_le_lem_3875 : S.toAuxStruct56.aux_sym_117 (-N) ≤ S.aux_decl_195 N := by
  rw [i_sup_eq_lem_16]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.aux_sym_10124, one_mul])

theorem aux_eq_lem_7127 (i : ℤ) : aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_sym_117 (-i)) = aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 i) := by
  rw [← aux_eq_lem_3998 (S.aux_decl_608.aux_sym_303 1), ← aux_eq_lem_3998 (S.aux_lem_11450.aux_sym_303 1) (S.toAuxStruct56.aux_decl_218 i)]
  exact congrArg aux_sym_3844.aux_sym_6360 (S.join i).symm

theorem aux_le_lem_2473 : aux_sym_3844.aux_sym_6360 (S.aux_decl_195 N) ≤ (2 * N + 2) * aux_sym_3844.aux_sym_6360 (S.toAuxStruct56.aux_decl_218 N) := by
  let P : ℤ → M.Sub Unit := fun i => ((S.toAuxStruct56.aux_decl_218 N).linearMapDef_4 (S.u 1)).linearMapDef_4 (S.π i)
  have le : S.aux_decl_195 N ≤ S.toAuxStruct56.aux_decl_218 N ⊔ S.toAuxStruct56.aux_sym_117 (-N) ⊔ (Finset.Ico (-N : ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im : P i ≤ aux_decl_375 (S.π i) := Sub.aux_le_lem_3456 _ le_top
    rcases le_or_gt (N : ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toAuxStruct56.aux_le_lem_5820 (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N : ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toAuxStruct56.aux_le_lem_5820 (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := le_of_finset_lem_30 (Finset.Ico (-N : ℤ) N) P fun i =>
    (aux_sym_3844.aux_le_lem_635 _ _).trans (aux_sym_3844.aux_le_lem_635 _ _)
  rw [Int.card_Ico, show (N - -N : ℤ).toNat = 2 * N by omega] at h₁
  push_cast at h₁
  linarith [aux_sym_3844.aux_le_lem_1915 le, aux_sym_3844.aux_le_lem_6733 (S.toAuxStruct56.aux_decl_218 N ⊔ S.toAuxStruct56.aux_sym_117 (-N)) ((Finset.Ico (-N : ℤ) N).sup P),
    aux_sym_3844.aux_le_lem_6733 (S.toAuxStruct56.aux_decl_218 N) (S.toAuxStruct56.aux_sym_117 (-N)), S.aux_eq_lem_7127 N]

theorem aux_le_lem_1450 {ε : ℝ} (hε : 0 < ε) : ∃ N, aux_sym_3844.aux_sym_6360 (S.aux_decl_195 N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toAuxStruct56.tendsto_nhds_lem_244.eventually (eventually_le_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  have h₃ : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := aux_sym_3844.aux_le_lem_9167 (S.toAuxStruct56.aux_decl_218 N)
  exact ⟨N, by nlinarith [S.aux_le_lem_2473 N]⟩
end AuxStruct330
end aux_sym_4249.aux_sym_1256
