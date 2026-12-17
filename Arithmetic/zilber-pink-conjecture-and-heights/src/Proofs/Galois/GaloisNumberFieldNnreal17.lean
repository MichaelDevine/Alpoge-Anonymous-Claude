module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace GaloisNumberFieldNs97
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def aux_decl_987 {M : Type*} [aux_sym_7861 M] (x : aux_sym_6440 M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem aux_lem_30309 {M : Type*} [aux_sym_7861 M] : aux_decl_987 (0 : aux_sym_6440 M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_8603, if_pos ha]
  · rw [aux_sym_6440.aux_sym_8603, if_neg (not_le.mpr ha)]

theorem of_nnreal_lem_397 {M : Type*} [aux_sym_7861 M] (c : ℝ≥0) (T : M) :
    aux_decl_987 (c • aux_sym_6440.aux_sym_294 T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    simpa using (aux_lem_30309 : aux_decl_987 (0 : aux_sym_6440 M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [aux_sym_6440.aux_sym_10291 hc]
      exact aux_sym_6440.aux_eq_lem_13615 T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [aux_sym_6440.aux_sym_10291 hc]
      exact aux_sym_6440.aux_eq_lem_12890 T ((one_lt_div hpos).mpr ha)

theorem aux_lem_4471 {M : Type*} [aux_sym_7861 M] {x y : aux_sym_6440 M} {A B : ℝ} (hx : aux_decl_987 x A)
    (hy : aux_decl_987 y B) : aux_decl_987 (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [aux_sym_6440.aux_lem_27740]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have aux_sym_1661 : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [aux_sym_6440.aux_lem_27740]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem sum_of_list_lem_8 {M : Type*} [aux_sym_7861 M] {ι : Type} (u : ι → aux_sym_6440 M) (r : ι → ℝ)
    (hu : ∀ j, aux_decl_987 (u j) (r j)) (l : List ι) :
    aux_decl_987 ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (aux_lem_30309 : aux_decl_987 (0 : aux_sym_6440 M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using aux_lem_4471 (hu j) ih

theorem finset_sum_le_of_nnreal_lem_4 {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (aux_sym_4518 Finset.univ fun j => c j • aux_sym_6440.aux_sym_294 (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (aux_sym_4518 Finset.univ fun j => c j • aux_sym_6440.aux_sym_294 (T j)).step a = ⊥ := by
  have key := sum_of_list_lem_8 (fun j => c j • aux_sym_6440.aux_sym_294 (T j)) (fun j => (c j : ℝ))
    (fun j => of_nnreal_lem_397 (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end GaloisNumberFieldNs97

end aux_sym_9833.Field
