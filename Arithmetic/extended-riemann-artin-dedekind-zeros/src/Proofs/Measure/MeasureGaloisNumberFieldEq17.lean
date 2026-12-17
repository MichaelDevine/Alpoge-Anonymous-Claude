module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs53

variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem eq_of_nnreal_list_lem_2 (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← aux_sym_10020.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, aux_sym_7451, ih]

theorem eq_of_nnreal_finset_lem_16 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • aux_sym_4518 s u = aux_sym_4518 s fun i => t • u i := by
  unfold aux_sym_4518
  rw [eq_of_nnreal_list_lem_2, List.map_map]
  rfl

theorem eq_zero_of_list_lem_26 (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), aux_sym_3680]

theorem of_list_lem_36 {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [eq_zero_of_list_lem_26 _ fun y hy => ?_, aux_sym_4274]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, aux_sym_3680]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end MeasureGaloisNs53

namespace AuxNs6642

variable {E : AuxNs3964 L} (F : E.AuxNs6642)

def aux_sym_4159 (w : Fin F.M → ℝ≥0) : E.w.W.M.F := aux_sym_4518 Finset.univ fun j => w j • F.aux_sym_3549 j

theorem aux_eq_lem_15903 : F.aux_sym_4159 1 = F.C := by
  unfold aux_sym_4159 C
  exact aux_eq_lem_11186 fun j _ => by rw [Pi.one_apply, one_smul]

theorem nnreal_eq_lem_30 : F.aux_sym_4159 (fun _ => (F.M : ℝ≥0)⁻¹) = F.aux_sym_1951 := by
  unfold aux_sym_4159 aux_sym_1951 C
  rw [MeasureGaloisNs53.eq_of_nnreal_finset_lem_16]

theorem aux_eq_lem_11723 (j : Fin F.M) : F.aux_sym_4159 (Pi.single j 1) = F.aux_sym_3549 j := by
  unfold aux_sym_4159
  unfold aux_sym_4518
  refine (MeasureGaloisNs53.of_list_lem_36 _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, aux_sym_10020.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem eq_of_nnreal_lem_547 (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.aux_sym_4159 w = F.aux_sym_4159 (t • w) := by
  unfold aux_sym_4159
  rw [MeasureGaloisNs53.eq_of_nnreal_finset_lem_16]
  exact aux_eq_lem_11186 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end AuxNs6642

end aux_sym_10207.AuxNs3964

end
