import Proofs.Measure.MeasureComplexEventuallyMem
import Proofs.Measure.MeasureMvpolyRingHomEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5777

theorem eventually_lem_19 (sl : auxDef_13762) (n : ℕ) (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X (n + 1))
    (hU : U.mvpolyEvalDef_9) : ∀ᶠ L in aux_sym_51 n,
    (U.aux_sym_215 L).mvpolyEvalDef_9 ∧ (U.aux_sym_215 L).aux_sym_377 = U.aux_sym_377 ∧ (∀ f, U.aux_sym_8435 f → (U.aux_sym_215 L).aux_sym_8435 f) ∧
    (∀ f, U.AuxNs3221 f → (U.aux_sym_215 L).AuxNs3221 f) ∧ (∀ B, U.AuxNs670 B → (U.aux_sym_215 L).AuxNs670 B) ∧
    (∀ φ, U.AuxNs627 φ → (U.aux_sym_215 L).AuxNs627 φ) ∧ (U.aux_sym_215 L).Le U.α (U.aux_sym_215 L).α ∧ (U.aux_sym_215 L).Le (U.aux_sym_215 L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [aux_sym_51, eventually_pure, aux_eq_lem_7992]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [aux_sym_51, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, ⟨C, aux_sym_2697⟩, ⟨C', aux_sym_6329⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, aux_sym_10256, _, ⟨D, aux_sym_6523⟩, ⟨D', aux_sym_2344⟩⟩
    rw [← sum_lem_233 X U a L]
    refine ⟨l1, aux_sym_1247.trans s2, fun f h => aux_sym_2187 f (aux_sym_7098 f h), fun f h => aux_sym_3490 f (aux_sym_9858 f h), fun B h => aux_sym_10256 B (aux_sym_4813 B h),
      fun φ h => Submodule.span_mono (fun B hB => aux_sym_10256 B (aux_sym_4813 B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [aux_sym_2697 x hx.1, aux_sym_6523 x hx]
    · linarith [aux_sym_6329 x hx.1, aux_sym_2344 x hx]

end AuxNs5777

open AuxNs5777 in
theorem aux_lem_16444 : auxDef_4508 := fun sl n =>
  ⟨aux_lem_20903 n, eventually_eq_zero_lem_2 n, complex_frequently_mem_lem n, aux_eq_lem_7992, sum_lem_233, eventually_lem_19 sl n⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
