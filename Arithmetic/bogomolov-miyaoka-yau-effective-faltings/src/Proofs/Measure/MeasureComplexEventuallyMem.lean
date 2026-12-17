import Proofs.Measure.MeasureMvpolyComplex6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5777

theorem complex_frequently_mem_lem (n : ℕ) (O : Set (AuxStruct22 (n + 1))) (hO : IsOpen O) (aux_sym_8036 : O.Nonempty) :
    ∃ᶠ L in aux_sym_51 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := aux_sym_8036
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := aux_sym_8036
    have hA : IsOpen {a : AuxStruct22 (n + 2) | aux_sym_38 a (Fin.tail ξ) ∈ O} :=
      hO.preimage (complex_deriv_lem_71 _).continuous
    have hpos : volume {a : AuxStruct22 (n + 2) | aux_sym_38 a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, aux_eq_lem_10412]⟩).ne'
    intro h
    simp only [aux_sym_51, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (aux_sym_38 a ⁻¹' O) (hO.preimage (complex_deriv_lem_17 a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, sum_of_complex_lem_17] at hs
    exact hL ⟨s, hs⟩

theorem aux_lem_20903 (n : ℕ) : (aux_sym_51 n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((complex_frequently_mem_lem n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem eventually_eq_zero_lem_2 (n : ℕ) : ∀ᶠ L in aux_sym_51 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [aux_sym_51, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end AuxNs5777

end aux_sym_5167.aux_sym_7962.AuxNs362
