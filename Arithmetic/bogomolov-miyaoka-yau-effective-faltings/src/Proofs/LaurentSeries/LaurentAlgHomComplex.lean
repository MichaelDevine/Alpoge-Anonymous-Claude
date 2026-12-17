import Proofs.Measure.MeasurableMeasureIntegral42
import Proofs.LaurentSeries.LaurentAlgHomSubalgebra
import Proofs.LaurentSeries.LaurentComplexDerivEq
import Proofs.LaurentSeries.LaurentComplexDerivNeZero
import Proofs.Polynomial.PolyLaurentSubalgebraLe3

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5246

open aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633 LaurentAlgHomNs
open AuxNs3344.AuxNs1991.LaurentComplexNs3 AuxNs3344.AuxNs1991.PolyLaurentNs4

private def complexNormDef_25 (s : ℂ) : laurentSubalgebraComplexDef →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then aux_sym_6692 s h.1 h.2 else aux_sym_6692 (1 / 2) (by norm_num) (by norm_num)

private lemma eq_of_complex_dist_lem_7 {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : laurentSubalgebraComplexDef) :
    complexNormDef_25 s y = aux_sym_636 y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [complexNormDef_25, h.1, h.2, eq_of_complex_norm_lem_4]

theorem aux_lem_12260 : AuxNs1991 := by
  refine ⟨laurentSubalgebraComplexDef, complexNormDef_25, fun f hf => of_laurent_complex_lem f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => mem_of_laurent_complex_lem_2 hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun aux_sym_706 => ?_, fun hneg => ?_⟩
  · rw [eq_of_complex_dist_lem_7 hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => LaurentComplexNs.laurent_complex_lem f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [eq_of_complex_dist_lem_7 hs]
    have hd := LaurentComplexNs.laurent_complex_of_norm_lem f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact eq_of_complex_dist_lem_7 ht f
  · have aux_sym_8036 : f.1 ≠ 0 := fun h => aux_sym_706 (Subtype.ext h)
    refine (complex_dist_eq_zero_of_laurent_lem f.2 aux_sym_8036).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← eq_of_complex_dist_lem_7 hs f]
    exact hs0
  · refine (complex_deriv_of_laurent_lem_2 f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact eq_of_complex_dist_lem_7 ⟨hs, h0⟩ f

end aux_sym_5167.aux_sym_7962.AuxNs5246
