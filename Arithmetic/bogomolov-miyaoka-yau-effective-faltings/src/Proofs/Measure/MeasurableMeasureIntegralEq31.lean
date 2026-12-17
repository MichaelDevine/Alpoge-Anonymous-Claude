import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6031

theorem aux_eq_lem_2096 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1))
    (z : AuxStruct22 n) :
    (U.slice a).aux_sym_124 z = U.aux_sym_124 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [aux_sym_2191.aux_sym_124, aux_sym_2191.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem ennreal_sum_of_nnreal_lem {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1))
    (g : X → ℝ≥0∞) (z : AuxStruct22 n) :
    ∑' x : (U.slice a).aux_sym_124 z, g x * ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x)) =
      (∑' x : U.aux_sym_124 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + aux_sym_1914 z) := by
  have h1 : ∑' x : (U.slice a).aux_sym_124 z, g x * ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x)) =
      ∑' x : (U.slice a).aux_sym_124 z, g x * ENNReal.ofReal (1 + aux_sym_1914 z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, aux_eq_lem_2096, ENNReal.tsum_mul_right]

end AuxNs6031

theorem AuxNs6031 : auxDef_7461 := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.aux_sym_124 ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.aux_sym_124 ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).aux_sym_124 z,
    g x * ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => AuxNs6031.ennreal_sum_of_nnreal_lem U a g z) ha

end aux_sym_5167.aux_sym_7962.AuxNs20
