module

public import Proofs.Matrix.MatrixFilterEnnreal2
import Proofs.Topology.FilterEnnrealNnrealNonempty4
import Proofs.Matrix.MatrixEnnrealNnreal19
import Proofs.Measure.MeasurableMeasureIntegrable126

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open MeasureTheory
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrable_integral_eq_of_finset_lem (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I : Finset auxDef_9505}
    (A : MatrixExpFinsetStruct r I) (s : aux_sym_10109 auxDef_9505 σ κ) (hs : s.AuxNs91 (AuxNs2717 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    auxDef_1352 r s a = ∫ β, a * Real.exp (a * β) *
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := AuxNs1445.aux_nonempty_lem_31 A.r
  have hx : ∀ i, AuxNs2717 I (s.x i) := hs.1
  obtain ⟨hi, aux_sym_6589⟩ := AuxNs4112.aux_sym_2154 ρ' (s.v.map (↑)) s.β h hx ha
  simp only [AuxNs4112.of_matrix_lem_111 m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [auxDef_1352, ← A.agree (fun _ : σ => (⟨aux_sym_1917.aux_sym_256, 0⟩ : Tag (aux_sym_1917 auxDef_9505)))
      (fun i => ⟨aux_decl_870 (s.x i) a, a * s.β i⟩) _ (fun _ => of_finset_lem_146 I) fun i => (hx i).aux_decl_870 a]
    exact aux_sym_6589

theorem tendsto_nhds_of_finset_lem_5 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I : Finset auxDef_9505}
    (A : MatrixExpFinsetStruct r I) (s : aux_sym_10109 auxDef_9505 σ κ) (hs : s.AuxNs91 (AuxNs2717 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (auxDef_1352 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integralCardDef m.F s)) := by
  set f := fun β => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => aux_sym_3844.aux_le_lem_1915 <| iSup_mono fun i =>
    AuxStruct26.Sub.aux_lem_25864 _ ((m.F _).anti (by linarith))
  have top : aux_sym_3844.aux_sym_6360 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [aux_sym_3844.aux_eq_lem_930, h.aux_sym_127 m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.aux_sym_127 - aux_sym_3844.aux_sym_6360 (x.step (β - t))) (Set.Iio 0) := by
    have := ((AuxNs4112.integrable_lem_44 x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ aux_sym_3844.aux_le_lem_1915 le_top)), ← top]
    exact AuxNs4112.sum_le_of_matrix_lem_25 s.v _ e he
  convert AuxNs4112.integral_tendsto_lt_of_measurable_lem anti.measurable (fun β => aux_sym_3844.aux_le_lem_9167 _)
    (fun β => top ▸ aux_sym_3844.aux_le_lem_1915 le_top) (fun a ha => (integrable_integral_eq_of_finset_lem h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [integralCardDef, Finite.of_fintype, dite_true, hf]
  congr!

end aux_sym_4249.AuxNs65
