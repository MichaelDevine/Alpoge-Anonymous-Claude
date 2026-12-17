module

public import Proofs.Matrix.MatrixFilterNorm2
import Proofs.Topology.FilterEnnrealNnrealNonempty2
import Proofs.Matrix.MatrixEnnrealNnreal8
import Proofs.Measure.MeasurableMeasureIntegrable33

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open MeasureTheory
variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrable_integral_eq_of_finset_lem (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I : Finset auxDef_9505} (A : MatrixExpFinsetStruct r I)
    (s : aux_sym_10109 auxDef_9505 σ κ) (hs : s.AuxNs91 (AuxNs2717 I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun β => Real.exp (a * β) * aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    auxDef_1352 r s a = ∫ β, a * Real.exp (a * β) * aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.aux_nonempty_lem_31
  obtain ⟨hi, e⟩ := AuxNs4112.aux_sym_2154 ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [AuxNs4112.of_matrix_lem_111 m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨aux_decl_870 (s.x i) a, a * s.β i⟩) _ (fun _ => of_finset_lem_146 I)
      fun i => (hs.1 i).aux_decl_870 a).symm

theorem tendsto_nhds_of_finset_lem_5 (h : AuxNs2687 r) {ρ : AuxNs2179 r} (m : AuxStruct305 ρ) {I : Finset auxDef_9505} (A : MatrixExpFinsetStruct r I)
    (s : aux_sym_10109 auxDef_9505 σ κ) (hs : s.AuxNs91 (AuxNs2717 I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) * (L * (Real.log (auxDef_1352 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integralCardDef m.F s)) := by
  set f := fun β => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have deg : integralCardDef m.F s = ∫ β, (f β - if β < 0 then (Fintype.card σ : ℝ) else 0) := by
    rw [integralCardDef, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top : aux_sym_3844.aux_sym_6360 (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [aux_sym_3844.aux_eq_lem_930, h.aux_sym_127 m, mul_one]
  have anti : Antitone f := fun β β' hβ =>
    aux_sym_3844.aux_le_lem_1915 (iSup_mono fun i => AuxNs4112.aux_lem_25864 _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le : ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ aux_sym_3844.aux_le_lem_1915 le_top
  choose e he using hs.2
  rw [deg]
  refine AuxNs4112.integral_tendsto_lt_of_measurable_lem anti.measurable (fun _ => aux_sym_3844.aux_le_lem_9167 _) le
    (fun a ha => (integrable_integral_eq_of_finset_lem h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail : ∀ j, IntegrableOn (fun β => m.W.N.aux_sym_127 - aux_sym_3844.aux_sym_6360 ((m.F (s.x (e j))).step (β - s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (AuxNs4112.integrable_lem_44 (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact AuxNs4112.sum_le_of_matrix_lem_25 s.v _ e he

end aux_sym_4249.AuxNs65
