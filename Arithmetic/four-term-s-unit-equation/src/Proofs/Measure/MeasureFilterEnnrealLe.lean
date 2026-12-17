module

public import Proofs.Measure.MeasurableMeasureIntegrableEq13
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_3372 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂aux_decl_825 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      aux_eq_lem_4120, aux_eq_lem_1601, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem aux_eq_lem_7538 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x.aux_decl_3 = y.aux_decl_3 := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[aux_decl_825 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_lem_87 x y) (integrable_lem_50 x y) (aux_le_lem_3372 h)]
    refine le_antisymm (integral_mono_ae (integrable_lem_87 x y) (integrable_lem_50 x y) (aux_le_lem_3372 h)) ?_
    rwa [← integral_eq_lem_109, ← integral_eq_lem_87]
  rw [← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y]
  exact Measure.map_congr eq

theorem aux_le_lem_1601 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [aux_lem_27740, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem aux_eq_lem_15765 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.aux_sym_181 ≤ x.aux_sym_181 + y.aux_sym_181) : z.aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [← aux_eq_lem_12986, aux_eq_lem_7538 (aux_le_lem_1601 h) (by rwa [aux_eq_lem_2289])]

end aux_sym_6440
end aux_sym_4249
