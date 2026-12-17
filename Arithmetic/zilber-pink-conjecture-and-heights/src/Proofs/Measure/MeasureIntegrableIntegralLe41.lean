module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_3372 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 := by
  have hq : ∀ q : ℚ, aux_decl_825 x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), aux_eq_lem_11844, AuxStruct315.aux_sym_7315 (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem aux_eq_lem_7538 {x y : aux_sym_6440 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.aux_sym_181 ≤ x.aux_sym_181) :
    x.aux_decl_3 = y.aux_decl_3 := by
  have hle : ∀ᵐ p ∂aux_decl_825 x y, 0 ≤ p.2 - p.1 := (aux_le_lem_3372 h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (aux_decl_825 x y) :=
    (integrable_lem_50 x y).sub (integrable_lem_87 x y)
  have h0 : ∫ p, (p.2 - p.1) ∂aux_decl_825 x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (integrable_lem_50 x y) (integrable_lem_87 x y), ← integral_eq_lem_109, ← integral_eq_lem_87]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem aux_le_lem_1601 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [aux_lem_27740, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem aux_eq_lem_15765 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.aux_sym_181 ≤ x.aux_sym_181 + y.aux_sym_181) : z.aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [← aux_eq_lem_12986]
  exact (aux_eq_lem_7538 (aux_le_lem_1601 h) (by rwa [aux_eq_lem_2289])).symm

end aux_sym_6440
end aux_sym_4249
