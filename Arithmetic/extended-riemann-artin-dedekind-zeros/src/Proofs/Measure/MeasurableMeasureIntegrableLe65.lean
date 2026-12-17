module

public import Proofs.Measure.MeasurableMeasureIntegrable63
public import Proofs.Measure.MeasureTendstoNhdsLe6

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_735 (x : aux_sym_6440 L) (S T : L) :
    aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 T) x ≤ aux_sym_6129 (aux_sym_294 (S ⊔ T)) x + aux_sym_6129 (aux_sym_294 (S ⊓ T)) x := by
  have i := fun U : L => integrable_le_lem_2 U x
  simp only [integral_le_lem_47]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := AuxStruct315.aux_le_lem_10552 (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [AuxStruct315.aux_sym_4634 (L := L) S T]

theorem dist_eq_lem_95 (S T : L) : dist (aux_sym_294 S) (aux_sym_294 T) = √(AuxStruct315.aux_decl_247 S T) := by
  rw [← dist_eq_lem_60, Real.sqrt_sq dist_nonneg]

theorem aux_le_lem_3639 (S T : L) (x : aux_sym_6440 L) :
    |aux_sym_6129 (aux_sym_294 S) x - aux_sym_6129 (aux_sym_294 T) x| ≤ aux_sym_2804 x * √(AuxStruct315.aux_decl_247 S T) := by
  rw [aux_sym_876 (aux_sym_294 S), aux_sym_876 (aux_sym_294 T), ← dist_eq_lem_95]
  exact aux_le_lem_3977 x _ _

theorem aux_le_lem_855 (S : L) {x y : aux_sym_6440 L} (h : x ≤ y) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_6129 (aux_sym_294 S) y := by
  rw [integral_le_lem_47, integral_le_lem_47]
  exact integral_mono (integrable_le_lem_2 S x) (integrable_le_lem_2 S y) fun a =>
    sub_le_sub_right (AuxStruct315.aux_le_lem_5883 (inf_le_inf_left S (h a))) _

theorem aux_eq_lem_3528 {x y : aux_sym_6440 L} (h : x ≤ y) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y := by
  have key := measure_of_integrable_integral_lem (integrable_le_lem_2 ⊤ x) (integrable_le_lem_2 ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (AuxStruct315.aux_le_lem_5883 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← integral_le_lem_47, ← integral_le_lem_47, aux_eq_lem_4633, aux_eq_lem_4633])
  exact aux_sym_6440.ext (funext fun a => AuxStruct315.aux_eq_lem_1841 (h a) (eq_of_measure_tendsto_lem
    (key.mono fun a ha => by simpa using ha) (tendsto_nhds_lem_297 x a)
    (tendsto_nhds_lem_297 y a)).ge)

private theorem aux_le_lem_1801 (x : aux_sym_6440 L) (S : L) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_6129 (aux_sym_294 (x.step 0)) x ∧
    (aux_sym_6129 (aux_sym_294 (x.step 0)) x ≤ aux_sym_6129 (aux_sym_294 S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), AuxStruct315.aux_le_lem_5883 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), AuxStruct315.aux_le_lem_5883 inf_le_right]
  rw [integral_le_lem_47, integral_le_lem_47]
  refine ⟨integral_mono (integrable_le_lem_2 _ x) (integrable_le_lem_2 _ x) hle,
    fun h => ?_⟩
  have hae := measure_of_integrable_integral_lem (integrable_le_lem_2 S x) (integrable_le_lem_2 _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (AuxStruct315.aux_eq_lem_1841 inf_le_left (le_of_tendsto_nhds_lem_16
    (hae.mono fun b hb aux_sym_989 => by simpa [aux_sym_989.le, inf_eq_left.2 (x.anti aux_sym_989.le)] using hb.ge)
    tendsto_const_nhds (tendsto_nhds_lem_121 S x 0)))

theorem aux_le_lem_4153 (x : aux_sym_6440 L) (a : ℝ) (S : L) :
    aux_sym_6129 (aux_sym_294 S) x - a * val S ≤ aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ∧
    (aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ≤ aux_sym_6129 (aux_sym_294 S) x - a * val S → S ≤ x.step a) := by
  simpa [aux_eq_lem_12527, aux_eq_lem_8348, sub_eq_add_neg] using aux_le_lem_1801 (x.aux_sym_366 (-a)) S

theorem integral_le_lem_15 {x y : aux_sym_6440 L} (h : ∀ a, 0 ≤ aux_sym_6129 (aux_sym_294 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.aux_decl_3 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).aux_decl_3 := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [aux_eq_lem_12986, ← aux_eq_lem_11641 x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have aux_sym_7635 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (aux_decl_825 x y) :=
    ((integrable_lem_87 x y).sub (integrable_const c)).pos_part
  have aux_sym_4725 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (aux_decl_825 x y) :=
    (integrable_lem_50 x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂aux_decl_825 x y
      ≤ ∫ p, max (p.1 - c) 0 ∂aux_decl_825 x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂aux_decl_825 x y :=
        le_add_of_nonneg_right (by rw [← integral_le_lem_12]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂aux_decl_825 x y :=
        (integral_add aux_sym_7635 aux_sym_4725).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂aux_decl_825 x y := integral_mono (aux_sym_7635.add aux_sym_4725)
        (((integrable_lem_87 x y).add (integrable_lem_50 x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end aux_sym_4249.aux_sym_6440.AuxNs820
