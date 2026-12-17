module

public import Proofs.Measure.MeasurableMeasureIntegrable2
public import Proofs.Measure.MeasureTendstoNhdsLe4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_735 (x : aux_sym_6440 L) (S T : L) :
    aux_sym_6129 (aux_sym_294 S) x + aux_sym_6129 (aux_sym_294 T) x ≤ aux_sym_6129 (aux_sym_294 (S ⊔ T)) x + aux_sym_6129 (aux_sym_294 (S ⊓ T)) x := by
  have int := fun U => integrable_le_lem_2 U x
  simp only [integral_le_lem_47]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := AuxStruct315.aux_le_lem_10552 (x.step a) S T
  have h₂ := AuxStruct315.aux_sym_4634 S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem dist_eq_lem_95 (S T : L) : dist (aux_sym_294 S) (aux_sym_294 T) = √(AuxStruct315.aux_decl_247 S T) := by
  rw [← dist_eq_lem_60, Real.sqrt_sq dist_nonneg]

theorem aux_le_lem_3639 (S T : L) (x : aux_sym_6440 L) :
    |aux_sym_6129 (aux_sym_294 S) x - aux_sym_6129 (aux_sym_294 T) x| ≤ aux_sym_2804 x * √(AuxStruct315.aux_decl_247 S T) := by
  rw [aux_sym_876 _ x, aux_sym_876 _ x, ← dist_eq_lem_95]
  exact aux_le_lem_3977 x _ _

private theorem aux_lem_876 (S : L) {x y : aux_sym_6440 L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (aux_sym_5520 (inf_le_inf_left S (h a))) _

theorem aux_le_lem_855 (S : L) {x y : aux_sym_6440 L} (h : x ≤ y) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_6129 (aux_sym_294 S) y := by
  rw [integral_le_lem_47, integral_le_lem_47]
  exact integral_mono (integrable_le_lem_2 S x) (integrable_le_lem_2 S y) (aux_lem_876 S h)

theorem aux_eq_lem_3528 {x y : aux_sym_6440 L} (h : x ≤ y) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y := by
  rw [← aux_eq_lem_4633, ← aux_eq_lem_4633, integral_le_lem_47, integral_le_lem_47] at hm
  have ae := measure_of_integrable_integral_lem (integrable_le_lem_2 ⊤ x) (integrable_le_lem_2 ⊤ y)
    (.of_forall (aux_lem_876 ⊤ h)) hm
  refine aux_eq_lem_550 (Measure.dense_of_ae ae) fun a ha => AuxStruct315.aux_eq_lem_1841 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem aux_le_lem_9501 (x : aux_sym_6440 L) (S : L) : aux_sym_6129 (aux_sym_294 S) x ≤ aux_sym_6129 (aux_sym_294 (x.step 0)) x ∧
    (aux_sym_6129 (aux_sym_294 (x.step 0)) x ≤ aux_sym_6129 (aux_sym_294 S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_le_lem_2 U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (aux_sym_5520 inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (aux_sym_5520 inf_le_right) _
  simp only [integral_le_lem_47]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := measure_of_integrable_integral_lem (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (AuxStruct315.aux_le_lem_4638 (by rw [AuxStruct315.rel]; linarith)).trans (x.anti hbc.le)

theorem aux_le_lem_4153 (x : aux_sym_6440 L) (a : ℝ) (S : L) :
    aux_sym_6129 (aux_sym_294 S) x - a * val S ≤ aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ∧
    (aux_sym_6129 (aux_sym_294 (x.step a)) x - a * val (x.step a) ≤ aux_sym_6129 (aux_sym_294 S) x - a * val S → S ≤ x.step a) := by
  simpa only [aux_eq_lem_12527, aux_eq_lem_8348, aux_sym_3903, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    aux_le_lem_9501 (x.aux_sym_366 (-a)) S

theorem integral_le_lem_15 {x y : aux_sym_6440 L} (h : ∀ a, 0 ≤ aux_sym_6129 (aux_sym_294 (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.aux_decl_3 ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).aux_decl_3 := by
  have aux_sym_2670 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (aux_decl_825 x y) :=
    ((integrable_lem_87 x y).sub (integrable_const c)).pos_part
  have h_step_46634 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (aux_decl_825 x y) :=
    ((integrable_lem_50 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have aux_sym_8160 : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (aux_decl_825 x y) :=
    (((integrable_lem_87 x y).add (integrable_lem_50 x y)).sub (integrable_const c)).pos_part
  rw [aux_eq_lem_12986, ← aux_eq_lem_11641 x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [integral_le_lem_12, ← integral_add aux_sym_2670 h_step_46634]
  refine integral_mono (aux_sym_2670.add h_step_46634) aux_sym_8160 fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end aux_sym_4249.aux_sym_6440.AuxNs820
