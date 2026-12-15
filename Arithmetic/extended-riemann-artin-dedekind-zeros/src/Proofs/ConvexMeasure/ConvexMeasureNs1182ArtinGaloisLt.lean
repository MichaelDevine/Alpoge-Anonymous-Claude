module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ConvexMeasureNs606ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs626ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def artin_galois_lt_of_sum_lem {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem convex_measure_eq_zero_lem_896 {ι : Type} (p : ι → w.A.M.F) : artin_galois_lt_of_sum_lem [] p = 0 := rfl

theorem convex_measure_eq_zero_lem_456 {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : artin_galois_lt_of_sum_lem (a :: l) p = p a ⊞₂ artin_galois_lt_of_sum_lem l p := rfl

theorem convex_measure_eq_zero_lem_232 {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).integrable_integral_eq_of_tendsto_lem = 0) :
    (artin_galois_lt_of_sum_lem l p).integrable_integral_eq_of_tendsto_lem = 0 := by
  induction l with
  | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | cons a l ih =>
    rw [convex_measure_eq_zero_lem_456, FilteredRingGrading.convex_measure_eq_lem_1062, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem convex_measure_prop_lem_218 {ι Γ : Type} (Z : towerBound → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, ConvexMeasureConeNs2 Z (p i)) :
    ConvexMeasureConeNs2 Z (artin_galois_lt_of_sum_lem l p) :=
  ArtinDedekindLSeries.ConvexMeasureNs606.artin_galois_prop_lem_182 Z p l hp

theorem core_arithmetic_eq_zero_lem_778 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : x'.integrable_integral_eq_of_tendsto_lem = 0) (fx : ConvexMeasureConeNs2 Z x) (fx' : ConvexMeasureConeNs2 Z x') (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z' y) (h_eq_hyp_1952 : ConvexMeasureConeNs2 Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h (convex_measure_eq_lem_3976 hx) (convex_measure_eq_lem_3976 hx')
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, hx', add_zero])) fx fx' polynomial_rings_eq_lem_7266 h_eq_hyp_1952).2.2

theorem convex_measure_eq_lem_1762 {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.integrable_integral_eq_of_tendsto_lem = 0) (fx : ConvexMeasureConeNs2 Z x) (polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 Z' y) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  have h0 : (0 : w.A.M.F).integrable_integral_eq_of_tendsto_lem = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_854
  have h1 := (convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) h (convex_measure_eq_lem_3976 hx) (convex_measure_eq_lem_3976 h0)
    (convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx, h0, add_zero])) fx (Chain2.zmod_eventually_lem_12 Z) polynomial_rings_eq_lem_7266 (Chain2.zmod_eventually_lem_12 Z')).1
  rw [convex_measure_eq_lem_2852] at h1
  simpa [norm_integral_eq_of_measurable_lem] using h1

theorem convex_measure_eq_lem_2262 {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).integrable_integral_eq_of_tendsto_lem = 0)
    (core_arithmetic_prop_lem_2620 : ∀ i ∈ l, c i → ConvexMeasureConeNs2 Z (p i)) (hout : ∀ i ∈ l, ¬ c i → ConvexMeasureConeNs2 Z' (p i)) :
    artin_galois_lt_of_sum_lem l p = artin_galois_lt_of_sum_lem (l.filter fun i => decide (c i)) p ⊞₂ artin_galois_lt_of_sum_lem (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [convex_measure_eq_zero_lem_896, convex_measure_eq_lem_2852]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).integrable_integral_eq_of_tendsto_lem = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have h_le_hyp_178 : ∀ i ∈ l, c i → ConvexMeasureConeNs2 Z (p i) := fun i hi => core_arithmetic_prop_lem_2620 i (List.mem_cons_of_mem a hi)
    have h_step_hyp_29002 : ∀ i ∈ l, ¬ c i → ConvexMeasureConeNs2 Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have matrix_eq_lem_588 : (artin_galois_lt_of_sum_lem (l.filter fun i => decide (c i)) p).integrable_integral_eq_of_tendsto_lem = 0 :=
      convex_measure_eq_zero_lem_232 _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : ConvexMeasureConeNs2 Z (artin_galois_lt_of_sum_lem (l.filter fun i => decide (c i)) p) :=
      convex_measure_prop_lem_218 Z _ p fun i hi => h_le_hyp_178 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have matrix_eq_lem_224 : ConvexMeasureConeNs2 Z' (artin_galois_lt_of_sum_lem (l.filter fun i => !decide (c i)) p) :=
      convex_measure_prop_lem_218 Z' _ p fun i hi => h_step_hyp_29002 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [convex_measure_eq_zero_lem_456, ih hm' h_le_hyp_178 h_step_hyp_29002]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, convex_measure_eq_zero_lem_456]
      have e := core_arithmetic_eq_zero_lem_778 h (hm a List.mem_cons_self) matrix_eq_lem_588 (core_arithmetic_prop_lem_2620 a List.mem_cons_self hc) hfc
        (Chain2.zmod_eventually_lem_12 Z') matrix_eq_lem_224
      simpa only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, convex_measure_eq_zero_lem_456]
      have e := core_arithmetic_eq_zero_lem_778 h FilteredRingGrading.convex_measure_eq_zero_lem_854 matrix_eq_lem_588 (Chain2.zmod_eventually_lem_12 Z) hfc
        (hout a List.mem_cons_self hc) matrix_eq_lem_224
      simpa only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] using e

theorem convex_measure_mem_lem_84 {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (h_mem_hyp_2428 : ∀ k, towerBound → A k) (h_step_hyp_16086 : ∀ k, towerBound → B k) (hind : ∀ k, Indep (h_mem_hyp_2428 k) (h_step_hyp_16086 k))
    (hm : ∀ i, (p i).integrable_integral_eq_of_tendsto_lem = 0) (core_arithmetic_prop_lem_2620 : ∀ k i, b i = k → ConvexMeasureConeNs2 (h_mem_hyp_2428 k) (p i))
    (hout : ∀ k i, b i ≠ k → ConvexMeasureConeNs2 (h_step_hyp_16086 k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      artin_galois_lt_of_sum_lem l p = artin_galois_lt_of_sum_lem K fun k => artin_galois_lt_of_sum_lem (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have h_le_hyp_14978 : k ∉ K := (List.nodup_cons.mp hK).1
    rw [convex_measure_eq_lem_2262 l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => core_arithmetic_prop_lem_2620 k i hi)
      (fun i _ hi => hout k i hi), convex_measure_eq_zero_lem_456]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold artin_galois_lt_of_sum_lem
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have coeff_ne_zero_of_val_lem : k' ≠ k := fun h => h_le_hyp_14978 (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, coeff_ne_zero_of_val_lem]
      · simp [h]
    rw [List.filter_filter, hq]

theorem convex_measure_eq_lem_5470 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : artin_galois_lt_of_sum_lem l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [convex_measure_eq_zero_lem_456, convex_measure_eq_zero_lem_456, convex_measure_eq_zero_lem_896, convex_measure_eq_lem_2852]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact convex_measure_eq_lem_5090 _ _
  · exact absurd rfl hxy

theorem convex_measure_eq_lem_772 {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : artin_galois_lt_of_sum_lem l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [convex_measure_eq_zero_lem_456, convex_measure_eq_zero_lem_896, convex_measure_eq_lem_2852]

theorem convex_measure_eq_zero_lem_440 {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : artin_galois_lt_of_sum_lem l p = artin_galois_lt_of_sum_lem l q := by
  unfold artin_galois_lt_of_sum_lem
  rw [List.map_congr_left h]

theorem convex_measure_eq_lem_5742 {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : towerBound → ∀ k, Γ k} (hX : MatrixLinearNs1134 X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).integrable_integral_eq_of_tendsto_lem = 0)
    (hf : ∀ k, ConvexMeasureConeNs2 (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → norm_integral_eq_of_measurable_lem (artin_galois_lt_of_sum_lem l q) ^ 2 = (l.map fun k => norm_integral_eq_of_measurable_lem (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [convex_measure_eq_zero_lem_896, norm_integral_eq_of_measurable_lem]
  | cons a l ih =>
    intro hl
    have matrix_linear_ne_zero_lem_686 : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.piSplitAt a Γ)) X hX
    have hind := MatrixLinearNs1134.mvpoly_poly_val_le_lem hsplit
    have hfl : ConvexMeasureConeNs2 (fun o (β : {β // β ≠ a}) => X o β) (artin_galois_lt_of_sum_lem l q) := by
      apply convex_measure_prop_lem_218
      intro k hk
      have hka : k ≠ a := fun h => matrix_linear_ne_zero_lem_686 (h ▸ hk)
      refine ConvexMeasureConeNs2.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [convex_measure_eq_zero_lem_456, convex_measure_eq_lem_1762 hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end ArtinDedekindLSeries.ConvexMeasureNs1182
