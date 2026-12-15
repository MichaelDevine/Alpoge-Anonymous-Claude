module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232)

theorem convex_measure_ne_of_zmod_lem_12 {m : ℕ} (E : towerBound → ZMod m) (V V' : towerBound → ℤ) :
    card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V' ω) ≤ card_abs_prod_le_lem (fun ω => E ω ≠ matrixLinearDef_666 m V ω) + card_abs_prod_le_lem (fun ω => V ω ≠ V' ω) := by
  unfold card_abs_prod_le_lem
  calc CoreArithmeticInjNs2.real {ω | E ω ≠ matrixLinearDef_666 m V' ω} ≤ CoreArithmeticInjNs2.real ({ω | E ω ≠ matrixLinearDef_666 m V ω} ∪ {ω | V ω ≠ V' ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hω
        apply hω
        rw [hc.1]
        simp [matrixLinearDef_666, hc.2]
    _ ≤ CoreArithmeticInjNs2.real {ω | E ω ≠ matrixLinearDef_666 m V ω} + CoreArithmeticInjNs2.real {ω | V ω ≠ V' ω} := measureReal_union_le _ _

theorem convex_measure_prop_of_zmod_lem_218 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (α : σ) : MatrixLinearNs1134 (E α) := by
  have hb : CoreArithmeticNs118 fun t : σ → ZMod m => t α := by
    intro c
    have key : ∀ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Nat.card {t : σ → ZMod m // t α = c} := by
      intro c'
      apply Nat.card_congr
      exact { toFun := fun t => ⟨t.1 + Pi.single α (c - c'), by simp [t.2]⟩
              invFun := fun t => ⟨t.1 - Pi.single α (c - c'), by simp [t.2]⟩
              left_inv := fun t => by ext; simp
              right_inv := fun t => by ext; simp }
    have hsum : ∑ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Fintype.card (σ → ZMod m) := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : σ → ZMod m => t α)
    rw [Finset.sum_congr rfl fun c' _ => key c', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← hsum, mul_comm]
  simpa [Function.comp_def] using hE.comp hb

theorem CombinatoricsGraphNs232.convex_measure_eq_zero_lem_772 (w : CombinatoricsGraphNs232) {ι : Type} (s : Finset ι) (u : ι → w.A.M.F)
    (h : ∀ i ∈ s, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have h' : ∀ i ∈ s.toList, (u i).integrable_integral_eq_of_tendsto_lem = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem convex_measure_eq_zero_lem_460 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι) :
    core_arithmetic_prop_lem_1546 s (fun _ => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2852]

theorem Core.convex_measure_eq_lem_4208 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact c.convex_measure_eq_zero_lem_332
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, c.convex_measure_eq_lem_510, ih]

theorem convex_measure_eq_of_zmod_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : CombinatoricsGraphNs454 E := by
  refine ⟨fun α => (convex_measure_prop_of_zmod_lem_218 hE α).1, fun c => ?_⟩
  have h1 : card_abs_prod_le_lem (fun ω => ∀ α, E α ω = c α) = 1 / Fintype.card (σ → ZMod m) := by
    rw [← hE.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  rw [h1, Finset.prod_congr rfl fun α _ => (convex_measure_prop_of_zmod_lem_218 hE α).2 (c α), Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, one_div_pow]
  push_cast
  rfl

theorem convex_measure_mem_lem_464 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ ι : Type} [DecidableEq σ]
    [DecidableEq ι] {K : Set X} (hK : CoreArithmeticNs488 K) (u : σ → X) (hu : ∀ α, u α ∈ K) (e : ι → σ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → core_arithmetic_prop_lem_1546 s (fun i => u (e i)) = core_arithmetic_prop_lem_1546 (s.image e) u := by
  have hF : ∀ t : Finset σ, MatrixLinearNs2036.ConvexMeasureFlatNs2 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hF' : ∀ t : Finset ι, MatrixLinearNs2036.ConvexMeasureFlatNs2 t (fun i => u (e i)) := fun t => ⟨K, hK, fun i _ => hu _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [MatrixLinearNs2036.convex_measure_eq_zero_lem_830]
  | insert a s ha ih =>
    intro he
    have matrix_linear_eq_zero_lem_1192 : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
    have h_dvd_hyp_70 : e a ∉ s.image e := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj h_ne_hyp_46
      exact ha ((he j (by simp [hj]) a (by simp) h_ne_hyp_46) ▸ hj)
    rw [(hF' _).matrix_linear_prop_lem_14 ha, Finset.image_insert, (hF _).matrix_linear_prop_lem_14 h_dvd_hyp_70, ih matrix_linear_eq_zero_lem_1192]

theorem card_eq_zero_lem_10 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} [DecidableEq σ]
    {K : Set X} (hK : CoreArithmeticNs488 K) (u : σ → X) (hu : ∀ α, u α ∈ K) :
    ∀ (n : ℕ) (t t' : Finset σ), (t \ t').card = n → t' ⊆ t → (∀ i ∈ t, i ∉ t' → u i = 0) →
      core_arithmetic_prop_lem_1546 t u = core_arithmetic_prop_lem_1546 t' u := by
  have hF : ∀ t : Finset σ, MatrixLinearNs2036.ConvexMeasureFlatNs2 t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  intro n
  induction n with
  | zero =>
    intro t t' hc hs _
    have h0 : t \ t' = ∅ := Finset.card_eq_zero.mp hc
    have : t = t' := by
      apply le_antisymm _ hs
      intro i hi
      by_contra h
      have : i ∈ t \ t' := Finset.mem_sdiff.mpr ⟨hi, h⟩
      simp [h0] at this
    rw [this]
  | succ n ih =>
    intro t t' hc hs h0
    obtain ⟨a, ha⟩ : (t \ t').Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha
    rw [(hF t).erase ha.1, h0 a ha.1 ha.2, convex_measure_eq_lem_2438]
    apply ih
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => ha.2 (h ▸ hi), hs hi⟩
    · intro i hi hi'
      exact h0 i (Finset.mem_of_mem_erase hi) hi'

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_46 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    core_arithmetic_prop_lem_1546 s (fun i => w.cone_2 P n (a (e i)) (E (e i))) = core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [CombinatoricsGraphNs232.cone_2, dif_pos h7]
    rw [← Core.convex_measure_eq_lem_4208, ← Core.convex_measure_eq_lem_4208]
    congr 1
    have h_eq_hyp_4118 := convex_measure_prop_of_zmod_lem_218 hE
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 (convex_measure_eq_of_zmod_lem_4 hE) (x := fun α => primeZmodDef_20 (w.sys P h7) n (a α) (E α))
      fun α => ⟨(AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).coreArithmeticDef_824 _ (h_eq_hyp_4118 α),
        (AnalyticZeroFree.Cone.convex_measure_eq_lem_180 (w.sys P h7) (ha α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)⟩
    rw [convex_measure_mem_lem_464 hK _ hmem e s he]
    symm
    apply card_eq_zero_lem_10 hK _ hmem _ _ _ rfl (Finset.subset_univ _)
    intro α _ hα
    have hα' : ∀ i ∈ s, e i ≠ α := fun i hi h => hα (Finset.mem_image.mpr ⟨i, hi, h⟩)
    show primeZmodDef_20 (w.sys P h7) n (a α) (E α) = 0
    rw [ha0 α hα']
    exact AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 (w.sys P h7) (h_eq_hyp_4118 α)
  · simp only [CombinatoricsGraphNs232.cone_2, dif_neg h7]
    rw [convex_measure_eq_zero_lem_460, convex_measure_eq_zero_lem_460]

theorem convex_measure_lt_lem_108 (sc : CoreArithmeticNs3364) :
    (sc.G + sc.G + 2000 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.prop_fld_1558
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  have hG : 100 ≤ G := hT.trans h_step_hyp_47444
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_le_hyp_12298 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have h_le_hyp_11866 : (10 : ℝ) ^ 34 ≤ G ^ 17 := by
    calc (10 : ℝ) ^ 34 = 100 ^ 17 := by norm_num
      _ ≤ G ^ 17 := pow_le_pow_left₀ (by norm_num) hG 17
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have hnum : (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) ≤ 128004 * G ^ 3 / e := by
    have h_dvd_hyp_98 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
    rw [h_dvd_hyp_98]
    have h_step_hyp_26470 : 2 * G ≤ 2 * G ^ 2 / e := by
      rw [le_div_iff₀ he]; nlinarith
    have : 2000 * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 64000 * G ^ 2 / e := by
      rw [show 2000 * (G + e / 2) * (8 * (G + e / 2) / e) = 16000 * (G + e / 2) ^ 2 / e by ring]
      apply div_le_div_of_nonneg_right _ he.le
      nlinarith
    calc (G + G + 2000 * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ (2 * G ^ 2 / e + 64000 * G ^ 2 / e) * (2 * G) := by
          apply mul_le_mul _ hS2 hS.le (by positivity); linarith
      _ = 128004 * G ^ 3 / e := by ring
  have hrhs : 128004 * G ^ 3 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have : 128004 * G ^ 3 < 72 / 5 * G ^ 20 := by
      have h3 : 0 < G ^ 3 := by positivity
      have : G ^ 20 = G ^ 3 * G ^ 17 := by ring
      rw [this]; nlinarith
    nlinarith
  have h_lt_hyp_2038 := hS
  calc (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4)))
      = (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ h_lt_hyp_2038]; linarith

end AnalyticZeroFree
