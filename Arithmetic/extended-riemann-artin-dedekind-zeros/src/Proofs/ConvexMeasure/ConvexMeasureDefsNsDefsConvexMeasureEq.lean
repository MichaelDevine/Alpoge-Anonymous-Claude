module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ConvexMeasureNs1828ConvexMeasureMem
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def convex_measure_eq_lem_120 {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def IsAbsIffPred10 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : ConvexMeasureNs1988 w Γ := convex_measure_prop_lem_130 c (convex_measure_eq_lem_120 f) mvpoly_poly_eq_lem_20

def log_card_sum_le_lem (t : ℕ → ConvexMeasureNs1988 w Γ) : ℕ → ConvexMeasureNs1988 w Γ
  | 0 => mvpoly_poly_eq_lem_20
  | n + 1 => add (log_card_sum_le_lem t n) (t n)

private theorem convex_measure_iff_lem_246 {Θ : Type} (f : Γ → Θ) (a b : Γ) : convex_measure_eq_lem_120 f a = convex_measure_eq_lem_120 f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ convex_measure_eq_lem_120 f b := by
      rw [← h]
      simp [convex_measure_eq_lem_120]
    simpa [convex_measure_eq_lem_120] using ha
  · intro h
    ext x
    simp [convex_measure_eq_lem_120, h]

private theorem artin_galois_eq_lem_2822 {Θ witt_fld : Type} (Z : towerBound → Θ) (Z' : towerBound → witt_fld)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z' :=
  convex_measure_eq_lem_5488 (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem convex_measure_eq_lem_1134 {𝒦 : Set w.A.M.F} (h_step_hyp_13302 : CoreArithmeticNs488 𝒦) (t : ℕ → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (log_card_sum_le_lem t n).Y X = core_arithmetic_prop_lem_1546 (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, convex_measure_eq_zero_lem_830]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, convex_measure_eq_lem_5106 h_step_hyp_13302 (by simp) hmem]
    show (log_card_sum_le_lem t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, convex_measure_eq_lem_5090]

theorem convex_measure_prop_lem_1630 {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : towerBound → Γ) :
    (IsAbsIffPred10 (w := w) c f).Y X = c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => convex_measure_eq_lem_120 f (X o)) = _
  rw [convex_measure_eq_lem_2438, artin_galois_eq_lem_2822 (fun o => convex_measure_eq_lem_120 f (X o)) (fun o => f (X o)) (fun ω ω' => convex_measure_iff_lem_246 f _ _)]

theorem convex_measure_prop_of_bij_card_lem_2 {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → ConvexMeasureNs1988 w Γ} {y : ℕ → ConvexMeasureNs1988 w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (log_card_sum_le_lem t n) (log_card_sum_le_lem y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact core_arithmetic_le_lem_86 (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section MatrixLinearTransportNs

variable {Γ Φ : Type} [Fintype Γ]

private def IsConvexMeasureIffPred12 {m : ℕ} (v : Node2) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then IsAbsLePred v (fun l => x (p.1, l)) p.2 else 0

private theorem convex_measure_iff_lem_182 {m : ℕ} (v : Node2) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    IsConvexMeasureIffPred12 v i x = IsConvexMeasureIffPred12 v i y ↔ IsConvexMeasureLePred98 v i x = IsConvexMeasureLePred98 v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [IsConvexMeasureIffPred12, p.2.2, IsConvexMeasureLePred98] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [IsConvexMeasureIffPred12, hp, IsConvexMeasureLePred98] using h'
    · simp [IsConvexMeasureIffPred12, hp]

private theorem convex_measure_eq_lem_1280 {m : ℕ} (v : Node2) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : IsConvexMeasureIffPred12 v j x = IsConvexMeasureIffPred12 v j y) : IsConvexMeasureIffPred12 v i x = IsConvexMeasureIffPred12 v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [IsConvexMeasureIffPred12, hp, hp.trans hij] using h'
  · simp [IsConvexMeasureIffPred12, hp]

omit [Fintype Γ] in
private theorem convex_measure_eq_lem_976 {m : ℕ} (v : Node2) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureIffPred12 v i (T (X o))) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (T (X o))) :=
  artin_galois_eq_lem_2822 _ _ fun _ _ => convex_measure_iff_lem_182 v i _ _

theorem convex_measure_prop_lem_1174 (m : ℕ) (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    MatrixLinearExpansionNs (convexMeasureDef_10 (w := w) m v T) (log_card_sum_le_lem (fun i => IsAbsIffPred10 1 fun a => IsConvexMeasureLePred98 v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828.convex_measure_mem_lem_30 (w := w) X hX (fun i a => IsConvexMeasureIffPred12 v i (T a))
    (fun i j hij a b h => convex_measure_eq_lem_1280 v hij h)
  have hF : ∀ i, IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← convex_measure_eq_lem_976]
    exact hmem i
  have h1 : (convexMeasureDef_10 (w := w) m v T).Y X =
      core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 v i (T (X o))) := rfl
  rw [h1, convex_measure_eq_lem_1134 h_step_hyp_13302 _ X _ m fun i _ => ⟨by simp only [convex_measure_prop_lem_1630, one_smul], hF i⟩]
  exact (dist_self _).le

theorem convex_measure_prop_lem_1038 {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 ((m - k : ℕ) : ℝ≥0) id (convexMeasureDef_10 (w := w) k (some s) T))
      (log_card_sum_le_lem (fun i => if i < k then IsAbsIffPred10 1 (fun a => IsConvexMeasureLePred98 (some s) i (T a)) else IsAbsIffPred10 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828.convex_measure_mem_lem_30 (w := w) X hX
    (fun i a => if i < k then (Sum.inl (IsConvexMeasureIffPred12 (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact convex_measure_eq_lem_1280 _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [artin_galois_eq_lem_2822 (fun o => (Sum.inl (IsConvexMeasureIffPred12 (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => IsConvexMeasureLePred98 (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (convex_measure_iff_lem_182 _ _ _ _))] at h'
  have h_mem_hyp_92 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [artin_galois_eq_lem_2822 (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X with hu
  have h_mem_hyp_1312 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact h_mem_hyp_92
  have h1 : (convex_measure_prop_lem_130 ((m - k : ℕ) : ℝ≥0) id (convexMeasureDef_10 (w := w) k (some s) T)).Y X =
      core_arithmetic_prop_lem_1546 (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := rfl
  have h2 := convex_measure_eq_lem_1134 h_step_hyp_13302 (fun i => if i < k then IsAbsIffPred10 1 (fun a => IsConvexMeasureLePred98 (some s) i (T a))
      else IsAbsIffPred10 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, convex_measure_prop_lem_1630, one_smul]
        · simp only [hu, hi, ite_false, convex_measure_prop_lem_1630, one_smul]
          rfl, h_mem_hyp_1312 i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : core_arithmetic_prop_lem_1546 (Finset.range k) u = core_arithmetic_prop_lem_1546 (Finset.range k) p := convex_measure_eq_lem_5068 fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : core_arithmetic_prop_lem_1546 (Finset.Ico k m) u = core_arithmetic_prop_lem_1546 (Finset.Ico k m) fun _ => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X :=
    convex_measure_eq_lem_5068 fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, CoreArithmeticNs488.core_arithmetic_eq_of_disjoint_lem_6 h_step_hyp_13302 hdisj fun i _ => h_mem_hyp_1312 i, e1, e2, card_eq_lem_654, Nat.card_Ico]
  exact (dist_self _).le

theorem convex_measure_prop_lem_554 {k m : ℕ} (artin_galois_eq_lem_8704 : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 0 id (convexMeasureDef_10 (w := w) k none T))
      (log_card_sum_le_lem (fun i => if i + k < m then mvpoly_poly_eq_lem_20 else IsAbsIffPred10 1 fun a => IsConvexMeasureLePred98 none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828.convex_measure_mem_lem_30 (w := w) X hX (fun i a => IsConvexMeasureIffPred12 none i (T a))
    (fun i j hij a b h => convex_measure_eq_lem_1280 none hij h)
  set p : ℕ → w.A.M.F := fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsConvexMeasureLePred98 none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← convex_measure_eq_lem_976]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have h_mem_hyp_1312 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact CoreArithmeticNs488.zero h_step_hyp_13302
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (convex_measure_prop_lem_130 0 id (convexMeasureDef_10 (w := w) k none T)).Y X =
      core_arithmetic_prop_lem_1546 (Finset.range k) p ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := rfl
  have h2 := convex_measure_eq_lem_1134 h_step_hyp_13302 (fun i => if i + k < m then mvpoly_poly_eq_lem_20 else IsAbsIffPred10 1 fun a => IsConvexMeasureLePred98 none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, convex_measure_prop_lem_1630, one_smul], h_mem_hyp_1312 i⟩
  rw [h1, h2, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le artin_galois_eq_lem_8704
  have h3 : core_arithmetic_prop_lem_1546 (Finset.range (k + d)) u = core_arithmetic_prop_lem_1546 (Finset.range k) p := by
    refine CoreArithmeticNs488.core_arithmetic_eq_of_sum_lem_12 h_step_hyp_13302 (fun i _ => h_mem_hyp_1312 i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, convex_measure_eq_zero_lem_128], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end MatrixLinearTransportNs

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs
