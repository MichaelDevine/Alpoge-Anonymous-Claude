module

public import Proofs.ArtinGalois.CoreArithmeticNs154AbsLe1426
public import Proofs.CoreArithmetic.CoreArithmeticNs154Measurable6

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') {ϱ : ℕ}

def IsCoreArithmeticMemPred28 (ϱ f : ℕ) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 K p) M) (i : ℕ) : ℝ :=
  IsCardSumLePred6 (fun n => (convexMeasureDef_230 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) (convexMeasureDef_230 p h (f + i) 0 ϱ) x)

theorem core_arithmetic_prop_lem_1204 {I : Type} [Fintype I] {e c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {Γ Γ₀ Γ₁ : Set ℝ} (C : ComplexAnalyticNs64 e α α' ϱ Γ I)
    (h₁ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : ConvexMeasureNs876 e c fun m => convexMeasureDef_230 p h (f + i) (τ m) ϱ) {X : MatrixLinearNs1896 M}
    (hX : X.ConvexMeasureNs128) (hXe : ∀ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 u ≤ S) →
      ∀ q, (X.b q).matrixLinearDef_58 u ≤ X.b q)
    (g₀ : measurableDef_6 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, measurableDef_6 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : measurableDef_6 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.IsPolynomialRingsLePred Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.IsPolynomialRingsLePred Γ₁ δ₁)) ≤ β) :
    ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 (f + i') (0 : K) (convexMeasureDef_230 p h (f + i') 0 ϱ) (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
      ((convexMeasureDef_230 p h (f + i') 0 ϱ).convexMeasureDef_810 Unit (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) i' - IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have convexMeasureDef_320 := (core_arithmetic_subset_lem_48 p f i₀).trans g₀
  have hx := C.abs_le_lem_1666 (p := p) f
  have val_fld_2600 := C.core_arithmetic_eq_lem_12640 h h₁ h₂ f i₀ (g₀.trans s₀)
  have coeff_deg_le_of_mvpoly_poly_lem := C.core_arithmetic_eq_lem_12640 h h₁ h₂ f i' g'
  have h_eq_hyp_384 := C.core_arithmetic_eq_lem_21464 h h₁ h₂ f zero (convexMeasureDef_320.trans s₀)
  have rep := C.core_arithmetic_eq_lem_18836 hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.core_arithmetic_eq_lem_21464 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, h_step_hyp_47746⟩ := C.matrix_linear_eq_lem_11694 fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + IsCombinatoricsGraphIffPred (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have sum_ne_zero_of_abs_lem : ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) d (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
      (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX)) ≤ 4 * val (C.E (C.IsPolynomialRingsLePred Γ₀ δ₀)) := by
    rw [artin_galois_eq_lem_6216, artin_galois_eq_lem_6216]
    refine C.convex_measure_le_lem_3666 h_step_hyp_47746 rep (fun k hk => ?_) _ (by rw [det_ne_zero_lem_108]; exact one_ne_zero)
    rw [← C.core_arithmetic_eq_lem_10302 hN (pos i) (hτ _) convexMeasureDef_320 hδ₀ hk]
    congr 1
    push_cast; ring
  have abs_le_lem_984 : C.ArtinGaloisNs1492 C.m (C.IsAbsIffPred16 (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (0 : K)) _)) :=
    ArtinGaloisNs1612.matrix_linear_prop_of_abs_lem_20 fun m => matrix_linear_prop_of_matrix_lem_102 X (by rw [C.matrix_linear_lt_lem_252, Set.inter_self])
      (fun q => matrix_linear_iff_lem_248.2 (hXe _ (C.polynomial_rings_prop_lem_2038 m) q)) _ _
  have core := C.abs_le_lem_1426 (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) abs_le_lem_984
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + IsCombinatoricsGraphIffPred (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.core_arithmetic_le_lem_6348 hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.core_arithmetic_le_lem_6348 hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (convexMeasureDef_230 p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(h_eq_hyp_384 n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p hx f i₀ hX (fun k => core_arithmetic_le_lem_6590 (pos _) le_rfl _) val_fld_2600,
    ← ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p hx f i' hX (fun k => core_arithmetic_le_lem_6590 (pos _) le_rfl _) coeff_deg_le_of_mvpoly_poly_lem,
    ← ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p hx f i hX (fun k => core_arithmetic_le_lem_6590 (pos _) (hτ _).1 _) h_step_hyp_47746, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [coeff_deg_le_of_mvpoly_poly_lem.convexMeasureDef_810, IsCoreArithmeticMemPred28, IsCoreArithmeticMemPred28]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _).trans ((add_le_add core ((C.matrix_linear_le_lem_846 _ _ _).trans sum_ne_zero_of_abs_lem)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem core_arithmetic_eventually_lem_28 (ϱ f : ℕ) {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 u ≤ S) → ∀ q, (X.b q).matrixLinearDef_58 u ≤ X.b q) →
      FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' → ConvexMeasureNs876 e c (fun m => convexMeasureDef_230 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ) (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
          ((convexMeasureDef_230 p h j' 0 ϱ).convexMeasureDef_810 Unit (ConvexMeasureNs1758.convexMeasureDef_596 j (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => card_le_lem_264 _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := val_iff_lem_112 α α' ϱ (sum_exists_lem_106 (core_arithmetic_le_lem_4584 p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := core_arithmetic_exists_of_prime_lem_14 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, measurableDef_6 (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => sum_exists_lem_106 (core_arithmetic_le_lem_4584 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := val_iff_lem_112 α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := core_arithmetic_exists_of_prime_lem_14 p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := convex_measure_exists_lem_112 p h ϱ e h₁ h₂ (Γ := measurableDef_6 (p ^ (f + i')) 0 ∪ (measurableDef_6 (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, measurableDef_6 (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (sum_exists_lem_106 (core_arithmetic_le_lem_4584 p _) _ _ _).union ((sum_exists_lem_106 (core_arithmetic_le_lem_4584 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := measurableDef_6 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := measurableDef_6 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, measurableDef_6 (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := measurableDef_6 (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := measurableDef_6 (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, measurableDef_6 (p ^ (f + i)) (τ m)))
  refine (core_arithmetic_prop_lem_1204 h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => measurableDef_6 (p ^ (f + i)) (τ m)) (abs_le.1 (C.combinatorics_graph_le_lem_680 k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
