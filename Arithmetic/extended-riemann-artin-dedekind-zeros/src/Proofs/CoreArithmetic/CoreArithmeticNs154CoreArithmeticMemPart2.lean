module

public import Proofs.ArtinGalois.CoreArithmeticNs154AbsLe1426Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs154Measurable6Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
open CoreArithmeticNs3666 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs α α') {ϱ : ℕ}

def IsCoreArithmeticMemPred28 (ϱ f : ℕ) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.convexMeasureDef_12 K p) M) (i : ℕ) : ℝ :=
  IsCardSumLePred6 (fun n => (convexMeasureDef_230 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) (convexMeasureDef_230 p h (f + i) 0 ϱ) x)

theorem core_arithmetic_prop_lem_1204 {I : Type} [Fintype I] {e c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : ComplexAnalyticNs64 e α α' ϱ Γ I) (h₁ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : ConvexMeasureNs876 e c fun m => convexMeasureDef_230 p h (f + i) (τ m) ϱ) {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128)
    (hXe : ∀ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 u ≤ S) →
      ∀ q, (X.b q).matrixLinearDef_58 u ≤ X.b q)
    (g₀ : measurableDef_6 (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, measurableDef_6 (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : measurableDef_6 (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.IsPolynomialRingsLePred Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.IsPolynomialRingsLePred Γ₁ δ₁)) ≤ β) :
    ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 (f + i') (0 : K) (convexMeasureDef_230 p h (f + i') 0 ϱ) (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
      ((convexMeasureDef_230 p h (f + i') 0 ϱ).convexMeasureDef_810 Unit
        (ConvexMeasureNs1758.convexMeasureDef_596 (f + i) (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) i' -
          IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => IsCombinatoricsGraphIffPred (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => IsCombinatoricsGraphIffPred (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => IsCombinatoricsGraphIffPred (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.abs_le_lem_1666 (p := p) f
  have hY : C.ArtinGaloisNs1492 C.m (C.IsAbsIffPred16 x (ϱ * p ^ f) (X.mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (0 : K)) _)) :=
    ArtinGaloisNs1612.matrix_linear_prop_of_abs_lem_20 fun n => matrix_linear_prop_of_matrix_lem_102 X (by rw [ArtinGaloisNs1612.matrix_linear_lt_lem_252, Set.inter_self])
      (fun q => matrix_linear_iff_lem_248.2 (hXe _ (C.polynomial_rings_prop_lem_2038 n) q)) _ _
  have r' := C.core_arithmetic_eq_lem_12640 h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.matrix_linear_eq_lem_11694 fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p (w := w₀) hx f i₀ hX (fun k => core_arithmetic_le_lem_6590 (hp i₀) le_rfl _)
    (C.core_arithmetic_eq_lem_12640 h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p (w := w') hx f i' hX (fun k => core_arithmetic_le_lem_6590 (hp i') le_rfl _) r'
  have e₂ := ArtinGaloisNs1612.artin_galois_eq_of_abs_lem_6 p (w := w) hx f i hX (fun k => core_arithmetic_le_lem_6590 (hp i) (hτ _).1 _) hc₂
  have h_step_hyp_41694 := C.core_arithmetic_eq_lem_18836 (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.core_arithmetic_eq_lem_21464 h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have sum_ne_zero_of_abs_lem := C.convex_measure_le_lem_3666 hc₂ h_step_hyp_41694 (fun k hk =>
      (C.core_arithmetic_eq_lem_10302 hN (hp i) (hτ _) ((core_arithmetic_subset_lem_48 p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (polyPrimeDef K p i)) (γ := matrixDef_26 (0 : K))
    (by simp [det_ne_zero_lem_108])
  simp only [← artin_galois_eq_lem_6216 p f i hX, e₂] at sum_ne_zero_of_abs_lem
  have h_step_hyp_58116 : ∀ n : ℤ, (convexMeasureDef_230 p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.core_arithmetic_eq_lem_21464 h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((core_arithmetic_subset_lem_48 p f i').trans g')).abs_le_lem_2412 (-n)
  have core := C.abs_le_lem_1426 (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.core_arithmetic_le_lem_6348 hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.core_arithmetic_le_lem_6348 hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [IsCoreArithmeticMemPred28, h_step_hyp_58116]
  rw [r'.convexMeasureDef_810, e', e₀]
  refine (ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 _ _ _).trans
    ((add_le_add core ((C.matrix_linear_le_lem_846 _ _ _).trans sum_ne_zero_of_abs_lem)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem core_arithmetic_eventually_lem_28 (ϱ f : ℕ) {X : MatrixLinearNs1896 M} (hX : X.ConvexMeasureNs128) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toCoreArithmeticNs170.matrixLinearDef_1282, (∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S → S.matrixLinearDef_58 u ≤ S) →
        ∀ q, (X.b q).matrixLinearDef_58 u ≤ X.b q) →
      FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α → FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' α' → ConvexMeasureNs876 e c (fun m => convexMeasureDef_230 p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 j' (0 : K) (convexMeasureDef_230 p h j' 0 ϱ) (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
          ((convexMeasureDef_230 p h j' 0 ϱ).convexMeasureDef_810 Unit (ConvexMeasureNs1758.convexMeasureDef_596 j (0 : K) c (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))) ≤
            η := by
  have h_dvd_hyp_98 : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX)) fun i => by
      unfold IsCoreArithmeticMemPred28 IsCardSumLePred6; exact Finset.sum_nonneg fun n _ => CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)
    (sub_lt_self _ h_dvd_hyp_98)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ h_dvd_hyp_98)
    (isBoundedUnder_of (u := IsCoreArithmeticMemPred28 h ϱ f (ConvexMeasureNs1758.gen (ConvexMeasureNs412.convexMeasureDef_12 K p) f X hX))
      ⟨_, fun i => card_le_lem_264 _ _ _⟩)
  obtain ⟨β, hβ, h_le_hyp_5088⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have h_ne_hyp_48 := sum_exists_lem_106 (core_arithmetic_le_lem_4584 p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := val_iff_lem_112 α α' ϱ h_ne_hyp_48 hβ
  obtain ⟨i₁, hi₁⟩ := core_arithmetic_exists_of_prime_lem_14 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, integrable_eq_fld_4, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → measurableDef_6 ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, measurableDef_6 ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => sum_exists_lem_106 (core_arithmetic_le_lem_4584 p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := val_iff_lem_112 α α' ϱ integrable_eq_fld_4 hβ
  obtain ⟨i₂, hi₂⟩ := core_arithmetic_exists_of_prime_lem_14 p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := convex_measure_exists_lem_112 p h ϱ e h₁ h₂ (Γ := measurableDef_6 ((p : ℝ) ^ (f + i')) 0 ∪
    measurableDef_6 ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((sum_exists_lem_106 (core_arithmetic_le_lem_4584 p _) 0 _ _).union h_ne_hyp_48).union integrable_eq_fld_4)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (core_arithmetic_prop_lem_1204 h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.combinatorics_graph_le_lem_680 k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs154
