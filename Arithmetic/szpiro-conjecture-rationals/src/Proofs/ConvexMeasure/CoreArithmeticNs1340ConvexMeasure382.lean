module

public import Proofs.TensorLiouville.CoreArithmeticNs1340MemTensorLiouville128
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : ConvexMeasureNs2180 B} {ε γ₀ G : ℝ} {R : Set EuclideanPlaneR2}
  (F : Flat) (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

def convexMeasureDef_382 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, tensor_liouville_mem_lem_30 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.convexMeasureDef_372 j), tensor_liouville_mem_lem_30 hR _⟩) fun j => ⟨D.tensorLiouvilleDef_130 j, abs_mem_lem_370 hD hc hR j⟩))

theorem abs_sum_le_lem_70 (y : V → R) : Subtype.val ∘ convexMeasureDef_382 hD hc hR y = D.coreArithmeticDef_1124 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_le_lem_1344 (hG : 0 < G) (ψ : TensorLiouvilleExtNs (R ⊕ D.J) B G) {F' : LogPlacedTensorCost (R ⊕ D.J)} (hF' : ψ.SchemesCurvesNs66 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.tensorLiouvilleDef_10 .inl).I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => Sum.map (convexMeasureDef_382 hD hc hR y) id (coreArithmeticDef_1500 D h)) +
        ∑ j, F'.d (.inr j) (.inl (tensorLiouvilleDef_28 hD hc hR t (.inr j))) := by
  refine (sum_le_sum fun b _ => ψ.sum_le_lem_890 hG hF' b
    (fun h : {h // coreArithmeticDef_2740 D h = b} => Sum.map (convexMeasureDef_382 hD hc hR y) id (coreArithmeticDef_1500 D h)) _).trans (le_of_eq ?_)
  rw [sum_add_distrib, add_right_inj]
  refine (Fintype.sum_fiberwise (coreArithmeticDef_2740 D) fun h =>
    F'.d (Sum.map (convexMeasureDef_382 hD hc hR y) id (coreArithmeticDef_1500 D h)) (.inl (tensorLiouvilleDef_28 hD hc hR t h))).trans ?_
  rw [Fintype.sum_sum_type, sum_eq_zero, zero_add]
  · rfl
  · exact fun a _ => F'.tensor_liouville_eq_zero_lem_36 _

include hD in
theorem log_sum_ne_zero_lem_2 (t : D.J → Set.Icc (0 : ℝ) 1) : sumDef_404 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [← sum_fiberwise univ D.convexMeasureDef_774]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {MatrixLinearNs380 AbelianHeightsNs490 : Type} {Dc : D.J → Type} [Fintype MatrixLinearNs380] [Nonempty MatrixLinearNs380] [Fintype AbelianHeightsNs490] [Nonempty AbelianHeightsNs490]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem sum_prop_of_log_card_lem (hG : 0 < G) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (val_fld_4140 : Real.log (Fintype.card MatrixLinearNs380) = lam) (hM : Real.log (Fintype.card AbelianHeightsNs490) = M) (hκ : κ ≤ lam) (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_step_hyp_8770 : ∀ j, ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : TensorLiouvilleExtNs (R ⊕ D.J) B G) (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val Sum.inl) : ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) + M * ∑ j, D.mvpolyPolySuppDef j +
        ((ψ.tensorLiouvilleDef_10 .inl).val T y + lam * ∑ b, matrixLinearDef_792 hD hc hR (ψ.tensorLiouvilleDef_10 .inl) t b) - κ * sumDef_404 D (fun j => t j) -
        ρ * ∑ j, (D.mvpolyPolySuppDef j + lam) ≤ ψ.val (IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T) (Sum.map (convexMeasureDef_382 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.core_arithmetic_eq_lem_24816 hG
  have h_le_hyp_11608 : 0 ≤ lam := val_fld_4140 ▸ Real.log_natCast_nonneg _
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlaneR2) q := fun p q => by
    have zmodDef_48 : F'.tensorLiouvilleDef_10 Sum.inl = F.toLogPlacedTensorCost.tensorLiouvilleDef_10 Subtype.val :=
      LogPlacedTensorCost.ext (funext fun x => (hF' x.T (Sum.inl ∘ x.y)).symm.trans (hψ x.T x.y))
    rw [← LogPlacedTensorCost.tensor_liouville_eq_lem_166, zmodDef_48, LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792]
  have h_step_hyp_18170 : ∀ j, ∃ t : Set.Icc (0 : ℝ) 1,
      M * D.mvpolyPolySuppDef j + t * ((lam - κ) * D.γ j) - (ρ * D.mvpolyPolySuppDef j + lam * ρ) +
        lam * F'.d (.inr j) (.inl (tensorLiouvilleDef_28 hD hc hR (fun _ => t) (.inr j))) ≤
      F'.d (.inl (convexMeasureDef_382 hD hc hR y (.inr (.inr (.inl j))))) (.inr j) * Real.log (Fintype.card (Dc j)) +
        F'.d (.inr j) (.inl (convexMeasureDef_382 hD hc hR y (.inr (.inr (.inr j))))) * M := fun j => by
    refine core_arithmetic_le_lem_1182 F' _ _ _ (fun t => .inl (tensorLiouvilleDef_28 hD hc hR (fun _ => t) (.inr j))) (hD.polynomial_rings_lt_lem_228 j) (hd _ _)
      (fun t => ?_) hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.prop_fld_1318 j)) hρ.le h_le_hyp_11608 (h_step_hyp_8770 j)
    rw [hd, hd]
    refine ⟨(dist_left_lineMap _ _ _).trans ?_, (dist_lineMap_right _ _ _).trans ?_⟩
    · rw [Real.norm_of_nonneg t.2.1]
      rfl
    · rw [Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      rfl
  choose t ht using h_step_hyp_18170
  refine ⟨t, le_trans ?_ (log_card_sum_le_lem_50 D MatrixLinearNs380 AbelianHeightsNs490 Dc hG ψ hF' h0 _)⟩
  have h1 := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have h2 := mul_le_mul_of_nonneg_left (sum_le_lem_1344 hD hc hR hG ψ hF' y t) h_le_hyp_11608
  have h3 := mul_le_mul_of_nonneg_left (log_sum_ne_zero_lem_2 hD t) (sub_nonneg.2 hκ)
  have e1 : ∑ j, (M * D.mvpolyPolySuppDef j + t j * ((lam - κ) * D.γ j) - (ρ * D.mvpolyPolySuppDef j + lam * ρ) +
      lam * F'.d (.inr j) (.inl (tensorLiouvilleDef_28 hD hc hR (fun _ => t j) (.inr j)))) =
      M * ∑ j, D.mvpolyPolySuppDef j + (lam - κ) * ∑ j, t j * D.γ j - ρ * ∑ j, (D.mvpolyPolySuppDef j + lam) +
        lam * ∑ j, F'.d (.inr j) (.inl (tensorLiouvilleDef_28 hD hc hR t (.inr j))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [show tensorLiouvilleDef_28 hD hc hR (fun _ => t j) (.inr j) = tensorLiouvilleDef_28 hD hc hR t (.inr j) from rfl]
    ring
  have e2 : (ψ.tensorLiouvilleDef_10 .inl).val T y = ψ.val T fun v => Sum.map (convexMeasureDef_382 hD hc hR y) id (.inl (.inl v)) := rfl
  rw [e1] at h1
  simp only [matrixLinearDef_792, sumDef_404, sum_sub_distrib] at h3 ⊢
  rw [val_fld_4140, hM, e2]
  simp only [Sum.map_inl, Sum.map_inr, id] at h1 h2 ⊢
  linarith

theorem log_le_lem_482 (hD : D.CoreArithmeticNs3170 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧ ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j := by
  have diff_on_diff_exists_lem_8 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := eventually_all.2 fun j => diff_on_diff_exists_lem_8.eventually_ge_atTop (ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2))
  obtain ⟨m, hm0, hm1, matrix_linear_eq_zero_lem_508⟩ := ((eventually_gt_atTop 0).and (h1.and (log_le_lem_1226 hρ))).exists
  choose d hd using fun j => matrix_linear_eq_zero_lem_508 ((lam - κ) * D.γ j / D.mvpolyPolySuppDef j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.prop_fld_1318 j)) (hD.polynomial_rings_lt_lem_228 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section tensor_liouville_prop_lem_72
variable {n : ℕ} (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
  (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p)

private theorem log_card_eq_lem (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Subsingleton.elim inst Pi.instFintype, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem log_card_sum_eq_lem_24 : ∑ b, (coreArithmeticDef_1472 u θ φ x₀).core_arithmetic_eq_lem_36 b =
    n * (Real.log (Fintype.card MatrixLinearNs380) * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) + Real.log (Fintype.card AbelianHeightsNs490) * ∑ j, D.mvpolyPolySuppDef j) := by
  have h1 : Real.log (Fintype.card (coreArithmeticDef_1472 u θ φ x₀).MatrixLinearNs380) = n * Real.log (Fintype.card MatrixLinearNs380) := log_card_eq_lem ..
  have h2 : Real.log (Fintype.card (coreArithmeticDef_1472 u θ φ x₀).AbelianHeightsNs490) = n * Real.log (Fintype.card AbelianHeightsNs490) := log_card_eq_lem ..
  simp only [CoreArithmeticNs3194.core_arithmetic_eq_lem_36, h1, h2, sum_add_distrib, ← mul_sum, sum_fiberwise]
  ring

theorem convex_measure_le_of_log_card_lem_12 (hD : D.CoreArithmeticNs3170 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card AbelianHeightsNs490) + (Real.log (Fintype.card MatrixLinearNs380) - κ) * D.γ j / D.mvpolyPolySuppDef j) (i : D.C) :
    κ * n * D.sumDef_326 i ≤ (coreArithmeticDef_1472 u θ φ x₀).matrixLinearDef_886 i := by
  have h1 : Real.log (Fintype.card (coreArithmeticDef_1472 u θ φ x₀).MatrixLinearNs380) = n * Real.log (Fintype.card MatrixLinearNs380) := log_card_eq_lem ..
  have h2 : Real.log (Fintype.card (coreArithmeticDef_1472 u θ φ x₀).AbelianHeightsNs490) = n * Real.log (Fintype.card AbelianHeightsNs490) := log_card_eq_lem ..
  have h3 : ∀ j, Real.log (Fintype.card ((coreArithmeticDef_1472 u θ φ x₀).Dc j)) = n * Real.log (Fintype.card (Dc j)) :=
    fun j => log_card_eq_lem ..
  simp only [CoreArithmeticNs3194.matrixLinearDef_886, h1, h2, h3, ConvexMeasureNs2180.sumDef_326, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h4 := mul_le_mul_of_nonneg_left (ha j) (hD.polynomial_rings_lt_lem_228 j).le
  rw [mul_add, mul_div_cancel₀ _ (hD.polynomial_rings_lt_lem_228 j).ne'] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end tensor_liouville_prop_lem_72

theorem convex_measure_le_lem_2322 (y : V → EuclideanPlaneR2) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → tensorLiouvilleDef_92 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty V' with h | h
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => h.elim u, zero_div]
    exact convex_measure_le_lem_3032 y
  · exact (F.convex_measure_le_lem_806 _).trans (convex_measure_le_lem_1976 _ _ fun v => (y' v).2)

theorem convex_measure_ne_zero_lem_116 {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2} (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y) (hD : D.CoreArithmeticNs3170 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y)),
      ConvexMeasureNs1540 F (fun b => convexHull ℝ (D.IsAbsSumLePred12 (fun j => t j) b)) ψ →
        e₀ + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T (tensorLiouvilleDef_54 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : CoreArithmeticNs3194 D (Fin n → Z) (Fin n → W), t.coreArithmeticDef_350 (T.tensorPower n) ≠ 0 ∧ (∀ i, κ * n * D.sumDef_326 i ≤ t.matrixLinearDef_886 i) ∧
      ∑ b, t.core_arithmetic_eq_lem_36 b + n * (e₀ - ε') ≤ F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 (T.tensorPower n)) (D.coreArithmeticDef_1124 y)) := by
  have hc : Convex ℝ (tensorLiouvilleDef_92 y) := convex_convexHull _ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    have := not_nonempty_iff.1 hV
    exact hy.ne' ((convex_measure_le_lem_560 y (fun _ : V => 0) (by simp only [Set.range_eq_empty])).trans (convex_measure_eq_zero_lem_996 0))
  obtain ⟨l₀, hl₀⟩ := sum_le_lem_96 F hD hc hR hγ hy T (tensorLiouvilleDef_54 y) hκ (by positivity : 0 < ε' / 3) h
  have diff_on_diff_exists_lem_8 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ :=
    ((eventually_gt_atTop 0).and ((diff_on_diff_exists_lem_8.eventually_ge_atTop κ).and (diff_on_diff_exists_lem_8.eventually_ge_atTop l₀))).exists
  replace val_fld_1682 : κ ≤ Real.log l := val_fld_1682
  replace polynomial_rings_mem_of_mvpoly_poly_lem_170 : l₀ ≤ Real.log l := polynomial_rings_mem_of_mvpoly_poly_lem_170
  have hsum : 0 ≤ ∑ j, (D.mvpolyPolySuppDef j + Real.log l) :=
    sum_nonneg fun j _ => add_nonneg (hD.polynomial_rings_lt_lem_228 j).le (Real.log_natCast_nonneg l)
  obtain ⟨ρ, hρ, h_step_hyp_40810⟩ : ∃ ρ > 0, ρ * ∑ j, (D.mvpolyPolySuppDef j + Real.log l) ≤ ε' / 3 := by
    refine ⟨ε' / 3 / (∑ j, (D.mvpolyPolySuppDef j + Real.log l) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m, hm0, hm, d, hd⟩ := log_le_lem_482 hD val_fld_1682 hρ
  have : NeZero l := ⟨h_ne_zero_hyp_608.ne'⟩
  have : NeZero m := ⟨hm0.ne'⟩
  have : ∀ j, NeZero (d j) := fun j => ⟨(hd j).1.ne'⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, hle⟩ := tensor_liouville_le_lem_224 F.toLogPlacedTensorCost Subtype.val hy (convex_measure_le_lem_2322 F y) (tensorLiouvilleDef_54 y v₀)
    (log_card_sum_ne_zero_lem D (Fin l) (Fin m) (fun j => Fin (d j)) h0) (Sum.map (convexMeasureDef_382 hD hc hR (tensorLiouvilleDef_54 y)) id)
    (Real.log l * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) + Real.log m * ∑ j, D.mvpolyPolySuppDef j + (e₀ - ε')) fun n u θ φ hn hφ coeff_ne_zero_of_val_lem => by
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
      have heq := core_arithmetic_eq_lem_11506 T (convexMeasureDef_382 hD hc hR (tensorLiouvilleDef_54 y)) u θ hφ x₀
      have hact : (coreArithmeticDef_1472 u θ φ x₀).coreArithmeticDef_350 (T.tensorPower n) ≠ 0 := fun h => hx₀ (by rw [heq, h]; rfl)
      have h1 := hcon n hn _ hact (convex_measure_le_of_log_card_lem_12 u θ φ x₀ hD fun j => by simpa using (hd j).2.2)
      refine (F.toLogPlacedTensorCost.tensor_liouville_le_of_prod_lem Sum.inl _ _ (fun _ _ => 1) (absDef_296 u θ φ x₀)
        (fun z => by rw [prod_const_one, one_mul, heq]) _).trans ?_
      rw [log_card_sum_eq_lem_24, Fintype.card_fin, Fintype.card_fin, ← mul_add] at h1
      have matrix_linear_eq_lem_8968 := abs_sum_le_lem_70 hD hc hR (tensorLiouvilleDef_54 y)
      exact (congrArg (fun p => F.val (core_arithmetic_eq_lem_4396 _ p)) matrix_linear_eq_lem_8968).trans_le h1.le
  obtain ⟨t, ht⟩ := sum_prop_of_log_card_lem F hD hc hR (MatrixLinearNs380 := Fin l) (AbelianHeightsNs490 := Fin m) (Dc := fun j => Fin (d j)) hy h0
    (tensorLiouvilleDef_54 y) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) val_fld_1682 hρ
    (fun j => by simpa using (hd j).2.1) hm ψ hψ
  have hψ' : (ψ.tensorLiouvilleDef_10 Sum.inl).SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id := fun S y' => hψ S y'
  have h1 := hl₀ t _ hψ'
  have h2 := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (sum_nonneg fun b (_ : b ∈ univ) => tensor_liouville_le_lem_180 F hD hc hR hγ hψ' t b)
  linarith

theorem matrix_le_lem_48 (T : ConvexMeasureNs1988 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.tensorPower q).tensorPower n z w x = T.tensorPower (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [ConvexMeasureNs1988.tensorPower]
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.symm.prod_comp]
  rfl

theorem convex_measure_ne_zero_lem_32 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact fun h => core_arithmetic_ne_zero_lem_650 hw n (congrFun (congrFun h fun b _ => z b) fun b _ => w b)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
