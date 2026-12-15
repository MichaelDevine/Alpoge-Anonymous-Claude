module

public import Proofs.TensorLiouville.CoreArithmeticNs1340MemTensorLiouville128Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1340CoreArithmeticLePart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : ConvexMeasureNs2180 B} {ε γ₀ G : ℝ} {R : Set EuclideanPlaneR2}
  (F : Flat) (hD : D.CoreArithmeticNs3170 ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ R)

def convexMeasureDef_382 (y : V → R) : V ⊕ D.A ⊕ D.J ⊕ D.J → R :=
  Sum.elim y (Sum.elim (fun a => ⟨D.pos a, tensor_liouville_mem_lem_30 hR a⟩)
    (Sum.elim (fun j => ⟨D.pos (D.convexMeasureDef_372 j), tensor_liouville_mem_lem_30 hR _⟩) fun j => ⟨D.tensorLiouvilleDef_130 j, abs_mem_lem_370 hD hc hR j⟩))

theorem abs_sum_le_lem_70 (y : V → R) : Subtype.val ∘ convexMeasureDef_382 hD hc hR y = D.coreArithmeticDef_1124 (Subtype.val ∘ y) := by
  funext p
  rcases p with v | a | j | j <;> rfl

theorem sum_le_lem_1344 (hG : 0 < G) (ψ : TensorLiouvilleExtNs (R ⊕ D.J) B G) {F' : LogPlacedTensorCost (R ⊕ D.J)}
    (hF' : ψ.SchemesCurvesNs66 F' id id)
    (y : V → R) (t : D.J → Set.Icc (0 : ℝ) 1) :
    ∑ b, ((ψ.tensorLiouvilleDef_10 .inl).I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) ≤
      (∑ b, ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => Sum.map (convexMeasureDef_382 hD hc hR y) id (coreArithmeticDef_1500 D h)) +
        ∑ j, F'.d (.inr j) (.inl (tensorLiouvilleDef_28 hD hc hR t (.inr j))) := by
  let f : CoreArithmeticStruct218 D → R ⊕ D.J := fun h => Sum.map (convexMeasureDef_382 hD hc hR y) id (coreArithmeticDef_1500 D h)
  let g : CoreArithmeticStruct218 D → R ⊕ D.J := fun h => .inl (tensorLiouvilleDef_28 hD hc hR t h)
  have key : ∀ b, ((ψ.tensorLiouvilleDef_10 .inl).I b fun h : {h // coreArithmeticDef_2740 D h = b} => tensorLiouvilleDef_28 hD hc hR t h) ≤
      (ψ.I b fun h : {h // coreArithmeticDef_2740 D h = b} => f h) + ∑ h : {h // coreArithmeticDef_2740 D h = b}, F'.d (f h) (g h) :=
    fun b => le_of_eq_of_le rfl
      (ψ.sum_le_lem_890 hG hF' b (fun h : {h // coreArithmeticDef_2740 D h = b} => f h) fun h => g h)
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_add_distrib, Fintype.sum_fiberwise (coreArithmeticDef_2740 D) fun h => F'.d (f h) (g h),
    Fintype.sum_sum_type]
  simp [f, g, coreArithmeticDef_1500, convexMeasureDef_382, tensorLiouvilleDef_28, tensorLiouvilleDef_128, LogPlacedTensorCost.tensor_liouville_eq_zero_lem_36]

include hD in
theorem log_sum_ne_zero_lem_2 (t : D.J → Set.Icc (0 : ℝ) 1) :
    sumDef_404 D (fun j => t j) ≤ ∑ j, t j * D.γ j := by
  rw [sumDef_404, ← Finset.sum_fiberwise univ D.convexMeasureDef_774 fun j => (t j : ℝ) * D.γ j]
  exact sum_le_sum fun b _ => by linarith [hD.lin (fun j => t j) (fun j => (t j).2) b]

variable {MatrixLinearNs380 AbelianHeightsNs490 : Type} {Dc : D.J → Type} [Fintype MatrixLinearNs380] [Nonempty MatrixLinearNs380] [Fintype AbelianHeightsNs490] [Nonempty AbelianHeightsNs490]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)]

theorem sum_prop_of_log_card_lem (hG : 0 < G) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → R) {κ lam M ρ : ℝ}
    (val_fld_4140 : Real.log (Fintype.card MatrixLinearNs380) = lam) (hM : Real.log (Fintype.card AbelianHeightsNs490) = M) (hκ : κ ≤ lam)
    (hρ : 0 < ρ)
    (ha : ∀ j, M + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j - ρ ≤ Real.log (Fintype.card (Dc j)))
    (h_step_hyp_8770 : ∀ j, ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2) ≤ M)
    (ψ : TensorLiouvilleExtNs (R ⊕ D.J) B G) (hψ : ψ.SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val Sum.inl) :
    ∃ t : D.J → Set.Icc (0 : ℝ) 1,
      lam * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) + M * ∑ j, D.mvpolyPolySuppDef j +
        ((ψ.tensorLiouvilleDef_10 .inl).val T y + lam * ∑ b, matrixLinearDef_792 hD hc hR (ψ.tensorLiouvilleDef_10 .inl) t b) -
        κ * sumDef_404 D (fun j => t j) -
        ρ * ∑ j, (D.mvpolyPolySuppDef j + lam) ≤ ψ.val (IsAbsEqPred4 D MatrixLinearNs380 AbelianHeightsNs490 Dc T) (Sum.map (convexMeasureDef_382 hD hc hR y) id) := by
  obtain ⟨F', hF'⟩ := ψ.core_arithmetic_eq_lem_24816 hG
  have hd : ∀ p q : R, F'.d (.inl p) (.inl q) = dist (p : EuclideanPlaneR2) q := fun p q => by
    rw [← LogPlacedTensorCost.tensor_liouville_eq_lem_166 F' Sum.inl p q, show F'.tensorLiouvilleDef_10 Sum.inl = F.tensorLiouvilleDef_10 Subtype.val from
      LogPlacedTensorCost.ext (funext fun x => by
        rcases x with ⟨V', X', T', y'⟩
        exact (hF' T' (Sum.inl ∘ y')).symm.trans (hψ T' y')), LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792]
  have hl : 0 ≤ lam := by rw [← val_fld_4140]; exact Real.log_natCast_nonneg _
  choose t ht using fun j => core_arithmetic_le_lem_1182 F' (.inl (convexMeasureDef_382 hD hc hR y (.inr (.inr (.inl j))))) (.inr j)
    (.inl (convexMeasureDef_382 hD hc hR y (.inr (.inr (.inr j)))))
    (fun s => .inl ⟨D.mvpolyPolyDerivDef_50 j s, hc.lineMap_mem (tensor_liouville_mem_lem_30 hR _) (abs_mem_lem_370 hD hc hR j) s.2⟩)
    (hD.polynomial_rings_lt_lem_228 j) (hd _ _) (fun s => ⟨(hd _ _).trans ((dist_left_lineMap _ _ _).trans
      (by rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; rfl)), (hd _ _).trans
      ((dist_lineMap_right _ _ _).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]; rfl))⟩)
    hρ (ha j) (mul_nonneg (sub_nonneg.2 hκ) (hD.prop_fld_1318 j)) hρ.le hl (h_step_hyp_8770 j)
  refine ⟨t, ?_⟩
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => ht j
  have hobj := log_card_sum_le_lem_50 D MatrixLinearNs380 AbelianHeightsNs490 Dc hG ψ hF' h0 (Sum.map (convexMeasureDef_382 hD hc hR y) id)
  have matrix_linear_mem_of_ideal_lem_42 := sum_le_lem_1344 hD hc hR hG ψ hF' y t
  have h_step_hyp_50860 := mul_le_mul_of_nonneg_left (log_sum_ne_zero_lem_2 hD t) (sub_nonneg.2 hκ)
  rw [val_fld_4140, hM] at hobj
  simp only [matrixLinearDef_792, sumDef_404, tensorLiouvilleDef_28, tensorLiouvilleDef_128, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id_eq,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm _ (lam - κ)]
    at hsum hobj matrix_linear_mem_of_ideal_lem_42 h_step_hyp_50860 ⊢
  have e : (ψ.tensorLiouvilleDef_10 .inl).val T y = ψ.val T fun v => .inl (convexMeasureDef_382 hD hc hR y (.inl v)) := rfl
  linarith [mul_le_mul_of_nonneg_left matrix_linear_mem_of_ideal_lem_42 hl]

theorem log_le_lem_482 (hD : D.CoreArithmeticNs3170 ε γ₀) {κ lam ρ : ℝ} (hκ : κ ≤ lam) (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2) ≤ Real.log m) ∧
      ∃ d : D.J → ℕ, ∀ j, 0 < d j ∧
      Real.log m + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j - ρ ≤ Real.log (d j) ∧
      Real.log (d j) ≤ Real.log m + (lam - κ) * D.γ j / D.mvpolyPolySuppDef j := by
  have diff_on_diff_exists_lem_8 : ∀ c : ℝ, ∀ᶠ m : ℕ in atTop, c ≤ Real.log m := fun c =>
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  obtain ⟨m, hm0, hm1, matrix_linear_eq_zero_lem_508⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j =>
    diff_on_diff_exists_lem_8 (ρ + lam * (D.mvpolyPolySuppDef j / (4 * ρ) + 1 / 2))).and (log_le_lem_1226 hρ))).exists
  choose d hd using fun j => matrix_linear_eq_zero_lem_508 ((lam - κ) * D.γ j / D.mvpolyPolySuppDef j)
    (div_nonneg (mul_nonneg (sub_nonneg.2 hκ) (hD.prop_fld_1318 j)) (hD.polynomial_rings_lt_lem_228 j).le)
  exact ⟨m, hm0, hm1, d, hd⟩

section tensor_liouville_prop_lem_72
variable {n : ℕ} (u : B → (Fin n → Z × MatrixLinearNs380) → Fin n → W) (θ : B → (Fin n → Z × MatrixLinearNs380) → ℚ)
  (φ : D.J → (∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → CoreArithmeticStruct368 D MatrixLinearNs380 AbelianHeightsNs490 Dc X p)

private theorem log_card_eq_lem (A : Type) [Fintype A] (n : ℕ) [inst : Fintype (Fin n → A)] :
    Real.log (Fintype.card (Fin n → A)) = n * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]

theorem log_card_sum_eq_lem_24 : ∑ b, (coreArithmeticDef_1472 u θ φ x₀).core_arithmetic_eq_lem_36 b =
    n * (Real.log (Fintype.card MatrixLinearNs380) * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) +
      Real.log (Fintype.card AbelianHeightsNs490) * ∑ j, D.mvpolyPolySuppDef j) := by
  have h : ∀ b, (coreArithmeticDef_1472 u θ φ x₀).core_arithmetic_eq_lem_36 b = n * (Real.log (Fintype.card MatrixLinearNs380) * integralDef_36 (D.mvpoly_poly_val_exists_lem b) +
      Real.log (Fintype.card AbelianHeightsNs490) * ∑ j with D.convexMeasureDef_774 j = b, D.mvpolyPolySuppDef j) := fun b => by
    dsimp only [CoreArithmeticNs3194.core_arithmetic_eq_lem_36, coreArithmeticDef_1472]
    rw [log_card_eq_lem, log_card_eq_lem]; ring
  rw [sum_congr rfl fun b _ => h b, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    Finset.sum_fiberwise]

theorem convex_measure_le_of_log_card_lem_12 (hD : D.CoreArithmeticNs3170 ε γ₀) {κ : ℝ} (ha : ∀ j, Real.log (Fintype.card (Dc j)) ≤
    Real.log (Fintype.card AbelianHeightsNs490) + (Real.log (Fintype.card MatrixLinearNs380) - κ) * D.γ j / D.mvpolyPolySuppDef j) (i : D.C) :
    κ * n * D.sumDef_326 i ≤ (coreArithmeticDef_1472 u θ φ x₀).matrixLinearDef_886 i := by
  dsimp only [CoreArithmeticNs3194.matrixLinearDef_886, coreArithmeticDef_1472]
  rw [log_card_eq_lem, log_card_eq_lem, ConvexMeasureNs2180.sumDef_326, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [log_card_eq_lem]
  have hL := hD.polynomial_rings_lt_lem_228 j
  have h1 : D.mvpolyPolySuppDef j * Real.log (Fintype.card (Dc j)) ≤
      D.mvpolyPolySuppDef j * Real.log (Fintype.card AbelianHeightsNs490) + (Real.log (Fintype.card MatrixLinearNs380) - κ) * D.γ j := by
    have := mul_le_mul_of_nonneg_left (ha j) hL.le
    rwa [mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hL.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

end tensor_liouville_prop_lem_72

theorem convex_measure_le_lem_2322 (y : V → EuclideanPlaneR2) (V' : Type) [Fintype V'] [DecidableEq V'] (y' : V' → tensorLiouvilleDef_92 y) :
    F.g (Subtype.val ∘ y') ≤ Flat.PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty V' with hV | hV
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => isEmptyElim u, zero_div]
    exact convex_measure_le_lem_3032 y
  · refine (F.convex_measure_le_lem_806 _).trans ?_
    have hb := (Set.finite_range y).isBounded
    rw [convex_measure_eq_lem_5086, convex_measure_eq_lem_5086, ← convex_measure_eq_lem_2460 hb]
    exact abs_le_lem_514 (by rintro _ ⟨v, rfl⟩; exact (y' v).2) (isBounded_convexHull.2 hb)

theorem convex_measure_ne_zero_lem_116 {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2} (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y)
    (hD : D.CoreArithmeticNs3170 ε γ₀)
    (hγ : 0 < γ₀) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : TensorLiouvilleExtNs (tensorLiouvilleDef_92 y) B (Flat.PolynomialRingsNs1990 y)),
      ConvexMeasureNs1540 F (fun b => convexHull ℝ (D.IsAbsSumLePred12 (fun j => t j) b)) ψ →
        e₀ + κ * sumDef_404 D (fun j => t j) ≤ ψ.val T (tensorLiouvilleDef_54 y)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ n > 0, ∃ t : CoreArithmeticNs3194 D (Fin n → Z) (Fin n → W), t.coreArithmeticDef_350 (T.tensorPower n) ≠ 0 ∧
      (∀ i, κ * n * D.sumDef_326 i ≤ t.matrixLinearDef_886 i) ∧
      ∑ b, t.core_arithmetic_eq_lem_36 b + n * (e₀ - ε') ≤ F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 (T.tensorPower n)) (D.coreArithmeticDef_1124 y)) := by
  have hc : Convex ℝ (tensorLiouvilleDef_92 y) := convex_convexHull ℝ _
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra coeff_ne_zero_of_val_lem
    rw [not_nonempty_iff] at coeff_ne_zero_of_val_lem
    have : Flat.PolynomialRingsNs1990 y = 0 := by simp [Flat.PolynomialRingsNs1990]
    linarith
  obtain ⟨l₀, hl₀⟩ :=
    sum_le_lem_96 F hD hc hR hγ hy T (tensorLiouvilleDef_54 y) hκ (by positivity : (0 : ℝ) < ε' / 3) h
  obtain ⟨l, h_ne_zero_hyp_608, hl⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max κ (l₀ : ℝ)))).exists
  obtain ⟨h_le_hyp_1028, h_step_hyp_4286⟩ : κ ≤ Real.log l ∧ (l₀ : ℝ) ≤ Real.log l := max_le_iff.1 hl
  obtain ⟨ρ, hρ, h_mem_hyp_3278⟩ :=
    exists_pos_mul_lt (by positivity : (0 : ℝ) < ε' / 3) (∑ j, (D.mvpolyPolySuppDef j + Real.log l))
  obtain ⟨m, hm0, hm, d, hd⟩ := log_le_lem_482 hD h_le_hyp_1028 hρ
  have : Nonempty (Fin l) := ⟨⟨0, h_ne_zero_hyp_608⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have : ∀ j, Nonempty (Fin (d j)) := fun j => ⟨⟨0, (hd j).1⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ψ, hψ, zmodDef_48⟩ := tensor_liouville_le_lem_224 F.toLogPlacedTensorCost Subtype.val hy
    (fun V' _ _ y' => convex_measure_le_lem_2322 F y V' y') (tensorLiouvilleDef_54 y v₀)
    (log_card_sum_ne_zero_lem D (Fin l) (Fin m) (fun j => Fin (d j)) h0)
    (Sum.map (convexMeasureDef_382 hD hc hR (tensorLiouvilleDef_54 y)) id)
    (Real.log l * ∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b) + Real.log m * ∑ j, D.mvpolyPolySuppDef j + (e₀ - ε')) (by
      intro n u θ φ hn hφ coeff_ne_zero_of_val_lem
      obtain ⟨x₀, -⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
      rw [funext (core_arithmetic_eq_lem_11506 T (convexMeasureDef_382 hD hc hR (tensorLiouvilleDef_54 y)) u θ hφ x₀)] at coeff_ne_zero_of_val_lem ⊢
      refine ((F.tensor_liouville_le_of_prod_lem Sum.inl _ ((coreArithmeticDef_1472 u θ φ x₀).coreArithmeticDef_350 (T.tensorPower n)) (fun _ _ => 1)
        (absDef_296 u θ φ x₀) (fun z => by simp) _).trans_eq (congrArg (fun p => F.val (core_arithmetic_eq_lem_4396 _ p))
        (abs_sum_le_lem_70 hD hc hR (tensorLiouvilleDef_54 y)))).trans ((hcon n hn (coreArithmeticDef_1472 u θ φ x₀)
        (fun h => coeff_ne_zero_of_val_lem (by rw [h]; rfl)) fun i => convex_measure_le_of_log_card_lem_12 u θ φ x₀ hD
        (fun j => by simpa only [Fintype.card_fin] using (hd j).2.2) i).le.trans_eq ?_)
      rw [log_card_sum_eq_lem_24]
      simp only [Fintype.card_fin]
      ring)
  have schemes_curves_eq_lem_3492 : (ψ.tensorLiouvilleDef_10 Sum.inl).SchemesCurvesNs66 F.toLogPlacedTensorCost Subtype.val id := fun S z => hψ S z
  obtain ⟨t, ht⟩ := sum_prop_of_log_card_lem F hD hc hR hy h0 (tensorLiouvilleDef_54 y) (MatrixLinearNs380 := Fin l) (AbelianHeightsNs490 := Fin m)
    (Dc := fun j => Fin (d j)) (by rw [Fintype.card_fin]) (by rw [Fintype.card_fin]) h_le_hyp_1028 hρ
    (fun j => by rw [Fintype.card_fin]; exact (hd j).2.1) hm ψ hψ
  linarith [hl₀ t (ψ.tensorLiouvilleDef_10 Sum.inl) schemes_curves_eq_lem_3492, mul_le_mul_of_nonneg_right h_step_hyp_4286
    (sum_nonneg fun b (_ : b ∈ univ) => tensor_liouville_le_lem_180 F hD hc hR hγ schemes_curves_eq_lem_3492 t b)]

theorem matrix_le_lem_48 (T : ConvexMeasureNs1988 B Z W V X) (n q : ℕ) (z : B → Fin n → Fin q → Z) (w : B → Fin n → Fin q → W)
    (x : ∀ v, Fin n → Fin q → X v) : (T.tensorPower q).tensorPower n z w x = T.tensorPower (n * q)
      (fun b => ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z))) (z b))
      (fun b k => w b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      fun v k => x v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [ConvexMeasureNs1988.tensorPower]
  rw [← (finProdFinEquiv (m := n) (n := q)).prod_comp, Fintype.prod_prod_type]
  simp

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1340
