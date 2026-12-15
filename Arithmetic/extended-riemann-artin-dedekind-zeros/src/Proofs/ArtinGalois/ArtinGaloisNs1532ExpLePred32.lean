module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs2574ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2102CoreArithmeticNs3042
public import Proofs.ArtinGalois.ArtinGaloisNs402ArtinGalois1354

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1532
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsExpLePred32 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : CombinatoricsGraphNs232 L) (β : L ≃ₐ[ℚ] L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs2642 cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.ArtinGaloisNs814 sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure ConvexMeasureNs30 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  artin_galois_le_lem_1846 : 100 ≤ sc.T
  artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T
  thin : w.ArtinGaloisNs718 sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  prop_fld_1294 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  artin_galois_le_lem_1012 : sc.Y ≤ 2 * sc.lo
  prop_fld_584 : 1 ≤ B
  prop_fld_1188 : B ^ c' ≤ sc.lo
  prop_fld_2106 : (B * sc.T) ^ c' ≤ sc.ω.Λ
  polynomial_rings_iff_lem_178 : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  sum_eq_lem_1440 : sc.G = B * sc.T ^ c''
  prop_fld_290 : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c cH c'' c' : ℕ} {B : ℝ}

theorem ConvexMeasureNs30.card_le_of_matrix_lem_2 (S : ConvexMeasureNs30 w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 ∧ w.artinGaloisDef_1328 ≤ sc.T := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  refine ⟨core_arithmetic_eq_lem_3242, hdc, le_trans ?_ S.artin_galois_le_lem_1856⟩
  calc w.artinGaloisDef_1328 = w.artinGaloisDef_1328 ^ 1 := (pow_one _).symm
    _ ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem galois_finrank_card_exists_lem (w : CombinatoricsGraphNs232 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem artin_galois_le_lem_480 (S : ConvexMeasureNs30 w sc c cH c'' c' B) {m : ℕ} {a : ConvexMeasureNs884 L} (ht : ArtinGaloisNs2378 w sc c B m a) :
    ∃ g : CoreArithmeticNs2422, w.ArtinGaloisNs2642 cH (CoreArithmeticNs3364.depth sc m) g (CoreArithmeticNs3364.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      ConvexMeasureNs884.ArtinGaloisNs2186 g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, hW⟩, -⟩, h_le_hyp_13302, h_mem_hyp_1824⟩ := ht
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [S.artin_galois_le_lem_1846]
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_le_hyp_11228 : cH ≤ c'' := by have := S.prop_fld_290; omega
  have h_le_hyp_1302 : cH ≤ c' := by have := S.hc'; have := S.prop_fld_290; omega
  have h_step_hyp_3454 : g.β ≤ B := le_trans (le_mul_of_one_le_right h_ne_zero_hyp_1696.le val_fld_5822) h_le_hyp_13302
  have h_le_hyp_4640 : 0 ≤ g.β * sc.T := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ h_le_hyp_4640 h_le_hyp_13302 cH).trans (pow_le_pow_right₀ S.prop_fld_584 h_le_hyp_1302)
  have h_step_hyp_55652 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at h_mem_hyp_2884
    have := (inv_le_inv₀ h_ne_zero_hyp_1696 (by positivity)).1 h_mem_hyp_2884
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ val_fld_5822 h_le_hyp_11228).trans h_step_hyp_55652, deriv_coeff_nat_deg_le_lem_6.trans S.prop_fld_1188,
    deriv_coeff_nat_deg_le_lem_6.trans ((pow_le_pow_left₀ (by linarith [S.prop_fld_584]) (le_mul_of_one_le_right (by linarith [S.prop_fld_584]) val_fld_5822) c').trans
      S.prop_fld_2106), S.prop_fld_1294, S.thin.core_arithmetic_exists_lem_36, S.artin_galois_le_lem_1012⟩, S.thin, S.artin_galois_le_lem_1856⟩, h_step_hyp_3454, h_le_hyp_13302, h_mem_hyp_1824⟩

end

section
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c cH c'' c' : ℕ} {B : ℝ}

theorem artin_galois_nonempty_lem_2 {c₁ : ℕ} (h_le_hyp_11060 : IsExpLePred32 L c₁ cH) (S : ConvexMeasureNs30 w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : ConvexMeasureNs884 L} (ht : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.ArtinGaloisNs814 sc.ω β q (CoreArithmeticNs3364.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, h_le_hyp_13302, h_step_hyp_20724, h_mem_hyp_1824⟩ := artin_galois_le_lem_480 S ht
  have hn : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 ht.1 ht.2.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [S.artin_galois_le_lem_1846]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have h_le_hyp_1302 : cH ≤ c' := by have := S.hc'; have := S.prop_fld_290; omega
    exact (pow_le_pow_left₀ (by positivity [g.val_fld_5168]) h_step_hyp_20724 cH).trans
      ((pow_le_pow_right₀ S.prop_fld_584 h_le_hyp_1302).trans S.prop_fld_1188)
  have h_step_hyp_57970 : sc.Y ^ (CoreArithmeticNs3364.depth sc m).n * (g.β * (CoreArithmeticNs3364.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.val_fld_5168])) polynomial_rings_eq_lem_1442.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have matrix_linear_eq_lem_5150 : (q : ℝ) ≤ Real.exp (CoreArithmeticNs3364.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have h_log_le_hyp_998 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have core_arithmetic_eq_lem_3242 := (ConvexMeasureNs30.card_le_of_matrix_lem_2 S).1
    have diff_on_diff_exists_lem_8 : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_998 core_arithmetic_eq_lem_3242) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 diff_on_diff_exists_lem_8
  have hst : ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a β) := by rw [hn]; exact (h_mem_hyp_1824 β).1
  obtain ⟨J⟩ := h_le_hyp_11060 w β (CoreArithmeticNs3364.depth sc m) g hW (a β) q hst (h_mem_hyp_1824 β).2.1 (h_mem_hyp_1824 β).2.2 h_step_hyp_57970 matrix_linear_eq_lem_5150
  obtain ⟨J', -⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right h_le_hyp_13302 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def CoreArithmeticNs3170 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (c : ℕ) (B : ℝ) (a : ConvexMeasureNs884 L) (q : ℕ) : Prop :=
  ∃ m, ArtinGaloisNs2378 w sc c B m a ∧ ConvexMeasureNs1540 w sc m q

open Classical in
def mvpoly_poly_ideal_eq_zero_lem_10 {c₁ : ℕ} (h_le_hyp_11060 : IsExpLePred32 L c₁ cH) (S : ConvexMeasureNs30 w sc c cH c'' c' B) {a : ConvexMeasureNs884 L} {q : ℕ} [NeZero q]
    (h : CoreArithmeticNs3170 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.ArtinGaloisNs814 sc.ω β q (CoreArithmeticNs3364.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (artin_galois_nonempty_lem_2 h_le_hyp_11060 S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def matrix_linear_exists_lem_470 {c₁ : ℕ} (h_le_hyp_11060 : IsExpLePred32 L c₁ cH) (S : ConvexMeasureNs30 w sc c cH c'' c' B) (a : ConvexMeasureNs884 L) (q : ℕ) [NeZero q]
    (X : towerBound → convexMeasureDef_696 w.D q) : w.W.M.F :=
  if h : CoreArithmeticNs3170 w sc c B a q then core_arithmetic_prop_lem_1546 Finset.univ fun β => if a β = 0 then 0 else (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).Y X else 0

open Classical in
theorem artin_galois_le_lem_20 {a : ConvexMeasureNs884 L} {q m : ℕ} (h : CoreArithmeticNs3170 w sc c B a q) (ht : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) :
    (CoreArithmeticNs3364.depth sc (Nat.find h)).n ≤ (CoreArithmeticNs3364.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 h0.1.1 h0.1.2.1, CoreArithmeticNs3364.artin_galois_eq_lem_5298 ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem artin_galois_prop_lem_1656 {a : ConvexMeasureNs884 L} {q : ℕ} (h : CoreArithmeticNs3170 w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [CoreArithmeticNs3364.artin_galois_eq_lem_5298 h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := h0.1
  exact (h_mem_hyp_1824 β).1

end

section
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c cH c'' c' : ℕ} {B : ℝ} (h_le_hyp_11060 : IsExpLePred32 L (c + 10) cH)
  (S : ConvexMeasureNs30 w sc c cH c'' c' B)

theorem polynomial_rings_prop_lem_1122 {m q : ℕ} {a : ConvexMeasureNs884 L} (ht : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) : CoreArithmeticNs3170 w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem matrix_eq_lem_658 {a : ConvexMeasureNs884 L} {q : ℕ} [NeZero q] (h : CoreArithmeticNs3170 w sc c B a q) (X : towerBound → convexMeasureDef_696 w.D q) :
    matrix_linear_exists_lem_470 h_le_hyp_11060 S a q X = core_arithmetic_prop_lem_1546 Finset.univ fun β => if a β = 0 then 0 else (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).Y X := by
  simp only [matrix_linear_exists_lem_470, dif_pos h]

theorem artin_galois_prop_lem_1810 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (ht : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) :
    Eqv (matrix_linear_exists_lem_470 h_le_hyp_11060 S a q) := by
  classical
  have h := polynomial_rings_prop_lem_1122 ht hq
  intro g E hE
  rw [matrix_eq_lem_658 h_le_hyp_11060 S h, matrix_eq_lem_658 h_le_hyp_11060 S h, PlacedTensorLiouville.MatrixLinearNs370.abs_eq_lem_178]
  congr 1
  funext β
  split_ifs
  · exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_972 g
  · exact (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).eqv g E hE

theorem artin_galois_prop_lem_1968 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q) (ht : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs14 (matrix_linear_exists_lem_470 h_le_hyp_11060 S a q X) := by
  classical
  have h := polynomial_rings_prop_lem_1122 ht hq
  rw [matrix_eq_lem_658 h_le_hyp_11060 S h]
  refine AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_prop_lem_1354 w _ fun β _ => ?_
  split_ifs
  · haveI := w.artin_galois_eq_lem_1964
    exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
  · exact (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).coreArithmeticDef_824 X hX

theorem artin_galois_prop_lem_1512 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q) (ht : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X) : ConvexMeasureConeNs2 X (matrix_linear_exists_lem_470 h_le_hyp_11060 S a q X) := by
  classical
  have h := polynomial_rings_prop_lem_1122 ht hq
  rw [matrix_eq_lem_658 h_le_hyp_11060 S h]
  refine AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs402.artin_galois_eq_lem_2052 w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_972 g
  · exact (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).fix X hX

theorem artin_galois_prop_lem_3074 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (X : towerBound → convexMeasureDef_696 w.D q) (ht : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hX : MatrixLinearNs1134 X) : w.ConvexMeasureNs14 (matrix_linear_exists_lem_470 h_le_hyp_11060 S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := polynomial_rings_prop_lem_1122 ht hq
  rw [matrix_eq_lem_658 h_le_hyp_11060 S h]
  obtain ⟨core_arithmetic_eq_lem_3242, hdc, h_card_hyp_30⟩ := S.card_le_of_matrix_lem_2
  have hT := S.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).integrable_integral_eq_of_tendsto_lem = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact FilteredRingGrading.convex_measure_eq_zero_lem_854
    · exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.ConvexMeasureNs14 (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact ArtinGaloisNs2574.convex_measure_eq_zero_lem_998 w (by positivity) (by have := S.prop_fld_584; positivity) (by positivity)
    · exact (mvpoly_poly_ideal_eq_zero_lem_10 h_le_hyp_11060 S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := CoreArithmeticNs1274.log_le_lem_1094 (deriv_norm_integral_le_lem_2 := Fintype.card w.D) hT S.prop_fld_584 rfl core_arithmetic_eq_lem_3242 hdc h_card_hyp_30
    S.prop_fld_290 S.hc' S.prop_fld_2106
  obtain ⟨h1, -⟩ := w.convex_measure_eq_of_log_card_lem_10 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, galois_finrank_card_exists_lem]) w.card_le_lem_8 x (fun _ => 1) sc.ω S.thin.artin_galois_le_lem_506 (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ val_fld_5822) (by have := S.prop_fld_584; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.sum_eq_lem_1440, S.polynomial_rings_iff_lem_178]
  exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h1 hR hH he

theorem artin_galois_eq_lem_2412 (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 w.D q) : matrix_linear_exists_lem_470 h_le_hyp_11060 S (0 : ConvexMeasureNs884 L) q X = 0 := by
  classical
  unfold matrix_linear_exists_lem_470
  split_ifs with h
  · exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun β _ => if_pos rfl
  · rfl

end

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1532
