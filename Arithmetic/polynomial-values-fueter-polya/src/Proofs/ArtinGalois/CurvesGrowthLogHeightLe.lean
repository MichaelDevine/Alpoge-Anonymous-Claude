module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.MatrixLinear.MatrixLinearPointsNs2PointsMatrixLinearPoints

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128
  MatrixLinearPointsNs2

section Heights
variable {F : Type} [Field F] [NumberField F]

private theorem log_height_le_lem_50 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem artin_galois_le_lem_326 (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _

end Heights

private theorem ncard_lt_lem_2 {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem polynomial_rings_lt_lem_234 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem mvpoly_poly_abs_le_lem_28 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (polynomial_rings_lt_lem_234 hG _).le

private theorem ideal_le_lem_64 (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := mvpoly_poly_abs_le_lem_28 hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem abs_le_lem_2036 (hG : CoreArithmeticNs3170 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (polynomial_rings_lt_lem_234 hG _))

private theorem convex_measure_prop_of_abs_lem_18 (hG : CoreArithmeticNs3170 G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (ideal_le_lem_64 hG hij hb)

private theorem artin_galois_le_lem_536 (hG : CoreArithmeticNs3170 G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem artin_galois_le_lem_2354 (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := convex_measure_prop_of_abs_lem_18 hG hx (le_max_left i j) le_rfl
  have hy' := convex_measure_prop_of_abs_lem_18 hG hy (le_max_right i j) le_rfl
  have h := artin_galois_le_lem_536 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem core_arithmetic_eq_lem_4456 (hG : CoreArithmeticNs3170 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := convex_measure_prop_of_abs_lem_18 hG hx (le_max_left i j) le_rfl
  have hy' := convex_measure_prop_of_abs_lem_18 hG hy (le_max_right i j) le_rfl
  have h := artin_galois_le_lem_536 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem artin_galois_le_lem_1836 (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem artin_galois_prop_lem_2054 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private theorem polynomial_rings_prop_lem_1226 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : Sized2 𝓑 P y g H) (hg : g ≤ g') :
    Sized2 𝓑 P y g' H where
  polynomial_rings_mem_of_has_deriv_deriv_lem := h.polynomial_rings_mem_of_has_deriv_deriv_lem
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  card_le_lem_162 := fun l => (h.card_le_lem_162 l).trans hg
  basis := fun l => ⟨artin_galois_prop_lem_2054 (h.basis l).1 hg le_rfl, artin_galois_prop_lem_2054 (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem core_arithmetic_le_lem_5596 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, polynomial_rings_eq_lem_496, he⟩

private theorem artin_galois_prop_lem_90 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : points_2 F K}
    (hT : ArtinGaloisNs2378 𝓑 y t₀ y₀ a H₁ O) (h_eq_hyp_7622 : ht (value_2 O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (h_le_hyp_6896 : 0 ≤ H₁) :
    WittSubspaceSystemNs 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, diff_det_eq_of_matrix_lem_6, -, hmem, hy, h_step_hyp_59272, hτ, -, -⟩ := hT
  refine ⟨hD, diff_det_eq_of_matrix_lem_6, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have h_eq_hyp_1002 := log_height_le_lem_50 (value_2 O 𝓑.t)
  have h_step_hyp_18096 := log_height_le_lem_50 (value_2 O y)
  have PolynomialRingsNs1846 : ht (value_2 O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (value_2 O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have PolynomialRingsNs1210 : ht (value_2 O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (value_2 O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have PolynomialRingsNs1130 : 1 + H₁ + ht (value_2 O 𝓑.t) + ht (value_2 O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have norm_le_lem_26 : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(h_step_hyp_59272 l).1]
  · nlinarith [(h_step_hyp_59272 l).2]

end Arith

private theorem artin_galois_prop_lem_1394 {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ h_le_hyp_1694 c₆ k₂ K₂ gb h_step_hyp_20200 β : ℕ}
    (hG : CoreArithmeticNs3170 G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * matrix_linear_eq_lem_1754 b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (h_step_hyp_2458 : h_le_hyp_1694 = 2 * a * (1 + a))
    (h_ne_zero_hyp_1800 : c₆ = γ * a + h_le_hyp_1694 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (h_step_hyp_29520 : h_step_hyp_20200 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ h_le_hyp_1694 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * h_step_hyp_20200 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + h_le_hyp_1694 * (1 + a + K₂) + h_le_hyp_1694 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ h_step_hyp_2458 h_ne_zero_hyp_1800 hk₂ hK₂ hgb h_step_hyp_29520 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * matrix_linear_eq_lem_1754 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_le_hyp_1694 := 2 * a * (1 + a) with h_step_hyp_2458
  set c₆ := γ * a + h_le_hyp_1694 * a with h_ne_zero_hyp_1800
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_step_hyp_20200 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_step_hyp_29520
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have MatrixLinearNs380 : b ≤ G^[1] g := le_rfl
  have h_le_hyp_10478 : matrix_linear_eq_lem_1754 b ≤ G^[13] g := by
    have h2 := core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 12 g) (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG MatrixLinearNs380 MatrixLinearNs380) MatrixLinearNs380)
    calc matrix_linear_eq_lem_1754 b = 12 * (b * b * b) := by simp only [matrix_linear_eq_lem_1754]; ring
      _ ≤ _ := convex_measure_prop_of_abs_lem_18 hG h2 (by norm_num) le_rfl
  have h_le_hyp_11592 : g₂ ≤ G^[17] g := by
    have h2 := artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 g) MatrixLinearNs380)
      (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 g) (core_arithmetic_eq_lem_4456 hG h_le_hyp_10478 h_le_hyp_10478))) (abs_le_lem_2036 hG 3 g)
    calc g₂ = 2 * b + 2 * (matrix_linear_eq_lem_1754 b * matrix_linear_eq_lem_1754 b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := convex_measure_prop_of_abs_lem_18 hG h2 (by norm_num) le_rfl
  have MatrixLinearNs2444 : a ≤ G^[18] g := artin_galois_le_lem_1836 hG h_le_hyp_11592
  have h_le_hyp_1916 : γ ≤ G^[18] g := convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_1836 hG MatrixLinearNs380) (by norm_num) le_rfl
  have h_le_hyp_13726 : C₂ ≤ G^[24] g := by
    have h12 := artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 g) MatrixLinearNs380
    have hb2 := artin_galois_le_lem_2354 hG MatrixLinearNs380 (abs_le_lem_2036 hG 2 g)
    have h3 := artin_galois_le_lem_2354 hG h12 (core_arithmetic_eq_lem_4456 hG MatrixLinearNs2444 hb2)
    exact convex_measure_prop_of_abs_lem_18 hG (core_arithmetic_eq_lem_4456 hG MatrixLinearNs2444 (artin_galois_le_lem_2354 hG h3 (core_arithmetic_eq_lem_4456 hG MatrixLinearNs2444 h3))) (by norm_num) le_rfl
  have h_le_hyp_11918 : h_le_hyp_1694 ≤ G^[20] g :=
    convex_measure_prop_of_abs_lem_18 hG (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 g) MatrixLinearNs2444) (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 g) MatrixLinearNs2444))
      (by norm_num) le_rfl
  have h_le_hyp_14516 : c₆ ≤ G^[22] g :=
    convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_2354 hG (core_arithmetic_eq_lem_4456 hG h_le_hyp_1916 MatrixLinearNs2444) (core_arithmetic_eq_lem_4456 hG h_le_hyp_11918 MatrixLinearNs2444)) (by norm_num) le_rfl
  have CoreArithmeticNs1968 : h_le_hyp_1694 * (1 + a) * b ≤ G^[22] g :=
    convex_measure_prop_of_abs_lem_18 hG (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG h_le_hyp_11918 (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 g) MatrixLinearNs2444)) MatrixLinearNs380) (by norm_num) le_rfl
  have schemes_curves_mem_lem_272 : k + 1 ≤ G^[2] (g + k) :=
    convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_2354 hG ((mvpoly_poly_abs_le_lem_28 hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (abs_le_lem_2036 hG 1 (g + k))) (by norm_num) le_rfl
  have h_le_hyp_9714 : k₂ ≤ G^[30] (g + k) := by
    have h := core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 (g + k)) schemes_curves_mem_lem_272)
      (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_14516 le_rfl (by omega))) (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_13726 le_rfl (by omega))
    exact convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl
  have h_le_hyp_3522 : K₂ ≤ G^[32] (g + k) :=
    convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_1836 hG (artin_galois_le_lem_2354 hG (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_11592 le_rfl (by omega)) h_le_hyp_9714)) (by norm_num) le_rfl
  have h_le_hyp_2656 : gb ≤ G^[33] (g + k) := convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_2354 hG (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_11592 le_rfl (by omega)) h_le_hyp_3522)
    (by norm_num) le_rfl
  have h_le_hyp_3120 : h_step_hyp_20200 ≤ G^[40] (g + k) := by
    have h_eq_hyp_5486 := convex_measure_prop_of_abs_lem_18 hG h_le_hyp_13726 le_rfl (by omega : g ≤ g + k)
    have h_le_hyp_14190 := convex_measure_prop_of_abs_lem_18 hG h_le_hyp_11592 le_rfl (by omega : g ≤ g + k)
    have h := core_arithmetic_eq_lem_4456 hG (artin_galois_le_lem_1836 hG h_le_hyp_2656) (artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG
      (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 (g + k)) h_le_hyp_3522)
      (core_arithmetic_eq_lem_4456 hG h_le_hyp_3522 h_eq_hyp_5486)) (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 (g + k)) h_le_hyp_14190) h_eq_hyp_5486))
    exact convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_14516 (by norm_num) le_rfl).trans (hL' g)
  have h_step_hyp_5908 : h_le_hyp_1694 * (1 + a) * b ≤ G' g := (convex_measure_prop_of_abs_lem_18 hG CoreArithmeticNs1968 (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * h_step_hyp_20200 ≤ g' := by
    have h := core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 (g + k)) schemes_curves_mem_lem_272)
      (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_14516 le_rfl (by omega))) h_le_hyp_3120
    exact ((convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have MatrixLinearNs2338 : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 (g + k)) (core_arithmetic_eq_lem_4456 hG (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_1916 le_rfl (by omega))
      (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 (g + k)) h_le_hyp_3522))
    exact (convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl).trans (hL' _)
  have h_step_hyp_3566 : 1 + h_le_hyp_1694 * (1 + a + K₂) + h_le_hyp_1694 * (1 + a) * b ≤ G' (g + k) := by
    have hc := convex_measure_prop_of_abs_lem_18 hG h_le_hyp_11918 le_rfl (by omega : g ≤ g + k)
    have ha' := convex_measure_prop_of_abs_lem_18 hG MatrixLinearNs2444 le_rfl (by omega : g ≤ g + k)
    have h := artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 (g + k)) (core_arithmetic_eq_lem_4456 hG hc
      (artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG (abs_le_lem_2036 hG 1 (g + k)) ha') h_le_hyp_3522))) (convex_measure_prop_of_abs_lem_18 hG CoreArithmeticNs1968 le_rfl (by omega))
    exact (convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl).trans (hL' _)
  have MatrixLinearNs224 : G gb ≤ g' := ((convex_measure_prop_of_abs_lem_18 hG (artin_galois_le_lem_1836 hG h_le_hyp_2656) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have PolynomialRingsNs1828 : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have h_le_hyp_14190 := convex_measure_prop_of_abs_lem_18 hG h_le_hyp_11592 le_rfl hx
    have ha' := convex_measure_prop_of_abs_lem_18 hG MatrixLinearNs2444 le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := core_arithmetic_eq_lem_4456 hG (artin_galois_le_lem_2354 hG
        (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 8 _) (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG h_le_hyp_14190 h_le_hyp_14190) h_le_hyp_14190))
        (abs_le_lem_2036 hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := core_arithmetic_eq_lem_4456 hG (artin_galois_le_lem_2354 hG h_le_hyp_14190 (abs_le_lem_2036 hG 2 _)) (artin_galois_le_lem_2354 hG h_le_hyp_14190 (abs_le_lem_2036 hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG (artin_galois_le_lem_2354 hG hβ' ha') (core_arithmetic_eq_lem_4456 hG (core_arithmetic_eq_lem_4456 hG (abs_le_lem_2036 hG 2 _) h_le_hyp_14190)
      (artin_galois_le_lem_1836 hG hsq))) (artin_galois_le_lem_1836 hG (artin_galois_le_lem_2354 hG (convex_measure_prop_of_abs_lem_18 hG h_le_hyp_2656 le_rfl (by omega)) hN))
    exact (convex_measure_prop_of_abs_lem_18 hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, h_step_hyp_5908, A2, MatrixLinearNs2338, h_step_hyp_3566, MatrixLinearNs224, PolynomialRingsNs1828⟩

private theorem artin_galois_prop_lem_1154
    {a γ Gg h_step_hyp_20200 c₆ h_le_hyp_1694 K₂ k₂ C₂ b g₂ h_step_hyp_57040 k g' H hgt H₁ H₂ S artinGaloisDef_162 h_discr_finrank_eq_hyp E h_step_hyp_1138 h_step_hyp_29602 hP' τ w
    tt polynomialRingsDef_766 : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (h_le_hyp_2752 : 0 ≤ h_step_hyp_57040) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (h_le_hyp_9936 : 0 ≤ h_discr_finrank_eq_hyp) (hS0 : 0 ≤ S)
    (h_step_hyp_28366 : k₂ = 2 * (k + 1) * c₆ * C₂) (h_step_hyp_17340 : h_step_hyp_20200 = h_step_hyp_57040 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (h_step_hyp_52608 : h_le_hyp_1694 = 2 * a * (1 + a)) (h_le_hyp_6142 : γ * a ≤ c₆) (h_le_hyp_9646 : h_le_hyp_1694 * a ≤ c₆)
    (A1 : c₆ ≤ h_step_hyp_1138) (h_step_hyp_5908 : h_le_hyp_1694 * (1 + a) * b ≤ h_step_hyp_1138) (A2 : 2 * (k + 1) * c₆ * h_step_hyp_20200 ≤ g')
    (MatrixLinearNs2338 : 1 + γ * (1 + K₂) ≤ h_step_hyp_29602) (h_step_hyp_3566 : 1 + h_le_hyp_1694 * (1 + a + K₂) + h_le_hyp_1694 * (1 + a) * b ≤ h_step_hyp_29602)
    (hE : H / (k + 1) + h_step_hyp_1138 * h_discr_finrank_eq_hyp + h_step_hyp_29602 ≤ E) (h_step_hyp_53950 : H₁ = b * (1 + hgt)) (h_step_hyp_22232 : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (h_step_hyp_62534 : artinGaloisDef_162 = h_step_hyp_57040 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + h_discr_finrank_eq_hyp)
    (h_le_hyp_5876 : hP' ≤ Gg * (1 + (a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂))) (h_le_hyp_714 : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (h_ne_hyp_304 : tt ≤ a * (1 + H₁ + τ + w)) (h_step_hyp_19990 : polynomialRingsDef_766 ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + polynomialRingsDef_766 ≤ h_step_hyp_1138 * hgt + E := by
  have h_ne_zero_hyp_280 : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have h_le_hyp_9188 : 0 ≤ H₂ := by rw [h_step_hyp_22232]; positivity
  have h_le_hyp_6896 : 0 ≤ H₁ := by rw [h_step_hyp_53950]; positivity
  have h_le_hyp_8902 : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans h_le_hyp_6142
  have h_lt_hyp_1760 : 0 < k + 1 := by linarith
  have hX : h_step_hyp_57040 * (1 + K₂ * (1 + H₂) + S) ≤ h_step_hyp_20200 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [h_step_hyp_22232]; linarith
    have matrix_linear_eq_lem_9940 : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [h_step_hyp_22232] at hS; linarith
    rw [h_step_hyp_17340, mul_assoc]
    exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 h_le_hyp_2752
  have h_le_hyp_1258 : artinGaloisDef_162 ≤ h_step_hyp_20200 * u / (g' + 1) + h_discr_finrank_eq_hyp := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [h_step_hyp_62534]; linarith
  have h_le_hyp_686 : 0 ≤ artinGaloisDef_162 := by rw [h_step_hyp_62534]; positivity
  have h_le_hyp_916 : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have h_le_hyp_5984 : 0 ≤ k₂ := by rw [h_step_hyp_28366]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [h_step_hyp_22232]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), h_step_hyp_28366]
    linarith
  have hgg : c₆ * (h_step_hyp_20200 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (h_step_hyp_20200 * u / (g' + 1)) = c₆ * h_step_hyp_20200 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h_le_hyp_7606 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one h_lt_hyp_1760]; linarith
    linarith
  have h_le_hyp_1738 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have h_prod_ne_zero_hyp_6 : 0 ≤ artinGaloisDef_162 + H₂ / (k₂ + 1) := by
    have h_le_hyp_5984 : 0 ≤ k₂ := by rw [h_step_hyp_28366]; positivity
    positivity
  have h_step_hyp_31702 : c₆ * (artinGaloisDef_162 + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + h_step_hyp_1138 * h_discr_finrank_eq_hyp := by
    have e1 : c₆ * artinGaloisDef_162 ≤ c₆ * (h_step_hyp_20200 * u / (g' + 1)) + c₆ * h_discr_finrank_eq_hyp := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_le_hyp_1258 h_le_hyp_8902
    have e2 : c₆ * h_discr_finrank_eq_hyp ≤ h_step_hyp_1138 * h_discr_finrank_eq_hyp := mul_le_mul_of_nonneg_right A1 h_le_hyp_9936
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) h_prod_ne_zero_hyp_6
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂)) :=
      h_le_hyp_5876.trans (mul_le_mul_of_nonneg_right h_le_hyp_714 hB0)
    have matrix_linear_eq_lem_9940 : γ * a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) ≤ c₆ * (artinGaloisDef_162 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right h_le_hyp_6142 h_prod_ne_zero_hyp_6
    have matrix_linear_eq_lem_662 : γ * (1 + (a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) := by ring
    linarith
  · have h_le_hyp_13960 : 0 ≤ h_le_hyp_1694 := by rw [h_step_hyp_52608]; positivity
    have e1 : tt + polynomialRingsDef_766 ≤ h_le_hyp_1694 * (1 + H₁ + τ) := by
      have matrix_linear_eq_lem_9940 : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have matrix_linear_eq_lem_8308 : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = h_le_hyp_1694 * (1 + H₁ + τ) := by rw [h_step_hyp_52608]; ring
      linarith
    have matrix_linear_eq_lem_662 : h_le_hyp_1694 * (1 + H₁ + τ) ≤ h_le_hyp_1694 * (1 + H₁ + (a * (1 + H₁ + artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) h_le_hyp_13960
    have core_arithmetic_eq_lem_18972 : h_le_hyp_1694 * a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) ≤ c₆ * (artinGaloisDef_162 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      h_le_hyp_9646 h_prod_ne_zero_hyp_6
    have core_arithmetic_eq_lem_2660 : h_le_hyp_1694 * (1 + a) * b * hgt ≤ h_step_hyp_1138 * hgt := mul_le_mul_of_nonneg_right h_step_hyp_5908 hp0
    have artin_galois_ne_zero_lem_828 : h_le_hyp_1694 * (1 + H₁ + (a * (1 + H₁ + artinGaloisDef_162 + H₂ / (k₂ + 1)) + K₂)) =
        h_le_hyp_1694 * (1 + a + K₂) + h_le_hyp_1694 * (1 + a) * b + h_le_hyp_1694 * (1 + a) * b * hgt +
          h_le_hyp_1694 * a * (artinGaloisDef_162 + H₂ / (k₂ + 1)) := by rw [h_step_hyp_53950]; ring
    linarith

theorem artin_galois_eq_lem_6176 : IsArtinGaloisEqPred1552 := by
  intro h_subset_hyp_122 h_mem_hyp_3848 h_ne_zero_hyp_1314 G G' hL h_step_hyp_11990 h_step_hyp_12456 h_eq_hyp_8100 h_mem_hyp_4116 hNM N Q err h_step_hyp_48964 F K _ _ _ _ P t y g k g' H E T
    hC hgen hM IsPolyCoeffNatDegLePred6 h_step_hyp_35220 h_step_hyp_36386 hg' hQ hcard hE
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := h_step_hyp_12456 F K P t y g (height_2 P) hC hM IsPolyCoeffNatDegLePred6 le_rfl
  have hP0 : 0 ≤ height_2 P := artin_galois_le_lem_326 P
  have h_ne_zero_hyp_280 : 0 ≤ H := hP0.trans h_step_hyp_35220
  obtain ⟨-, -, h_step_hyp_19942, -, -⟩ := h_mem_hyp_3848 F K 𝓑
  set b := G g with hb
  set r := b + 2 * matrix_linear_eq_lem_1754 b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * matrix_linear_eq_lem_1754 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_le_hyp_1694 := 2 * a * (1 + a) with h_step_hyp_2458
  set c₆ := γ * a + h_le_hyp_1694 * a with h_ne_zero_hyp_1800
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_step_hyp_20200 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_step_hyp_29520
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have h_le_hyp_1642 : genus F K ≤ b := h_step_hyp_19942.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (polynomial_rings_lt_lem_234 hG g)
  have polynomial_rings_lt_lem_106 : 1 ≤ a := (Nat.zero_le g₂).trans_lt (polynomial_rings_lt_lem_234 hG g₂)
  have h_le_hyp_5108 : b ≤ g₂ := by omega
  obtain ⟨A1, h_step_hyp_5908, A2, MatrixLinearNs2338, h_step_hyp_3566, MatrixLinearNs224, PolynomialRingsNs1828⟩ := artin_galois_prop_lem_1394 (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ h_step_hyp_2458
    h_ne_zero_hyp_1800 hk₂ hK₂ hgb h_step_hyp_29520 hβ
  have hS₂ : Sized2 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + height_2 P)) := polynomial_rings_prop_lem_1226 hS₁ h_le_hyp_5108
  obtain ⟨ArtinGaloisNs2700, h_step_hyp_61488, h_eq_hyp_1204⟩ := ncard_le_lem_6 h_subset_hyp_122 h_step_hyp_11990 hC hS₂ (artin_galois_prop_lem_2054 ht₀ h_le_hyp_5108 le_rfl)
    (artin_galois_prop_lem_2054 hy₀ h_le_hyp_5108 le_rfl) hM.transcendental polynomial_rings_lt_lem_106
  have h_eq_hyp_6278 : ArtinGaloisNs2700.encard ≤ ((β : ℕ) : ℕ∞) := h_step_hyp_61488
  set H₁ : ℝ := (b : ℝ) * (1 + height_2 P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have h_le_hyp_6896 : 0 ≤ H₁ := by positivity
  have h_le_hyp_4122 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have h_le_hyp_15058 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ polynomial_rings_lt_lem_106
  have h_le_hyp_9188 : 0 ≤ H₂ := by positivity
  have h_le_hyp_3306 : H₁ ≤ H₂ := h_le_hyp_4122.trans (by rw [hH₂]; gcongr)
  have h_step_hyp_25914 : ∀ O ∈ T \ ArtinGaloisNs2700, WittSubspaceSystemNs 𝓑 y₁ H₂ O := fun O hO => by
    have h := artin_galois_prop_lem_90 (h_eq_hyp_1204 O hO.2) (h_step_hyp_36386 O hO.1) (by exact_mod_cast polynomial_rings_lt_lem_106) (by positivity) h_ne_zero_hyp_280
      h_le_hyp_4122 h_le_hyp_6896
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have h_step_hyp_13168 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [PolynomialRingsNs1828, Nat.zero_le (G (gb + N g'))]
  have h_step_hyp_29446 : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [PolynomialRingsNs1828, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have val_fld_5822 : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ ArtinGaloisNs2700).encard :=
    ncard_lt_lem_2 h_eq_hyp_6278 hcard h_step_hyp_13168
  obtain ⟨q, h_step_hyp_43328, h_eq_hyp_5920⟩ := matrix_linear_mem_of_card_ncard_lem h_subset_hyp_122 h_mem_hyp_3848 h_step_hyp_11990 hS₂ (T \ ArtinGaloisNs2700)
    (fun O hO => (h_eq_hyp_1204 O hO.2).2.2.2.1) (fun O hO => (h_eq_hyp_1204 O hO.2).2.2.1) val_fld_5822
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.WittSubspaceNs16 by omega)
  obtain ⟨PolynomialRingsNs922⟩ := h_ne_zero_hyp_1314 F K hC 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Option (𝓑.WittSubspaceNs16 ⊕ Fin r))
  let j : 𝓑.WittSubspaceNs16 ↪ Option (𝓑.WittSubspaceNs16 ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have h_step_hyp_41814 : Fintype.card (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) = Fintype.card 𝓑.WittSubspaceNs16 + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have h_card_hyp_146 : Fintype.card (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) ≤ g₂ := by
    rw [h_step_hyp_41814]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, h_step_hyp_16826, B, h_ne_zero_hyp_902, hΦ, h𝒰, hSc, h_step_hyp_60028, h_step_hyp_14858, h_step_hyp_4314, hB, hfin⟩ :=
    h_mem_hyp_4116 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) PolynomialRingsNs922 j none a₀ a₁ hS₂ h_le_hyp_3306
      (fun c => h_step_hyp_25914 _ (h_step_hyp_43328 c)) h_eq_hyp_5920 h_card_hyp_146 ho ha01
  have h_step_hyp_55402 : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ ArtinGaloisNs2700).encard :=
    ncard_lt_lem_2 h_eq_hyp_6278 hcard h_step_hyp_29446
  have val_fld_6406 : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ ArtinGaloisNs2700) \ B).encard :=
    ncard_lt_lem_2 (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) h_step_hyp_55402 le_rfl
  have h_le_hyp_1542 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (polynomial_rings_lt_lem_234 hG _)
  have h_le_hyp_9652 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast h_le_hyp_1542
    nlinarith
  obtain ⟨x, z, hx, h_step_hyp_61088, h_mem_hyp_1992, h_step_hyp_47216⟩ :=
    h_eq_hyp_8100 N Q err h_step_hyp_48964 F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.WittSubspaceNs16 (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) (Fin n) PolynomialRingsNs922 q Φ 𝒰 S ((T \ ArtinGaloisNs2700) \ B) hS₂.model 𝓑.prop_fld_716
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (h_le_hyp_3306.trans h_le_hyp_9652)) (fun c => (h_step_hyp_25914 _ (h_step_hyp_43328 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => artin_galois_prop_lem_2054 (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, core_arithmetic_le_lem_5596 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) MatrixLinearNs224 hQ val_fld_6406
  set h_discr_finrank_eq_hyp := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with h_le_hyp_9936
  have h_le_hyp_7290 : 0 ≤ h_discr_finrank_eq_hyp := le_max_left _ _
  have h_step_hyp_6616 : 0 ≤ ∑ i, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (log_height_le_lem_50 _) (log_height_le_lem_50 _)
  set artinGaloisDef_162 : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁))) /
    (g' + 1) + h_discr_finrank_eq_hyp with h_step_hyp_53932
  have h_le_hyp_686 : 0 ≤ artinGaloisDef_162 := by positivity
  obtain ⟨h_step_hyp_10380, diff_det_eq_of_matrix_lem_6, h_le_hyp_3500, h_prod_mem_hyp_4⟩ := hfin x z artinGaloisDef_162 h_le_hyp_686
    (fun i => ⟨(hx i).1.2, h_step_hyp_25914 _ (hx i).1.1, (hx i).2.1⟩) h_step_hyp_61088 h_mem_hyp_1992
    (h_step_hyp_47216 Ξ h_step_hyp_60028 fun i w hw => h_step_hyp_4314 i w (Or.inl hw))
    (h_step_hyp_47216 h_step_hyp_16826 h_step_hyp_14858 fun i w hw => h_step_hyp_4314 i w (Or.inr hw))
  have h_le_hyp_15442 : genus F K + 2 * matrix_linear_eq_lem_1754 (genus F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) := by
    have h1 : matrix_linear_eq_lem_1754 (genus F K) ≤ matrix_linear_eq_lem_1754 b := by
      simp only [matrix_linear_eq_lem_1754]; gcongr
    have h2 : matrix_linear_eq_lem_1754 (genus F K) ^ 2 ≤ matrix_linear_eq_lem_1754 b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [h_step_hyp_41814]; omega
  obtain ⟨P', t', y', h_step_hyp_48954, h_finrank_le_hyp_42, h_step_hyp_14656⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) PolynomialRingsNs922 j none a₀ a₁
    x z hC hS₂.smooth ho h_le_hyp_15442 (fun i => h_step_hyp_25914 _ (hx i).1.1) h_step_hyp_61088 diff_det_eq_of_matrix_lem_6 h_le_hyp_3500 h_prod_mem_hyp_4
  have hsx : ∑ i, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (value_2 (x i) 𝓑.t) + ht (value_2 (x i) y₁))
        ≤ ∑ _i : Option (𝓑.WittSubspaceNs16 ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := h_step_hyp_25914 _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.WittSubspaceNs16 ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_hyp_146) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, h_step_hyp_33484, h_step_hyp_61702⟩ := h_eq_hyp_1204 (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := artin_galois_prop_lem_1154 (a := a) (γ := γ) (Gg := G (genus F K)) (h_step_hyp_20200 := h_step_hyp_20200) (c₆ := c₆)
    (h_le_hyp_1694 := h_le_hyp_1694)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (h_step_hyp_57040 := G gb) (k := k) (g' := g')
    (h_step_hyp_1138 := G' g) (h_step_hyp_29602 := G' (g + k)) (by exact_mod_cast polynomial_rings_lt_lem_106) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 h_step_hyp_35220 h_le_hyp_7290 h_step_hyp_6616
    (by rw [hk₂]; push_cast; ring) (by rw [h_step_hyp_29520]; push_cast; ring) (by rw [h_step_hyp_2458]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show h_le_hyp_1694 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast h_step_hyp_5908) (by exact_mod_cast A2) (by exact_mod_cast MatrixLinearNs2338)
    (by exact_mod_cast h_step_hyp_3566) hE rfl rfl hsx rfl h_step_hyp_14656 (by exact_mod_cast hG.1 h_le_hyp_1642) (h_step_hyp_10380 none) hy1
    h_step_hyp_33484 h_step_hyp_61702
  exact ⟨⟨P', t', y', h_step_hyp_48954, h_finrank_le_hyp_42, e1⟩, x none, (hx none).1.1.1, e2⟩

end Corollaries.Curves
