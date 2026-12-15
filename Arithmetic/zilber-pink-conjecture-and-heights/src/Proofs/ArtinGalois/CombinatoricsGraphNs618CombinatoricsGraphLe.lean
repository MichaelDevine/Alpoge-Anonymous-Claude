module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart61
public import Proofs.CoreArithmetic.FieldConvexMeasureBij
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

namespace ArtinGaloisNs2282

theorem combinatorics_graph_le_lem_430 {d artinGaloisDef_1328 G e : ℝ} (hd : 1 ≤ d) (h_le_hyp_6002 : d ≤ G) (hc1 : 1 ≤ artinGaloisDef_1328) (polyCoeffSumDef_2 : artinGaloisDef_1328 ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + artinGaloisDef_1328 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have diff_on_diff_exists_lem_8 : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have h_step_hyp_40434 : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have val_fld_5570 : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + artinGaloisDef_1328 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ artinGaloisDef_1328 * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this h_log_le_hyp_998
    nlinarith
  have hI : d * G + artinGaloisDef_1328 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : artinGaloisDef_1328 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul polyCoeffSumDef_2 h_le_hyp_6002 core_arithmetic_exists_lem_828.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right h_le_hyp_6002 h_ne_zero_hyp_1506.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + artinGaloisDef_1328 * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul h_le_hyp_6002 _ (by positivity) h_ne_zero_hyp_1506.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ core_arithmetic_exists_lem_828.le h_le_hyp_6002 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have h_le_hyp_8662 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right h_le_hyp_8662 (by positivity)
      _ = G ^ 20 := by ring
  have h_le_hyp_14096 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) h_le_hyp_14096
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem artin_galois_eq_zero_of_prime_zmod_lem_4 (polynomial_rings_lt_lem_158 : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (n : ℕ) {E : towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 E) : polynomial_rings_lt_lem_158.cone_2 P n 0 E = 0 := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
  split_ifs with h7
  · have h := AnalyticZeroFree.Cone.artin_galois_mem_lem_746 (polynomial_rings_lt_lem_158.sys P h7) (convex_measure_mem_lem_426 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.convex_measure_eq_zero_lem_566]
    exact CoreArithmeticNs3666.zero_smul' _
  · rfl

theorem convex_measure_eq_zero_lem_460 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (s : Finset σ) :
    core_arithmetic_prop_lem_1546 s (fun _ => (0 : X)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2852]

theorem artin_galois_eq_zero_lem_398 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {σ : Type} (u : σ → X) :
    core_arithmetic_prop_lem_1546 (∅ : Finset σ) u = 0 := by
  unfold core_arithmetic_prop_lem_1546
  simp

end ArtinGaloisNs2282

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
theorem abs_zmod_eq_lem_6 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun o τ' => E τ' o) ∧
      |norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X) - norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2)
        fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_13692 := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_step_hyp_38058 : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) val_fld_2864.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  by_cases coeff_ne_zero_of_val_lem : ∃ τ₀, (γ, τ₀) ∈ injSumDef_2
  swap
  · push_neg at coeff_ne_zero_of_val_lem
    obtain ⟨PolynomialRingsNs1206, -, -, h_step_hyp_4904, -⟩ := disjoint_exists_lem_62 ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => PolynomialRingsNs1206 o τ', h_step_hyp_4904, ?_⟩
    have h1 : w.artinGaloisDef_1486 injSumDef_2 J γ X = 0 := by
      unfold CombinatoricsGraphNs232.artinGaloisDef_1486
      rw [show (fun τ' => if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (coeff_ne_zero_of_val_lem τ')]
      exact ArtinGaloisNs2282.convex_measure_eq_zero_lem_460 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2) = ∅ := by
      ext τ'; simp [coeff_ne_zero_of_val_lem τ']
    rw [h1, h2, ArtinGaloisNs2282.artin_galois_eq_zero_lem_398]
    simpa [norm_integral_eq_of_measurable_lem] using h_step_hyp_38058
  obtain ⟨τ₀, h₀⟩ := coeff_ne_zero_of_val_lem
  have hω : w.ArtinGaloisNs846 sc.ω := (J ⟨(γ, τ₀), h₀⟩).artin_galois_le_lem_506
  have h_step_hyp_17890 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.finrank_card_le_lem_2]; exact IsGalois.card_aut_eq_finrank ℚ L
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
    have := sc.tot_deg_le_lem_36; rw [le_div_iff₀ val_fld_2864] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have h_step_hyp_14776 := sc.polynomial_rings_le_lem_1844
  have h_le_hyp_1206 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ val_fld_2864]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have h_mem_hyp_2592 : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.computable_exists_lem_38 P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have h_step_hyp_32994 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_eq_hyp_4374 := (J ⟨(γ, τ₀), h₀⟩).hat
  have h_log_hyp_70 := (J ⟨(γ, τ₀), h₀⟩).log_le_fld_12
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ (AlgebraicNumbers γ : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_11334 : (8 : ℝ) ≤ (AlgebraicNumbers γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have h_log_eq_hyp_6 : 2 ≤ Real.log (AlgebraicNumbers γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ injSumDef_2 then (J ⟨(γ, τ'), h⟩).Y X else 0
  have combinatorics_graph_ne_zero_lem_98 : w.artinGaloisDef_1486 injSumDef_2 J γ X = core_arithmetic_prop_lem_1546 Finset.univ x := rfl
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ injSumDef_2
    · simp only [x, dif_pos h]; exact CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w (J ⟨(γ, i), h⟩).toArtinGaloisNs814 hX
    · simp only [x, dif_neg h]; exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.ConvexMeasureNs14 (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ injSumDef_2
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, ConvexMeasureBasicNs2.mono ConvexMeasureBasicNs2.mvpoly_poly_eq_lem_20 h_ne_zero_hyp_1506 h_ne_zero_hyp_1506, by simp; exact he0.le⟩
  have hΛ := ArtinGaloisNs2282.combinatorics_graph_le_lem_430 core_arithmetic_eq_lem_3242 (hdc.trans (hc.trans h_step_hyp_14776)) (core_arithmetic_eq_lem_3242.trans hdc) (hc.trans h_step_hyp_14776)
    (h_le_hyp_13692.trans h_step_hyp_14776) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, h_step_hyp_17890]) w.card_le_lem_8 x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) h_ne_zero_hyp_1506 he0 (by linarith) he0 rfl (hΛ.trans sc.prop_fld_1558)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2), sc.ω.ConvexMeasureNs2124 sc.e fun P =>
      ∀ h : (γ, τ') ∈ injSumDef_2, ∀ E : towerBound → ZMod ((P : ℕ) ^ sc.n),
        w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ') (X o)) →
          dist (w.zmodZmodDef P ((J ⟨(γ, τ'), h⟩).Y X)) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact ConvexMeasureNs10.ConvexMeasureNs2124.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have h_step_hyp_38256 := sc.ω.matrix_linear_mem_lem_1724 _ (fun _ => sc.e) _ hn
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_step_hyp_38256 hcomm
  have h_eq_hyp_3116 : ((Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2).card : ℝ) ≤ Fintype.card w.D := by
    rw [← h_step_hyp_17890]; exact_mod_cast Finset.card_filter_le _ _
  have h_step_hyp_34028 : ∑ h_step_hyp_16500 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right h_eq_hyp_3116 he0.le
    linarith
  obtain ⟨P, h_step_hyp_36616, h_mem_hyp_3346, hPc⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ core_arithmetic_eq_lem_7230 h_step_hyp_34028
  simp only [one_smul] at hPc
  have h_mem_hyp_2072 : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 h_step_hyp_36616)
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have h_eq_hyp_5106 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
  have h_step_hyp_10548 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (AlgebraicNumbers γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ AlgebraicNumbers γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (AlgebraicNumbers γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have h_mem_hyp_2086 : (0 : ℝ) < (AlgebraicNumbers γ : ℝ) := by linarith
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (AlgebraicNumbers γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ h_mem_hyp_2086]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left h_eq_hyp_5106 (by linarith)
    nlinarith
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78⟩ := w.card_zmod_eq_of_prime_lem_6 h_mem_hyp_2072 sc.n (q := fun _ : Unit => AlgebraicNumbers γ) (AlgebraicNumbers γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (ArtinGaloisNs2600.artin_galois_eq_lem_10488 hX)
  let E : (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n) := fun τ' => h_mvpoly_poly_hyp_118 ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have h_step_hyp_57612 : MatrixLinearNs1134 (fun o τ' => E τ' o) := by
    have h1 := h_ideal_hyp_78.1
    exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 (by convert h1) hbij
  have h_mem_hyp_1912 : ∀ τ', MatrixLinearNs1134 (E τ') := by
    intro τ'
    have h1 := h_ideal_hyp_78.1
    exact (convex_measure_iff_lem_316.1 (by convert h1)).1 ((), τ')
  have h_step_hyp_41668 : ∀ τ', w.ConvexMeasureNs1418 P sc.n sc.τ (E τ') (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ') (X o)) := by
    intro τ'
    refine ⟨h_mem_hyp_1912 τ', ?_⟩
    have h := h_ideal_hyp_78.2 () τ'
    simp only [← w.artin_galois_eq_lem_4820] at h
    exact h.trans h_sum_hyp_8
  have h_abs_hyp_36 : ∀ τ', dist (w.zmodZmodDef P (x τ')) (w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ injSumDef_2
    · simp only [x, dif_pos h]
      exact h_mem_hyp_3346 τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (h_step_hyp_41668 τ')
    · simp only [x, dif_neg h, w.core_arithmetic_eq_zero_lem_196, ha0 _ h]
      rw [ArtinGaloisNs2282.artin_galois_eq_zero_of_prime_zmod_lem_4 w.combinatoricsGraphDef_32 P sc.n (h_mem_hyp_1912 τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P (x τ'))
      (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc _ ≤ ∑ h_step_hyp_16500 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => h_abs_hyp_36 τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_hyp_17890]
  have hst : ∀ α, ConvexMeasureNs1910 sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ injSumDef_2
    · exact (J ⟨(γ, α), h⟩).convex_measure_eq_lem_2594
    · rw [ha0 _ h]; exact ArtinGaloisNs2282.convex_measure_mem_lem_426 sc.n
  have h_mem_hyp_1406 : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun τ' => (γ, τ') ∈ injSumDef_2)
      fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ')) =
      core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ') :=
    w.combinatoricsGraphDef_32.convex_measure_eq_of_prime_zmod_lem_46 P sc.n (fun τ' => a (γ, τ')) hst E h_step_hyp_57612 _ id (fun i _ j _ h => h) h_mem_hyp_1406
  refine ⟨P, h_step_hyp_36616, E, h_step_hyp_57612, ?_⟩
  rw [hcone, combinatorics_graph_ne_zero_lem_98, ← (w.artin_galois_eq_lem_10470 h_mem_hyp_2072 (core_arithmetic_prop_lem_1546 Finset.univ x)).2]
  refine (ConvexMeasureNs64.abs_le_lem_786 _ _).trans ?_
  refine (dist_triangle _ (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => w.zmodZmodDef P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [h_step_hyp_17890]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem zmod_prop_lem_6 [DecidableEq (L ≃ₐ[ℚ] L)] {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ injSumDef_2) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun o τ' => E τ' o) ∧
      |norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X) - norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := abs_zmod_eq_lem_6 w injSumDef_2 ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398
