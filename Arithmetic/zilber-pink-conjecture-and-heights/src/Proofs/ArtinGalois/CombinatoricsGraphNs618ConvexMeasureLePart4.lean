module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1034
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod44
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjLeCard
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3088
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

theorem convex_measure_le_lem_568 {X Y Λ G M : ℝ} (h_step_hyp_61424 : 0 ≤ X) (h_mem_hyp_2608 : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (h_le_hyp_1480 : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) h_le_hyp_6862
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero h_le_hyp_6862 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem artin_galois_le_lem_242 {T β MatrixLinearNs298 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298)
    (h_le_hyp_2400 : MatrixLinearNs298 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + MatrixLinearNs298 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, h_step_hyp_12108, -, hε, -, -, h1, -⟩ :=
    _root_.AnalyticZeroFree.CoreArithmeticNs3166.core_arithmetic_le_lem_5766 (hi := β * T ^ 2) hc hT hβ h_le_hyp_13260 h_le_hyp_2400 he0 he le_rfl hk
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 (by positivity)]
    have prop_fld_20 : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (prop_fld_20.trans hk) h_ne_zero_hyp_1696.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

open Classical in
theorem artin_galois_le_lem_2250 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    0 ≤ MatrixLinearNs2022.MatrixLinearNs298 ∧ 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + MatrixLinearNs2022.MatrixLinearNs298 * sc.G + (B + MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + MatrixLinearNs2022.MatrixLinearNs298 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, h_step_hyp_55652, -, h_mem_hyp_2684, -⟩, -⟩ := h_card_lt_hyp
  have hT := hI.hT
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_11786 : 200 ≤ c := by omega
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 := g.val_fld_5168.le.trans MatrixLinearNs2022.prop_fld_398
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have h_subset_hyp_140 : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 * sc.G := mul_nonneg h_le_hyp_13260 h_ne_zero_hyp_1506
  have h_step_hyp_14068 : 0 ≤ R := le_trans (by positivity) hI.prop_fld_186
  have prop_fld_1940 := hI.hk
  have hB0 : 0 ≤ B := (w.sum_le_lem_770 (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have h_le_hyp_890 : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have h_le_hyp_1204 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ val_fld_5822
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_2354 : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans h_mem_hyp_2684
  have h_step_hyp_10942 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_le_hyp_168 : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ val_fld_2864.le h_step_hyp_10942 187).trans (h_le_hyp_2354 187 (by omega))
  have he0 := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans ((div_le_one val_fld_2864).mpr val_fld_5822)
  refine ⟨h_le_hyp_13260, h_subset_hyp_140, h_step_hyp_14068, hB0, h_le_hyp_890, _root_.AnalyticZeroFree.CoreArithmeticNs3166.core_arithmetic_le_lem_1350 hT (Nat.cast_nonneg k) h_le_hyp_1204 h_le_hyp_168, ?_,
    artin_galois_le_lem_242 h_le_hyp_11786 hT h_step_hyp_55652 h_le_hyp_13260 MatrixLinearNs2022.prop_fld_672 he0 he h_le_hyp_890⟩
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_hyp_61424 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have h_eq_zero_hyp_18 : 0 ≤ 2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have h_mem_hyp_2608 : 0 ≤ ((k : ℝ) + 2) * (2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) h_eq_zero_hyp_18
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (h_le_hyp_2354 10 (by omega))
  have h_le_hyp_8320 : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ h_ne_zero_hyp_1506 (le_div_self h_ne_zero_hyp_1506 he0 he1) 20).trans sc.prop_fld_1558
  have h_le_hyp_1480 : 2 * (((k : ℝ) + 2) * (2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have core_arithmetic_eq_lem_1694 : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ val_fld_5822
      linarith
    have core_arithmetic_prop_lem_2620 : 2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : MatrixLinearNs2022.MatrixLinearNs298 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right MatrixLinearNs2022.prop_fld_672 h_ne_zero_hyp_1506
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have h_step_hyp_41014 : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos val_fld_2864 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul core_arithmetic_eq_lem_1694 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left h_step_hyp_41014 h_ne_zero_hyp_1506
  have h_sum_hyp_258 := convex_measure_le_lem_568 h_step_hyp_61424 h_mem_hyp_2608 hI.hΛ h4 h_le_hyp_8320 (h_le_hyp_2354 1280 (by omega)) h_le_hyp_1480
  have hsum : ((k : ℝ) + 2) * (R + MatrixLinearNs2022.MatrixLinearNs298 * sc.G + (B + MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (MatrixLinearNs2022.MatrixLinearNs298 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact h_sum_hyp_258

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3088

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

open Classical in
theorem log_ne_lem_2 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    ∀ u : 𝓞 L, (∀ v, MatrixLinearNs2022.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : towerBound → 𝓞 L, Loc V₀ → card_abs_prod_le_lem (fun o => V₀ o ≠ MatrixLinearNs2022.V none o + u * MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.ArtinGaloisNs2986 sc MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((((MatrixLinearNs2022.τ • u : 𝓞 L)) : L), 1)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu h_log_hyp_118 V₀ h_step_hyp_53970 h_step_hyp_2350 x hx
  obtain ⟨h_le_hyp_13260, h_subset_hyp_140, h_step_hyp_14068, hB0, h_le_hyp_890, h_step_hyp_34028, hΛ, hnum⟩ := ArtinGaloisNs3088.artin_galois_le_lem_2250 hc h_card_lt_hyp MatrixLinearNs2022 hk hI
  have hT := hI.hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  obtain ⟨hx0, hxA, h_step_hyp_48178⟩ := CombinatoricsGraphNs232.zmod_prop_lem_44 w sc MatrixLinearNs2022.convex_measure_eq_lem_2594 hx h_le_hyp_13260
  have h_mvpoly_poly_mem_hyp_4 : (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • MatrixLinearNs2022.a) = MatrixLinearNs2022.b := by
    funext i m μ
    rfl
  have h_step_hyp_26320 : sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => MatrixLinearNs2022.V (some γ)) →
      dist (w.zmodZmodDef P (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n MatrixLinearNs2022.b E') ≤ MatrixLinearNs2022.MatrixLinearNs298 * sc.e := by
    rw [← h_mvpoly_poly_mem_hyp_4]
    exact h_step_hyp_48178
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ val_fld_5822 (by norm_num)
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_828
    linarith only [h2, h3, h4, h_le_hyp_890]
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.ConvexMeasureNs2124 (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.matrix_linear_exists_lem_470 P 1 (MatrixLinearNs2022.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have coeff_ne_zero_of_val_lem : MatrixLinearNs2022.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((MatrixLinearNs2022.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((MatrixLinearNs2022.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((MatrixLinearNs2022.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((MatrixLinearNs2022.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, ArtinGaloisNs158.artin_galois_eq_lem_9250, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have infPlaceFinPlaceDiscrDef := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((MatrixLinearNs2022.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((MatrixLinearNs2022.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, infPlaceFinPlaceDiscrDef, ha0, mul_nonneg infPlaceFinPlaceDiscrDef ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [infPlaceFinPlaceDiscrDef] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add h_log_hyp_118 (hI.diff_on_diff_exists_lem_8 v)
        _ = 2 * sc.T ^ 2 := by ring
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (card_ne_zero_of_log_lem w hI.hω coeff_ne_zero_of_val_lem (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.zmod_eq_lem_88 (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.matrix_linear_exists_lem_470 P 1 (MatrixLinearNs2022.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) core_arithmetic_eq_lem_15176
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at core_arithmetic_eq_lem_7230
  have matrix_linear_exists_of_surj_lem : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h_le_hyp_6862.le
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, core_arithmetic_exists_lem_758, mul_nonneg core_arithmetic_exists_lem_758 (sq_nonneg sc.T), sq_nonneg sc.T]
  have h_le_hyp_6650 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_le_hyp_6862.le)
  have prop_fld_2334 : sc.ω.ConvexMeasureNs2124 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.matrix_linear_exists_lem_470 P 1 (MatrixLinearNs2022.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ hI.prop_fld_2334 core_arithmetic_eq_lem_7230) (by linarith only [matrix_linear_exists_of_surj_lem]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have val_fld_5684 := fun v => ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (hI.val_fld_5684 v) h_le_hyp_6650 fun P _ hP => hP
  have h_step_hyp_26934 := artin_galois_prop_of_log_card_lem_16 w (T := sc.T ^ 2) (MatrixLinearNs540 := g.β * sc.T ^ 2)
    (e := MatrixLinearNs2022.MatrixLinearNs298 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + MatrixLinearNs2022.MatrixLinearNs298 * sc.G) (B := B + MatrixLinearNs2022.MatrixLinearNs298 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (h_step_hyp_34234 := 1 / 10) (one_le_pow₀ val_fld_5822) (fun P hP => (hI.hn P hP).trans h_step_hyp_26376)
    MatrixLinearNs2022.j MatrixLinearNs2022.τ (hI.hcard.trans h_step_hyp_26376) MatrixLinearNs2022.b hI.hb (le_trans (by norm_num) hI.prop_fld_806) hI.val_fld_3706 hI.hsupp hI.prop_fld_2134 hI.hint
    hI.hk hI.val_fld_2332 hI.heq MatrixLinearNs2022.V hI.hV hI.hω (hI.prop_fld_2202.trans h_step_hyp_26376) hI.prop_fld_166 cN hI.hc hI.diff_on_diff_exists_lem_8 u hu h_log_hyp_118 prop_fld_2334 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_subset_hyp_140) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_subset_hyp_140) val_fld_5684 h_step_hyp_53970 h_step_hyp_2350 (by linarith only [sc.core_arithmetic_lt_lem_244]) hx0
    (CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hxA (le_add_of_nonneg_left h_step_hyp_14068) (le_add_of_nonneg_left hB0) le_rfl) h_step_hyp_26320 h_step_hyp_34028
    (by linarith only [sc.core_arithmetic_lt_lem_244]) (le_trans (mul_le_mul_of_nonneg_left hI.prop_fld_1744 (by positivity)) hI.card_fld) hΛ
  exact h_step_hyp_26934.trans hnum

open Classical in
theorem artin_galois_prop_lem_560 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : ConvexMeasureNs2026.Data2 w.W.M k} {R B : ℝ}
    (hI : ArtinGaloisStruct308 w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B MatrixLinearNs2022.j MatrixLinearNs2022.τ MatrixLinearNs2022.b k MatrixLinearNs2022.V cN D) :
    ∀ x : w.W.M.F,
    w.ArtinGaloisNs2986 sc (MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) MatrixLinearNs2022.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (1, 0)).matrix_linear_eq_lem_3254) (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨h_le_hyp_13260, h_subset_hyp_140, h_step_hyp_14068, hB0, -, h_step_hyp_34028, hΛ, hnum⟩ := ArtinGaloisNs3088.artin_galois_le_lem_2250 hc h_card_lt_hyp MatrixLinearNs2022 hk hI
  have hT := hI.hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  obtain ⟨hx0, hxA, h_step_hyp_48178⟩ := CombinatoricsGraphNs232.zmod_prop_lem_44 w sc (fun i => MatrixLinearNs2022.convex_measure_eq_lem_2594 _) hx h_le_hyp_13260
  have h_mvpoly_poly_mem_hyp_4 : (MatrixLinearNs2022.MatrixLinearNs298.toNNReal •
      (MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ))) =
      MatrixLinearNs2022.b ∘ Equiv.swap (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) := by
    have h_step_hyp_14074 : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, MatrixLinearNs2022.τ)
        (some (Sum.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) = Equiv.swap (none, MatrixLinearNs2022.τ) (some (Sum.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) := by
      convert rfl
    rw [h_step_hyp_14074]
    funext i m μ
    rfl
  have h_step_hyp_26320 : sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E' MatrixLinearNs2022.V →
      dist (w.zmodZmodDef P (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x))
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P sc.n (MatrixLinearNs2022.b ∘ Equiv.swap (none, MatrixLinearNs2022.τ) (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ)) E') ≤ MatrixLinearNs2022.MatrixLinearNs298 * sc.e := by
    rw [← h_mvpoly_poly_mem_hyp_4]
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h_step_hyp_48178 le_rfl fun P _ hP E' h_exp_le_hyp_114 => hP E' ⟨h_exp_le_hyp_114.1, fun α τ' => ?_⟩
    exact (h_exp_le_hyp_114.2 α τ').trans (by linarith only [sc.core_arithmetic_lt_lem_244])
  have h_le_hyp_6650 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_le_hyp_6862.le)
  have prop_fld_2334 := ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hI.prop_fld_2334 h_le_hyp_6650 fun P _ hP => hP
  have val_fld_5684 := fun v => ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (hI.val_fld_5684 v) h_le_hyp_6650 fun P _ hP => hP
  have h_step_hyp_26934 := artin_galois_prop_of_log_card_lem_26 w (T := sc.T ^ 2) (MatrixLinearNs540 := g.β * sc.T ^ 2)
    (e := MatrixLinearNs2022.MatrixLinearNs298 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + MatrixLinearNs2022.MatrixLinearNs298 * sc.G) (B := B + MatrixLinearNs2022.MatrixLinearNs298 * sc.G)
    (h_step_hyp_34234 := 1 / 10) (one_le_pow₀ val_fld_5822) (fun P hP => (hI.hn P hP).trans h_step_hyp_26376)
    MatrixLinearNs2022.j MatrixLinearNs2022.τ (hI.hcard.trans h_step_hyp_26376) MatrixLinearNs2022.b hI.hb (le_trans (by norm_num) hI.prop_fld_806) hI.val_fld_3706 hI.hsupp hI.prop_fld_2134 hI.hint
    hI.hk hI.val_fld_2332 hI.heq MatrixLinearNs2022.V hI.hV hI.hω (hI.prop_fld_2202.trans h_step_hyp_26376) hI.prop_fld_166 cN hI.hc hI.diff_on_diff_exists_lem_8 prop_fld_2334 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_subset_hyp_140) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_subset_hyp_140) val_fld_5684 hx0
    (CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hxA (le_add_of_nonneg_left h_step_hyp_14068) (le_add_of_nonneg_left hB0) le_rfl) h_step_hyp_26320 h_step_hyp_34028
    (by linarith only [sc.core_arithmetic_lt_lem_244]) (le_trans (mul_le_mul_of_nonneg_left hI.prop_fld_1744 (by positivity)) hI.card_fld) hΛ
  exact h_step_hyp_26934.trans hnum

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1452
