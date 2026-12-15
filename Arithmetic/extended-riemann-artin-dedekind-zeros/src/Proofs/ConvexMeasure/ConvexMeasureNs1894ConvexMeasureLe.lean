module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488Zmod216
public import Proofs.ConvexMeasure.ConvexMeasureNs1362ContMeasurableLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1894Measurable
public import Proofs.ConvexMeasure.ConvexMeasureNs1894EquivsConvexMeasure118
public import Proofs.ConvexMeasure.ConvexMeasureNs1894ConvexMeasure462
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem convex_measure_le_lem_3648 (L : ConvexMeasureStruct52 p n) {CoreArithmeticNs1920 : AbsAbsStruct r}
    (h_step_hyp_33158 : ∀ i j μ, μ ∈ IsAbsLePred30 L.a → convexMeasureDef_196 r L.a L.b L.c i j μ ≤ CoreArithmeticNs1920 i j μ) :
    ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_196 r L.a L.b L.c i j μ ≤ measurableDef (IsAbsLePred30 L.a) CoreArithmeticNs1920 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ IsAbsLePred30 (L.a : ℝ)
  · simpa [measurableDef, Set.indicator_of_mem hμ] using h_step_hyp_33158 i j μ hμ
  · simp [convexMeasureDef_196, Set.indicator_apply, hμ]

theorem convex_measure_ne_zero_lem_86 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {j : ℕ} {μ : ℝ} (h_step_hyp_13950 : μ ∉ IsAbsLePred30 L.a)
    (hμB : μ ∈ B) (hj : j < L.PolynomialRingsNs1632) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ h_step_hyp_13950, if_pos ⟨by omega, hμB⟩]
  have h := L.prop_fld_2168 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem convex_measure_le_lem_1478 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {CoreArithmeticNs1920 : AbsAbsStruct r}
    (h_ne_zero_hyp_806 : ∀ i j μ, μ ∉ IsAbsLePred30 L.a → CoreArithmeticNs1920 i j μ = CoreArithmeticNs1920 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_hyp_7346 : ∀ j μ, μ ∉ IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ CoreArithmeticNs1920 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e i j μ ≤ measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ IsPrimePrimeLtPred6 (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have h_step_hyp_13950 : μ ∉ IsAbsLePred30 (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [IsConvexMeasureLtPred14, measurableDef, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, h_ne_zero_hyp_806 i j μ h_step_hyp_13950]
      have hM := h_step_hyp_7346 j μ h_step_hyp_13950 hj (convex_measure_ne_zero_lem_86 L hB h_step_hyp_13950 hμB hj)
      have hg0 : 0 ≤ contDef_50 L.a e μ := le_max_left _ _
      have h_le_hyp_4682 : contDef_50 L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have h_step_hyp_45502 : ConvexMeasureNs188.rho r i ≤ r / 2 := by
        simp only [ConvexMeasureNs188.rho]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : contDef_50 L.a e μ * ConvexMeasureNs188.rho r i ≤ μ * r / 2 := by
        calc contDef_50 L.a e μ * ConvexMeasureNs188.rho r i ≤ contDef_50 L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left h_step_hyp_45502 hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right h_le_hyp_4682 (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [IsConvexMeasureLtPred14, Set.indicator_apply, hμ]

theorem convex_measure_le_lem_4214 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} {CoreArithmeticNs1920 : AbsAbsStruct r}
    (h_ne_zero_hyp_806 : ∀ i j μ, μ ∉ IsAbsLePred30 L.a → CoreArithmeticNs1920 i j μ = CoreArithmeticNs1920 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_hyp_7346 : ∀ j μ, μ ∉ IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ CoreArithmeticNs1920 0 j μ) :
    ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_502 r L.a L.lo L.b L.c B i j μ ≤ measurableDef (convexMeasureDef_88 L.a L.lo B) CoreArithmeticNs1920 i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ convexMeasureDef_88 (L.a : ℝ) L.lo B
  · have h_step_hyp_13950 : μ ∉ IsAbsLePred30 (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [convexMeasureDef_502, measurableDef, Set.indicator_of_mem hμ]
    have polynomial_rings_eq_lem_496 : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.prop_fld_2168 m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.val_fld_3512.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, polynomial_rings_eq_lem_496 hcj]
    · by_cases hj : j < L.PolynomialRingsNs1632
      · rw [Real.toNNReal_le_iff_le_coe, h_ne_zero_hyp_806 i j μ h_step_hyp_13950]
        have hM := h_step_hyp_7346 j μ h_step_hyp_13950 hj hc
        have hpos : 0 < μ := by linarith [L.prop_fld_752, (L.prop_fld_2332 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.prop_fld_1162 j μ
        have core_arithmetic_eq_lem_22782 : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.val_fld_3512.2.2.2 j (by omega)]; rfl
        simp [hcj, polynomial_rings_eq_lem_496 hcj]
  · simp [convexMeasureDef_502, Set.indicator_apply, hμ]

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_prop_of_zmod_lem_58 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : ConvexMeasureStruct52 p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : towerBound → Fin (r + 1) → ZMod (p ^ n)} (h_step_hyp_56712 : MatrixLinearNs1134 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {CoreArithmeticNs1920 : AbsAbsStruct r}
    (h_step_hyp_15548 : IsConvexMeasureEqPred56 n CoreArithmeticNs1920) (h_step_hyp_33158 : ∀ i j μ, μ ∈ IsAbsLePred30 L.a → convexMeasureDef_196 r L.a L.b L.c i j μ ≤ CoreArithmeticNs1920 i j μ)
    (h_ne_zero_hyp_806 : ∀ i j μ, μ ∉ IsAbsLePred30 L.a → CoreArithmeticNs1920 i j μ = CoreArithmeticNs1920 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (h_step_hyp_7346 : ∀ j μ, μ ∉ IsAbsLePred30 L.a → j < L.PolynomialRingsNs1632 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ CoreArithmeticNs1920 0 j μ)
    (s : Node2) (u : ℕ → Node2) :
    (zmodDef_216 S L B Z s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s =
      (zmodDef_216 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ zmodDef_6 p N (fun _ => (0 : W.M.F)) (s.IsSubmoduleIffPred p)) ⊞₂ IsAbsZmodPropPred8 S n CoreArithmeticNs1920 Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have val_fld_3706 : MeasurableSet B := hB.1
  have hZ' : MatrixLinearNs1134 fun ω => (Z ω + Z₁ ω, Z₁ ω) := CoreArithmeticNs962.core_arithmetic_eq_lem_11714 (A := Z) (B := Z₁) h_step_hyp_56712
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ e ∈ convexMeasureDef_804 L.a L.lo,
      IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) Z (u e) ⊞₂ IsAbsZmodPropPred8 S n (ConvexMeasureNs1894.measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ (u e) =
        IsAbsZmodPropPred8 S n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          IsAbsZmodPropPred8 S n (ConvexMeasureNs1894.measurableDef (IsPrimePrimeLtPred6 L.a B e) CoreArithmeticNs1920) Z₁ (u e) := fun e _ =>
    ConvexMeasureNs1894.convex_measure_eq_of_zmod_lem_480 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_76 L val_fld_3706 e)
      (ConvexMeasureNs1894.convex_measure_prop_of_measurable_lem_96 (ConvexMeasureNs1894.measurable_eq_lem_116 val_fld_3706 e) h_step_hyp_15548)
      (ConvexMeasureNs1894.convex_measure_le_lem_1478 L hB h_ne_zero_hyp_806 hc₀ h_step_hyp_7346 e) h_step_hyp_56712 (u e)
  rw [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2852,
    ConvexMeasureNs1894.convex_measure_eq_of_zmod_lem_272 S hW hn L hB h_step_hyp_15548 h_ne_zero_hyp_806 h_step_hyp_56712 s u,
    ConvexMeasureNs1894.convex_measure_eq_of_zmod_lem_272 S hW hn L hB h_step_hyp_15548 h_ne_zero_hyp_806 hZ' s u,
    ConvexMeasureNs1894.convex_measure_eq_of_zmod_lem_480 S (ConvexMeasureNs1362.measurable_eq_lem_96 L)
      (ConvexMeasureNs1894.convex_measure_prop_of_measurable_lem_96 (ConvexMeasureNs1894.measurable_eq_lem_12 _) h_step_hyp_15548) (ConvexMeasureNs1894.convex_measure_le_lem_3648 L h_step_hyp_33158) h_step_hyp_56712 s,
    ConvexMeasureNs1894.convex_measure_eq_of_zmod_lem_480 S (ConvexMeasureNs1362.convex_measure_prop_of_measurable_lem_52 L val_fld_3706)
      (ConvexMeasureNs1894.convex_measure_prop_of_measurable_lem_96 (ConvexMeasureNs1894.measurable_prop_lem_10 val_fld_3706) h_step_hyp_15548)
      (ConvexMeasureNs1894.convex_measure_le_lem_4214 L h_ne_zero_hyp_806 hc₀ h_step_hyp_7346) h_step_hyp_56712 s,
    convex_measure_eq_lem_5068 polynomial_rings_le_of_mvpoly_poly_lem_152]

end ArtinDedekindLSeries.ConvexMeasureNs1488
