module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeSchemesCurvesNs116
public import Proofs.ArtinGalois.ArtinGaloisNs1440AbsPred16
public import Proofs.ArtinGalois.FieldArtinGaloisGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs2196
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_1040 {w : Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, towerBound → convexMeasureDef_696 w.D (q z)}
    (hX : MatrixLinearNs1134 fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (log_height_finrank_log_le_lem_8 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (CoreArithmeticNs706 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (IsAbsPropPred16 X x y γ)) := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_card_lt_hyp.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.computable_exists_lem_38 P hP).2
  have h_step_hyp_49448 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ coreArithmeticDef_1582 q x y i := by
    rintro (γ | ⟨⟩)
    · exact log_height_finrank_log_le_lem_8 γ.1
    · exact log_height_finrank_log_le_lem_8 y
  have hU := artin_galois_eq_lem_2506 hX hxy
  intro P hP
  have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := h_card_lt_hyp.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with h_step_hyp_21066
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with h_step_hyp_22732
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have h_lt_hyp_2154 : (0 : ℝ) < M := by nlinarith
  have h_lt_hyp_654 : 0 < M := by exact_mod_cast h_lt_hyp_2154
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_3346 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.card_zmod_eq_of_prime_lem_6 hPs sc.n (q := coreArithmeticDef_1582 q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ h_lt_hyp_654)
    (fun i => by
      have h₁ := h_step_hyp_49448 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_lt_hyp_2154.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (IsAbsPropPred16 X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := h_card_lt_hyp.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_mem_hyp_3346.ne',
    div_le_div_iff₀ h_lt_hyp_2154 (by norm_num)]
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 w.val_fld_6436 1).card_le
    have polynomial_rings_eq_lem_148 : w.artinGaloisDef_1328 ≤ sc.T := by
      have h_step_hyp_48100 := h_card_lt_hyp.2.2.2
      have hc1 := (CoreArithmeticNs134.artin_galois_prop_of_galois_lem_18 w.val_fld_6436 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have h_eq_hyp_322 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [h_step_hyp_21066]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := h_eq_hyp_322
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_ne_zero_hyp_1696])

def cardDef_88 (w : Quantitative.CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → ConvexMeasureNs884 L)
    (τ : L ≃ₐ[ℚ] L) (MatrixLinearNs298 : ℝ) (h_card_lt_hyp : w.ArtinGaloisNs1530 c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (h_mem_hyp_1824 : ∀ z, ConvexMeasureNs884.ArtinGaloisNs2186 g sc.n (a z))
    (h_measurable_hyp_14 : g.β ≤ MatrixLinearNs298) (h_eq_hyp_5570 : MatrixLinearNs298 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (val_fld_2332 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ MatrixLinearNs298 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : MatrixLinearNs1134 fun o z => X z o)
    (h_card_le_hyp_378 : (Fintype.card (ArtinGaloisStruct256 w q x y) : ℝ) ≤ Real.exp sc.T)
    (h_card_hyp_108 : (Fintype.card (convexMeasureDef_696 w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (log_height_finrank_log_le_lem_8 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w q x y) (convexMeasureDef_696 w.D (q y)) (q x) (coreArithmeticDef_1582 q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (IsCoreArithmeticExistsPred320 x y hxy)]; exact hcard
  a := fun i => a (IsCoreArithmeticExistsPred320 x y hxy i.1) i.2
  convex_measure_eq_lem_2594 := fun i => (h_mem_hyp_1824 _ i.2).1
  prop_fld_2110 := fun i => (h_mem_hyp_1824 _ i.2).2.1
  le_one := fun i => (h_mem_hyp_1824 _ i.2).2.2
  MatrixLinearNs298 := MatrixLinearNs298
  prop_fld_398 := h_measurable_hyp_14
  prop_fld_672 := h_eq_hyp_5570
  int := hint
  abelian_heights_eq_lem_3072 := val_fld_2332
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  val_fld_4334 := h_card_le_hyp_378
  card_le_fld_22 := h_card_hyp_108
  deriv_norm_eventually_lem := convex_measure_eq_lem_2132 hX hxy
  U := IsAbsPropPred16 X x y
  prop_fld_380 := fun i => artin_galois_prop_lem_3102 (artin_galois_eq_lem_2506 hX hxy) i
  prop_fld_1116 := fun γ _ _ h => congrFun h γ
  prop_fld_922 := fun _ _ _ h => h
  prop_fld_1736 := by
    rintro (γ | ⟨⟩)
    · exact log_height_finrank_log_le_lem_8 γ.1
    · exact log_height_finrank_log_le_lem_8 y
  h_mem_hyp_1340 := zmod_eq_lem_1040 h_card_lt_hyp hc₂ hX hxy fun z => (log_height_finrank_log_le_lem_8 z).1
  val_fld_5894 := ⟨hN, (log_height_finrank_log_le_lem_8 x).2⟩

theorem convex_measure_le_lem_2936 {d artinGaloisDef_1328 T β τ Q Υ ArtinGaloisNs2372 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (core_arithmetic_exists_lem_828 : 0 ≤ d) (prop_fld_2202 : artinGaloisDef_1328 ≤ T) (h_ne_hyp_148 : 1 ≤ artinGaloisDef_1328) (hQ : 1 ≤ Q) (h_le_hyp_1628 : ArtinGaloisNs2372 ≤ artinGaloisDef_1328 ^ 3 * T ^ 62 * Q + 1)
    (h_le_hyp_814 : (β * T) ^ 80 ≤ Υ ^ 2) : d * ArtinGaloisNs2372 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_lt_hyp_2208 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) h_le_hyp_814
  rw [div_le_iff₀ (by positivity)]
  have hc3 : artinGaloisDef_1328 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) prop_fld_2202 3
  have h_step_hyp_5170 : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) val_fld_5822]
  have hB1 : artinGaloisDef_1328 ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : artinGaloisDef_1328 ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * ArtinGaloisNs2372 ≤ 2 * T ^ 66 * Q := by
    calc d * ArtinGaloisNs2372 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (h_le_hyp_1628.trans hB1) core_arithmetic_exists_lem_828
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have h_step_hyp_27294 : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num)))
  have h_le_hyp_4228 : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have h_le_hyp_404 : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul h_le_hyp_4228 (mul_le_mul_of_nonneg_right h_step_hyp_27294 h_le_hyp_404) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * ArtinGaloisNs2372 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h_le_hyp_814 (by linarith)) (by positivity) (by
          have := inv_pos.mpr h_ne_zero_hyp_1696; linarith)

theorem artin_galois_eq_lem_4838 {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → ConvexMeasureNs884 L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (CoreArithmeticNs706 x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (IsCoreArithmeticExistsPred320 x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if IsCoreArithmeticExistsPred320 x y hxy p.1 = x then a y else if IsCoreArithmeticExistsPred320 x y hxy p.1 = y then a x else a (IsCoreArithmeticExistsPred320 x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : IsCoreArithmeticExistsPred320 x y hxy none = x := rfl
  have ny : IsCoreArithmeticExistsPred320 x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : IsCoreArithmeticExistsPred320 x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end ArtinDedekindLSeries.ArtinGaloisNs2196

end
