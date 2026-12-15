module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618InjCardStruct2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe372
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNotPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2998

theorem artin_galois_le_lem_958 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi')
      (h_step_hyp_50238 : L ≃ₐ[ℚ] L), (h_step_hyp_50238 = σ ∨ h_step_hyp_50238 = 1) → IsArtinGaloisEqPred1026 (g := g) a x y h_step_hyp_50238 lo hi →
      hi ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 → ∀ h_le_hyp_10180 : ℝ, g.β ≤ h_le_hyp_10180 → h_le_hyp_10180 ≤ lo' → lo ≤ lo' →
      hi' ≤ h_le_hyp_10180 * artinGaloisDef_1616 p → hi' ≤ hi * artinGaloisDef_1616 p →
    ∃ AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238, AbelianHeightsNs314.D.lo = lo ∧ AbelianHeightsNs314.D.hi = hi ∧ AbelianHeightsNs314.E.lo = h_le_hyp_10180 ∧ AbelianHeightsNs314.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := card_le_lem_980 hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_50238 h_eq_hyp_9066 h_step_hyp_19804 hD h_le_hyp_10180
    h_step_hyp_61208 h_step_hyp_42766 hlo val_fld_2826 val_fld_1674
  have norm_le_lem_26 : 2 ≤ c := by omega
  obtain ⟨hΓ, h_step_hyp_9322, h_step_hyp_55370, h_le_hyp_4116⟩ := log_le_lem_372 K
  have h_le_hyp_8404 : (100 : ℝ) ≤ val_fld_3224 := K.prop_fld_1224
  have h_le_hyp_670 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_step_hyp_26376 : val_fld_3224 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ h_le_hyp_670 (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.val_fld_5168
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le hβ I.convex_measure_le_lem_1784
  have h_lt_hyp_60 : 0 < h_le_hyp_10180 := lt_of_lt_of_le hβ h_step_hyp_61208
  have h_step_hyp_61836 : sc.T ^ 2 = val_fld_3224 ^ 60 := by rw [K.T_eq, ← pow_mul]
  have h_le_hyp_12334 : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * val_fld_3224 ^ 2 := I.sum_le_lem_802
      _ ≤ g.β * val_fld_3224 ^ 60 := by gcongr <;> first | exact h_le_hyp_670 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_step_hyp_61836]
  have h_le_hyp_9326 : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * artinGaloisDef_1616 p := val_fld_1674
      _ ≤ (g.β * val_fld_3224 ^ 2) * val_fld_3224 := by
          gcongr <;> first | exact I.sum_le_lem_802 | exact h_step_hyp_55370 | linarith [I.lo_le] | linarith
      _ = g.β * val_fld_3224 ^ 3 := by ring
      _ ≤ g.β * val_fld_3224 ^ 60 := by gcongr <;> first | exact h_le_hyp_670 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_step_hyp_61836]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) val_fld_6406
    linarith
  have h_le_hyp_7106 : (0 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p := by positivity
  obtain ⟨C, polynomial_rings_eq_lem_3538, discrDef_14, c₀, ul, combinatorics_graph_mem_of_abs_lem_2, hcard, h_le_hyp_9248, h_finrank_hyp_70, hτ, h_step_hyp_7268⟩ := InjCardStruct2 K
  have h_card_le_hyp_260 : (Fintype.card C : ℝ) = (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p := by rw [h_le_hyp_9248]; push_cast; rfl
  have h_le_hyp_12800 : (AlgebraicNumbers y : ℝ) * sc.T ^ c ≤ AlgebraicNumbers x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have h_mem_hyp_3552 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ val_fld_5822)
  obtain ⟨MatrixLinearNs2022, h_step_hyp_56438⟩ := ArtinGaloisNs1150.artin_galois_prop_of_card_lem_92 K (c := c) hcF norm_le_lem_26 I.ok (by linarith [I.card]) I.deriv_norm_eventually_lem I.hxy h_le_hyp_12800 h_step_hyp_50238
    le_rfl h_mem_hyp_3552 (artin_galois_le_lem_88 h_step_hyp_19804) (convex_measure_ne_zero_lem_26 h_step_hyp_19804 val_fld_5822 I.convex_measure_le_lem_1784 le_rfl (Or.inr rfl)) (artin_galois_ne_lem_112 h_step_hyp_19804)
  have h_step_hyp_17810 : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi := convex_measure_eq_lem_3236 h_step_hyp_56438 h_step_hyp_19804
  have h_card_le_hyp_106 : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_le_hyp_15048, h_card_le_hyp_260]
    calc hi ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 := hD
      _ = (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * (1 / 2) * lo := by ring
      _ ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * (1 - 1 / sc.T) * lo := by gcongr
  have h_step_hyp_3302 : MatrixLinearNs2022.τ = σ ∨ MatrixLinearNs2022.τ = 1 := by rw [h_step_hyp_56438.1]; exact h_eq_hyp_9066
  obtain ⟨D, h_step_hyp_14716, -, h_le_hyp_12514, h_le_hyp_1440, h_step_hyp_25100, h_step_hyp_20990⟩ := hR c hc w sc g K.exp_eventually_lem_18 (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 w AlgebraicNumbers x y)
    (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) MatrixLinearNs2022 ∅ (by simp) p lo hi I.convex_measure_le_lem_1784 I.lo_le h_le_hyp_12334 h_step_hyp_17810 C h_card_le_hyp_106 c₀ ul combinatorics_graph_mem_of_abs_lem_2
    hcard h_finrank_hyp_70 (hτ _ h_step_hyp_3302).1 (hτ _ h_step_hyp_3302).2 h_step_hyp_7268
  obtain ⟨IsCoreArithmeticExistsPred60, hSE, h_step_hyp_26936⟩ := artin_galois_prop_lem_1590 K hcF norm_le_lem_26 I hlo
  have h_step_hyp_35260 : IsCoreArithmeticExistsPred60.ConvexMeasureNs1968 h_le_hyp_10180 hi' := fun m μ hm => ⟨le_trans h_step_hyp_42766 (h_step_hyp_26936 m μ hm).1, (h_step_hyp_26936 m μ hm).2⟩
  have h_le_hyp_6480 : lo' ≤ hi' := artin_galois_le_lem_2022 K I
  have h_card_le_hyp_300 : hi' / h_le_hyp_10180 ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_lt_hyp_60, h_card_le_hyp_260]
    calc hi' ≤ h_le_hyp_10180 * artinGaloisDef_1616 p := val_fld_2826
      _ ≤ h_le_hyp_10180 * ((artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p / 2) := by gcongr; linarith
      _ = (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * (1 / 2) * h_le_hyp_10180 := by ring
      _ ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * (1 - 1 / sc.T) * h_le_hyp_10180 := by gcongr
  have h_le_hyp_5570 : IsCoreArithmeticExistsPred60.τ = σ ∨ IsCoreArithmeticExistsPred60.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, h_step_hyp_34132, -, h_eq_hyp_8224, h_eq_hyp_6986, h_step_hyp_46242, h_mvpoly_poly_hyp_76⟩ := hR c hc w sc g K.exp_eventually_lem_18 (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 w AlgebraicNumbers x y)
    (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) IsCoreArithmeticExistsPred60 ∅ (by simp) p h_le_hyp_10180 hi' h_step_hyp_61208 (le_trans h_step_hyp_42766 h_le_hyp_6480) h_le_hyp_9326 h_step_hyp_35260 C
    h_card_le_hyp_300 c₀ ul combinatorics_graph_mem_of_abs_lem_2 hcard h_finrank_hyp_70 (hτ _ h_le_hyp_5570).1 (hτ _ h_le_hyp_5570).2 h_step_hyp_7268
  obtain ⟨val_fld_6180, matrix_linear_exists_lem_288, hz⟩ := K.good ν AlgebraicNumbers pos I.matrix_linear_eq_lem_8496 (K.artin_galois_prop_lem_2710 fun α => I.ok.2 (pos α))
  have h_inj_hyp_128 : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases core_arithmetic_eq_lem_15176 : v = α₀
    · rw [hu, core_arithmetic_eq_lem_15176]
    · subst hu
      rw [Function.update_self, Function.update_of_ne core_arithmetic_eq_lem_15176] at huv
      exact absurd ⟨v, huv.symm⟩ I.val_fld_2062
    · subst core_arithmetic_eq_lem_15176
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.val_fld_2062
    · rw [Function.update_of_ne hu, Function.update_of_ne core_arithmetic_eq_lem_15176] at huv
      exact I.matrix_linear_eq_lem_8496 huv
  obtain ⟨val_fld_3182, h_step_hyp_36812, hz'⟩ := K.good ν AlgebraicNumbers (Function.update pos α₀ y) h_inj_hyp_128 (K.artin_galois_prop_lem_2710 fun α => I.ok.2 _)
  let AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238 :=
    { C := C
      card_fld_4 := h_le_hyp_9248
      D := D
      hD := by rw [h_step_hyp_14716]; exact h_step_hyp_56438
      E := E
      hE := by rw [h_step_hyp_34132]; exact hSE
      val_fld_5774 := by rw [h_step_hyp_46242, h_step_hyp_25100]
      val_fld_4746 := by rw [h_mvpoly_poly_hyp_76, h_step_hyp_20990]
      val_fld_6180 := val_fld_6180
      prop_fld_98 := matrix_linear_exists_lem_288
      h_step_hyp_34714 := hz
      val_fld_3182 := val_fld_3182
      prop_fld_556 := h_step_hyp_36812
      prop_fld_1364 := hz' }
  exact ⟨AbelianHeightsNs314, h_le_hyp_12514, h_le_hyp_1440, h_eq_hyp_8224, h_eq_hyp_6986⟩

end ArtinGaloisNs2998

theorem artin_galois_le_lem_598 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'),
      IsArtinGaloisEqPred1026 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * artinGaloisDef_1616 p →
      hi * artinGaloisDef_1616 p ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
    ∃ AbelianHeightsNs314 : ArtinGaloisNs172 I σ, AbelianHeightsNs314.D.lo = lo ∧ AbelianHeightsNs314.D.hi = hi ∧ AbelianHeightsNs314.E.lo = Real.exp g.η * hi ∧ AbelianHeightsNs314.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := ArtinGaloisNs2998.artin_galois_le_lem_958 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_19804 h1 h2 h3
  obtain ⟨-, h_step_hyp_9322, -, -⟩ := ArtinGaloisNs2998.log_le_lem_372 K
  have hβ : 0 < g.β := g.val_fld_5168
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le hβ I.convex_measure_le_lem_1784
  have h_lt_hyp_202 : 0 < hi := lt_of_lt_of_le h_le_hyp_15048 I.lo_le
  have hη : 0 < g.η := g.val_fld_6058
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have h_lt_hyp_1600 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have h_lt_hyp_2062 : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have h_le_hyp_7336 : hi ≤ hi * artinGaloisDef_1616 p := le_mul_of_one_le_right h_lt_hyp_202.le h_step_hyp_9322
  have h_le_hyp_4608 : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) h_step_hyp_19804
    (le_trans h_le_hyp_7336 h3) (Real.exp g.η * hi) ?_ h_le_hyp_4608 ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.convex_measure_le_lem_1784 I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left h_lt_hyp_202.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left h_lt_hyp_2062.le h_lt_hyp_1600
  · calc hi' ≤ hi * artinGaloisDef_1616 p := h2
      _ ≤ Real.exp g.η * hi * artinGaloisDef_1616 p := by gcongr; exact le_mul_of_one_le_left h_lt_hyp_202.le he1

theorem artin_galois_le_lem_2650 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'),
      IsArtinGaloisEqPred1026 (g := g) a x y 1 lo hi → lo ≤ lo' → artinGaloisDef_1616 p * hi ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * artinGaloisDef_1616 p →
    ∃ AbelianHeightsNs314 : ArtinGaloisNs172 I 1, AbelianHeightsNs314.D.lo = lo ∧ AbelianHeightsNs314.D.hi = hi ∧ AbelianHeightsNs314.E.lo = lo' ∧ AbelianHeightsNs314.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := ArtinGaloisNs2998.artin_galois_le_lem_958 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_19804 h1 h2 h3
  obtain ⟨-, h_step_hyp_9322, -, -⟩ := ArtinGaloisNs2998.log_le_lem_372 K
  have hβ : 0 < g.β := g.val_fld_5168
  have h_le_hyp_15048 : 0 < lo := lt_of_lt_of_le hβ I.convex_measure_le_lem_1784
  have h_lt_hyp_202 : 0 < hi := lt_of_lt_of_le h_le_hyp_15048 I.lo_le
  have h_ne_zero_hyp_604 : 0 ≤ artinGaloisDef_1616 p := by linarith
  have h_lt_hyp_1600 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.val_fld_6058])
  have h_le_hyp_12914 : hi' ≤ lo * artinGaloisDef_1616 p := by
    calc hi' ≤ Real.exp (-g.η) * lo * artinGaloisDef_1616 p := h3
      _ ≤ 1 * lo * artinGaloisDef_1616 p := by gcongr
      _ = lo * artinGaloisDef_1616 p := by ring
  refine H c hc cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) h_step_hyp_19804
    (le_trans (le_mul_of_one_le_left h_lt_hyp_202.le h_step_hyp_9322) h2) lo' (le_trans I.convex_measure_le_lem_1784 h1) le_rfl h1 ?_ ?_
  · exact le_trans h_le_hyp_12914 (by gcongr)
  · exact le_trans h_le_hyp_12914 (by gcongr; exact I.lo_le)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
