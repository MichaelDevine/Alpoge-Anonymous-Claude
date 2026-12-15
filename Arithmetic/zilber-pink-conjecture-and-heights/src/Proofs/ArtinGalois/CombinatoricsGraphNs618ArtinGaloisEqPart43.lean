module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart36
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart44
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe1452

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

variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ} {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834}
  {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi'} {h_step_hyp_50238 : L ≃ₐ[ℚ] L} in
theorem ArtinGaloisNs172.artin_galois_eq_lem_4692 (AbelianHeightsNs314 : ArtinGaloisNs172 I h_step_hyp_50238)
    (artin_galois_le_lem_130 : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q →
      (w.res p).CoreArithmeticNs28 AbelianHeightsNs314.E.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ AbelianHeightsNs314.E.witt_subspace_eq_lem_2268 (6 * AbelianHeightsNs314.E.artinGaloisDef_346 * √sc.T)) :
    ∃ S : ArtinGaloisNs1760 w sc g c (CoreArithmeticNs706 x y) (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y) AbelianHeightsNs314.C p,
      S.D = AbelianHeightsNs314.D ∧ S.E = AbelianHeightsNs314.E ∧ S.val_fld_3224 = val_fld_3224 ∧ S.xs = AbelianHeightsNs314.IsSchemesCurvesNeZeroPred ∧ S.us = AbelianHeightsNs314.core_arithmetic_le_lem_22 ∧ S.u' = AbelianHeightsNs314.u' := by
  obtain ⟨B, IsFinrankSubmoduleExistsPred4, matrixDef_280, hB, hBX, val_fld_1154, prop_fld_144, negY, val_fld_462, val_fld_4514, h_step_hyp_43156, prop_fld_1750, prop_fld_936⟩ := AbelianHeightsNs314.core_arithmetic_eq_lem_25058
  obtain ⟨-, h_step_hyp_49968, hXD, h_step_hyp_672, -, h_eq_hyp_2202, -, -⟩ := AbelianHeightsNs314.hD
  obtain ⟨-, -, hXE, h_step_hyp_54258, -, hYE, -, -⟩ := AbelianHeightsNs314.hE
  have hT : (0 : ℝ) < val_fld_3224 := lt_of_lt_of_le (by norm_num) K.prop_fld_1224
  refine ⟨{
      D := AbelianHeightsNs314.D
      E := AbelianHeightsNs314.E
      X_eq := hXE.trans hXD.symm
      witt_subspace_eq_lem_2884 := hYE.trans h_eq_hyp_2202.symm
      val_fld_5640 := h_step_hyp_54258.trans h_step_hyp_672.symm
      val_fld_4746 := AbelianHeightsNs314.val_fld_4746
      val_fld_5774 := AbelianHeightsNs314.val_fld_5774
      val_fld_2194 := h_step_hyp_49968
      val_fld_3224 := val_fld_3224
      prop_fld_1224 := K.prop_fld_1224
      T_eq := K.T_eq
      B := B
      hB := hB
      IsFinrankSubmoduleExistsPred4 := IsFinrankSubmoduleExistsPred4
      hBX := hBX
      matrixDef_280 := matrixDef_280
      val_fld_1154 := val_fld_1154
      xs := AbelianHeightsNs314.IsSchemesCurvesNeZeroPred
      prop_fld_620 := AbelianHeightsNs314.artin_galois_eq_lem_8732
      us := AbelianHeightsNs314.core_arithmetic_le_lem_22
      prop_fld_1694 := AbelianHeightsNs314.artin_galois_eq_lem_4814
      u' := AbelianHeightsNs314.u'
      val_fld_6248 := AbelianHeightsNs314.artin_galois_eq_lem_7278
      artin_galois_eq_lem_6740 := AbelianHeightsNs314.artin_galois_eq_lem_6740
      artin_galois_eq_lem_10364 := AbelianHeightsNs314.artin_galois_eq_lem_10364
      integral_eq_lem_164 := AbelianHeightsNs314.integral_eq_lem_164
      artin_galois_le_lem_128 := AbelianHeightsNs314.artin_galois_le_lem_128
      artin_galois_le_lem_2124 := AbelianHeightsNs314.artin_galois_le_lem_2124
      artin_galois_le_lem_2656 := AbelianHeightsNs314.artin_galois_le_lem_2656
      matrix_linear_eq_lem_3834 := val_fld_3224 ^ (-145 : ℤ)
      prop_fld_1604 := by positivity
      prop_fld_2132 := le_rfl
      abs_le_lem_2392 := AbelianHeightsNs314.abs_le_lem_2392
      convex_measure_le_lem_568 := AbelianHeightsNs314.convex_measure_le_lem_568
      artin_galois_le_lem_1582 := AbelianHeightsNs314.artin_galois_le_lem_1582
      artin_galois_le_lem_3700 := AbelianHeightsNs314.artin_galois_le_lem_3700
      artin_galois_le_lem_3632 := AbelianHeightsNs314.artin_galois_le_lem_3632
      prop_fld_144 := prop_fld_144
      negY := negY
      val_fld_462 := val_fld_462
      val_fld_4514 := val_fld_4514
      h_step_hyp_43156 := h_step_hyp_43156
      prop_fld_1750 := prop_fld_1750
      prop_fld_936 := prop_fld_936
      artin_galois_le_lem_2500 := AbelianHeightsNs314.artin_galois_le_lem_2500
      artin_galois_le_lem_562 := AbelianHeightsNs314.artin_galois_le_lem_562
      artin_galois_le_lem_2530 := AbelianHeightsNs314.artin_galois_le_lem_2530
      artin_galois_le_lem_130 := artin_galois_le_lem_130 }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem artin_galois_le_lem_2300 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_eq_hyp_3968 : K.IsArtinGaloisPropPred120 AlgebraicNumbers a, (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * val_fld_3224 ^ 2 →
      K.SchemesCurvesNs40 (AlgebraicNumbers x) → K.SchemesCurvesNs40 (AlgebraicNumbers y) → (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.SchemesCurvesNs40 (AlgebraicNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      IsArtinGaloisEqPred1026 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * artinGaloisDef_1616 p →
      hi * artinGaloisDef_1616 p ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_step_hyp_47426 : Type) (_ : Fintype h_step_hyp_47426) (_ : DecidableEq h_step_hyp_47426)
      (h_step_hyp_44734 : Type) (_ : Fintype h_step_hyp_44734) (_ : DecidableEq h_step_hyp_44734) (N : ℕ) (_ : NeZero N) (h_step_hyp_47204 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_step_hyp_47204 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N h_step_hyp_47204 C p),
      S.val_fld_3224 = val_fld_3224 ∧ Fintype.card C = (artinGaloisDef_310 p) ^ artinGaloisDef_1386 p ∧
      S.Φ S.D.c₀ = w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ∧
      S.u S.D.c₀ = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 (pos α))
        fun α => X (pos α)) ∧
      w.primeDef_126 p S.u' = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α))
        (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.MatrixLinearNs2022.τ = σ ∧ S.E.MatrixLinearNs2022.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.MatrixLinearNs2022.MatrixLinearNs298 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := artin_galois_le_lem_598 hH
  obtain ⟨c₂, -, hO⟩ := ArtinGaloisNs172.artin_galois_le_lem_130 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ hlo h_exp_hyp_76 hhi
    h_sum_hyp_82 h_step_hyp_3070 hQ pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_le_hyp_860 h_step_hyp_19804 h1 h2 h3
  have I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_le_hyp_9256, h_eq_hyp_3968, hcard, hX, matrix_linear_exists_lem_288, hxy, hσ, hlo, h_exp_hyp_76, hhi, h_sum_hyp_82, h_step_hyp_3070, hQ, hpos, h_step_hyp_57970, hα₀, hy, h_le_hyp_860⟩
  obtain ⟨AbelianHeightsNs314, h_le_hyp_12514, h_le_hyp_1440, h_eq_hyp_8224, h_eq_hyp_6986⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_19804 h1 h2 h3
  obtain ⟨S, h_step_hyp_56438, hSE, hST, h_step_hyp_502, h_step_hyp_42752, h_step_hyp_28964⟩ := AbelianHeightsNs314.artin_galois_eq_lem_4692
    (hO c (le_of_max_le_right hc) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I _ AbelianHeightsNs314)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, AbelianHeightsNs314.C, inferInstance, inferInstance, S, hST, AbelianHeightsNs314.card_fld_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [ArtinGaloisNs1760.Φ, h_step_hyp_502, h_step_hyp_56438, AbelianHeightsNs314.artin_galois_eq_lem_222]
  · simp only [ArtinGaloisNs1760.u, h_step_hyp_42752, h_step_hyp_56438, AbelianHeightsNs314.artin_galois_eq_lem_9568]
  · rw [h_step_hyp_28964, AbelianHeightsNs314.artin_galois_eq_lem_5926]
  · rw [h_step_hyp_56438]; exact AbelianHeightsNs314.hD.1
  · rw [hSE]; exact AbelianHeightsNs314.hE.1
  · rw [h_step_hyp_56438]; exact h_le_hyp_12514
  · rw [h_step_hyp_56438]; exact h_le_hyp_1440
  · rw [hSE]; exact AbelianHeightsNs314.hE.2.1
  · rw [hSE]; exact h_eq_hyp_8224
  · rw [hSE]; exact h_eq_hyp_6986

theorem artin_galois_le_lem_1704 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_eq_hyp_3968 : K.IsArtinGaloisPropPred120 AlgebraicNumbers a, (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * val_fld_3224 ^ 2 →
      K.SchemesCurvesNs40 (AlgebraicNumbers x) → K.SchemesCurvesNs40 (AlgebraicNumbers y) → (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.SchemesCurvesNs40 (AlgebraicNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      IsArtinGaloisEqPred1026 (g := g) a x y 1 lo hi → lo ≤ lo' → artinGaloisDef_1616 p * hi ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * artinGaloisDef_1616 p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_step_hyp_47426 : Type) (_ : Fintype h_step_hyp_47426) (_ : DecidableEq h_step_hyp_47426)
      (h_step_hyp_44734 : Type) (_ : Fintype h_step_hyp_44734) (_ : DecidableEq h_step_hyp_44734) (N : ℕ) (_ : NeZero N) (h_step_hyp_47204 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_step_hyp_47204 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N h_step_hyp_47204 C p),
      S.val_fld_3224 = val_fld_3224 ∧ Fintype.card C = (artinGaloisDef_310 p) ^ artinGaloisDef_1386 p ∧
      S.Φ S.D.c₀ = w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X) ∧
      S.u S.D.c₀ = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 (pos α))
        fun α => X (pos α)) ∧
      w.primeDef_126 p S.u' = w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α))
        (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.MatrixLinearNs2022.τ = 1 ∧ S.E.MatrixLinearNs2022.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.MatrixLinearNs2022.MatrixLinearNs298 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.MatrixLinearNs2022.τ • a) ^ ((p.1.P : ℕ) ^ (artinGaloisDef_1386 p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := artin_galois_le_lem_2650 hH
  obtain ⟨c₂, -, hO⟩ := ArtinGaloisNs172.artin_galois_le_lem_130 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ hlo h_exp_hyp_76 hhi
    h_sum_hyp_82 h_step_hyp_3070 hQ pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_le_hyp_860 h_step_hyp_19804 h1 h2 h3
  have I : ArtinGaloisStruct284 K AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_le_hyp_9256, h_eq_hyp_3968, hcard, hX, matrix_linear_exists_lem_288, hxy, hσ, hlo, h_exp_hyp_76, hhi, h_sum_hyp_82, h_step_hyp_3070, hQ, hpos, h_step_hyp_57970, hα₀, hy, h_le_hyp_860⟩
  obtain ⟨AbelianHeightsNs314, h_le_hyp_12514, h_le_hyp_1440, h_eq_hyp_8224, h_eq_hyp_6986⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I h_step_hyp_19804 h1 h2 h3
  obtain ⟨S, h_step_hyp_56438, hSE, hST, h_step_hyp_502, h_step_hyp_42752, h_step_hyp_28964⟩ := AbelianHeightsNs314.artin_galois_eq_lem_4692
    (hO c (le_of_max_le_right hc) cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ X x y lo hi pos α₀ lo' hi' I _ AbelianHeightsNs314)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, AbelianHeightsNs314.C, inferInstance, inferInstance, S, hST, AbelianHeightsNs314.card_fld_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [ArtinGaloisNs1760.Φ, h_step_hyp_502, h_step_hyp_56438, AbelianHeightsNs314.artin_galois_eq_lem_222]
  · simp only [ArtinGaloisNs1760.u, h_step_hyp_42752, h_step_hyp_56438, AbelianHeightsNs314.artin_galois_eq_lem_9568]
  · rw [h_step_hyp_28964, AbelianHeightsNs314.artin_galois_eq_lem_5926]
  · rw [h_step_hyp_56438]; exact AbelianHeightsNs314.hD.1
  · rw [hSE]; exact AbelianHeightsNs314.hE.1
  · rw [h_step_hyp_56438]; exact h_le_hyp_12514
  · rw [h_step_hyp_56438]; exact h_le_hyp_1440
  · rw [hSE]; exact AbelianHeightsNs314.hE.2.1
  · rw [hSE]; exact h_eq_hyp_8224
  · rw [hSE]; exact h_eq_hyp_6986
  · intro b
    rw [hSE, AbelianHeightsNs314.hE.1]
    exact (artin_galois_eq_lem_1370 p K.frob b).symm

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
