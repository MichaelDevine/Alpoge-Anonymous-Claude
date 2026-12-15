import Proofs.PolynomialRings.PolynomialRingsNs2016PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1358MatrixDetSum
import Proofs.ComplexAnalytic.ComplexAnalyticNs128ComplexAnalyticEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs172PolynomialRingsNs2228
import Proofs.CombinatoricsGraph.ConvexMeasureNs2090ConvexMeasureExists

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Complex Filter Topology PureShimuraBounds PureShimuraBounds.PolynomialRingsNs120 PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs2016
open CoreArithmeticNs1418 (CoreArithmeticNs2090 CardStruct90)
open CoreArithmeticNs1418.CoreArithmeticNs484 (core_arithmetic_mem_lem_984 core_arithmetic_mem_lem_1240 core_arithmetic_eq_lem_20576 core_arithmetic_eq_lem_6902 core_arithmetic_eq_lem_24750 sum_mem_lem_2050 card_abs_sum_mem_lem_2 core_arithmetic_eq_of_matrix_lem_288 det_card_eq_lem card_abs_eq_lem_22 core_arithmetic_exists_lem_1192 core_arithmetic_eq_lem_2402)
open PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs172 (IsMultiplicativeSpectrumPoint coreArithmeticDef_2528 val_iff_lem_8 PolynomialRingsNs2228)
open PureShimuraBounds.PolynomialRingsNs120.ComplexAnalyticNs128 (ComplexAnalyticNs18)

def LinearRecurrenceNs142 (D : PolynomialRingsNs280) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (R : ℕ) (𝔉 : IsPolynomialRingsEqPred490 D.n ℝ → Prop) : Prop := ∃ a ≤ R, ∃ (w : V a → IsPolynomialRingsEqPred490 D.n ℝ) (u : V a → κ → ℂ),
  (∀ y, 𝔉 y → y ∈ w '' MatrixLinearNs2108 a) ∧ (∀ z ∈ MatrixLinearNs2108 a, w z ∈ D.X ∧ (∀ i, AnalyticAt ℂ (fun z => D.co D.y₀ (w z) i) z) ∧
    (∀ i, AnalyticAt ℂ (u · i) z) ∧ MatrixLinearNs2372.ConvexMeasureNs1122 (u z) (θ (w z)) ∧ ∀ᶠ x in 𝓝[≠] z, w x ≠ w z) ∧
  ∀ (J : Type) [Fintype J] [DecidableEq J] (L : List (MatrixLinearNs2726.CoreArithmeticNs2252 J)) z c b, R ≤ b → ComplexAnalyticNs18 L z b → CardStruct90 L c b → ∃ L', (∀ u ∈ L, u ∈ L') ∧
    MatrixLinearNs2726.IsMatrixLinearMemPred44 (A 6 b) L' ∧ CardStruct90 L' (c + 7) (A 6 b) ∧ (∀ i, CoreArithmeticNs2090 L' (A 6 b) fun t => u (z t) i) ∧ ∀ i, CoreArithmeticNs2090 L' (A 6 b) fun t => D.co D.y₀ (w (z t)) i
structure ConvexMeasureGenNs {α : Type} (C : (α → Prop) → ℕ → Prop) : Prop where
  un : ∀ (ι : Type) [Fintype ι] (𝔉 : ι → α → Prop) c k, (∀ i, C (𝔉 i) c) → Fintype.card ι ≤ k → C (fun y => ∃ i, 𝔉 i y) (k * c)
  up : ∀ 𝔉 h_step_hyp_30212 c c', C 𝔉 c → (∀ y, h_step_hyp_30212 y → 𝔉 y) → c ≤ c' → C h_step_hyp_30212 c'
theorem polynomial_rings_le_lem_1272 {J : Type} [Fintype J] [DecidableEq J] {L : List (MatrixLinearNs2726.CoreArithmeticNs2252 J)} {c b b' : ℕ} (h : CardStruct90 L c b) (l : b ≤ b') : CardStruct90 L c b' :=
  fun κ _ _ n e S H P u => h κ n e S H P (l.trans u)
variable {D : PolynomialRingsNs280} {a b r q R Z M c₀ : ℕ} {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → V r}
  {G : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 D.n q} {G' : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 q D.n} {S₀ : CombinatoricsGraphNs978 q} {S₁ : matrixDef_346 q D.n} {φ : V a → V r}

theorem polynomial_rings_exists_lem_432 (H : PolynomialRingsNs2228) {J : Type} [Fintype J] [DecidableEq J] {L : List (MatrixLinearNs2726.CoreArithmeticNs2252 J)} {c : ℕ} (B : ContainsSpecialLinear b) (n : D.n ≤ b)
    (no : MatrixLinearNs2726.IsMatrixLinearMemPred44 (A 3 b) L) (IsNormNormLePred : CardStruct90 L c (A 3 b)) {P : (J → ℝ) → CoreArithmeticNs1920 D.n ℂ} {y : (J → ℝ) → IsPolynomialRingsEqPred490 D.n ℝ} (w : ∀ i j, CoreArithmeticNs2090 L (A 3 b) fun t => P t i j)
    (s : ∀ t, P t * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = P t ∧ IsMultiplicativeSpectrumPoint (P t) (y t)) : ∃ L', (∀ u ∈ L, u ∈ L') ∧ MatrixLinearNs2726.IsMatrixLinearMemPred44 (A 6 b) L' ∧ CardStruct90 L' (c + 1) (A 6 b) ∧
      ∀ i, CoreArithmeticNs2090 L' (A 6 b) fun t => D.co D.y₀ (y t) i := by
  obtain ⟨_, K, pt, β, d1, -, d3⟩ := ComplexAnalyticNs172.matrix_linear_prop_of_mvpoly_poly_lem_2 H D
  have tac_step_4 := fun t => (d3 (P t)).2 _ (s t).1 (s t).2
  have e : ∀ t, D.co D.y₀ (y t) = β (K.Λ (val_iff_lem_8 (coreArithmeticDef_2528 (P t)))) := fun t => by
    obtain ⟨v, m, k⟩ := (tac_step_4 t).2
    rw [IsMultiplicativeSpectrumPoint.eq H ((d3 _).1 (tac_step_4 t)) (s t).2, ← k, K.matrix_linear_eq_lem_6810.2, (d1 v m).2.1]
  have abelianHeightsDef_260 : ∀ i j, CoreArithmeticNs2090 L (A 3 b) fun t => CombinatoricsGraphNs1064.P.computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (P t) i j := fun i j => core_arithmetic_eq_lem_6902 (core_arithmetic_mem_lem_1240
    (core_arithmetic_eq_of_matrix_lem_288 (core_arithmetic_eq_of_matrix_lem_288 (P := fun _ => D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (fun _ _ => core_arithmetic_mem_lem_984 0 _) w) (Q := fun _ => D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (fun _ _ => core_arithmetic_mem_lem_984 0 _) i j) (by omega)) (core_arithmetic_mem_lem_984 _ _)
  have polynomial_rings_le_lem_1608 : Fintype.card (Fin D.n) * A 3 b ≤ A 4 b := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B ((Fintype.card_fin _).trans_le (ArtinGaloisNs2270.IsIdealAbsExistsPred n)) le_rfl
  have polynomial_rings_le_lem_1128 : A 3 b ≤ A 4 b := ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)
  have polynomial_rings_le_lem_1056 : A 4 b + A 4 b ≤ A 5 b := ArtinGaloisNs2270.ad B le_rfl le_rfl
  have polynomial_rings_exists_lem_148 : 16 + A 5 b ≤ A 6 b := ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl
  obtain ⟨L', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := core_arithmetic_exists_lem_1192 CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_1192 CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_9220 (B := A 6 b) (by omega) (by omega) (core_arithmetic_mem_lem_1240 (det_card_eq_lem abelianHeightsDef_260) polynomial_rings_le_lem_1608)
    (fun t => (tac_step_4 t).1) (core_arithmetic_eq_lem_2402 no polynomial_rings_le_lem_1128) (polynomial_rings_le_lem_1272 IsNormNormLePred (by omega))
  refine ⟨L', l1, core_arithmetic_eq_lem_2402 core_arithmetic_le_lem_1308 (by omega), core_arithmetic_le_lem_2090, fun i => ?_⟩
  have : ∀ t, D.co D.y₀ (y t) i = ∑ p, β (K.Λ fun j => if p = j then 1 else 0) i * val_iff_lem_8 (coreArithmeticDef_2528 (P t)) p := fun t =>
    (congrFun ((e t).trans ((β.comp K.Λ).toLinearMap.pi_apply_eq_sum_univ _)) i).trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun p _ => mul_comm _ _))
  simp only [this]
  exact card_abs_sum_mem_lem_2 _ fun p => sum_mem_lem_2050 _ (core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_24750 sqrtNormIntegralDef (core_arithmetic_eq_lem_20576 l1 (core_arithmetic_eq_of_matrix_lem_288 w (card_abs_eq_lem_22 abelianHeightsDef_260) p.1 p.2))) (by omega))
theorem matrix_eq_lem_2120 {y} {g : matrixDef_346 D.n q} (m : y ∈ D.X) (f : CoreArithmeticNs2402 D S₀ S₁ y g) : IsMultiplicativeSpectrumPoint (g * S₁) y := by
  choose u hu using fun j => (f.2.1 (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ Pi.single j 1)).1 (by rw [mulVec_mulVec, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 m])
  exact ⟨m, ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((f.2.1 _).2 ⟨v, rfl⟩), (of u)ᵀ,
    Matrix.ext fun i j => (congrFun (hu j) i).trans (by simp)⟩

section
variable (H : PolynomialRingsNs2228) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (convexMeasureDef_860 : IsMatrixExistsPred44) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred514) (un : MatrixStruct62) (no : MvpolyPolyPrimeStruct46) (IsNormAbsLtPred : PolynomialRingsNs120.IsAbsExistsPred366) (core_arithmetic_lt_lem_330 : MvpolyPolyTotDegStruct32)
  {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : PolynomialRingsNs1454 ζ F) (g : CoreArithmeticNs1034 D b)
include H ho convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred core_arithmetic_lt_lem_330 M0 LinearRecurrenceNs110 bs o g
section
variable (l : b ≤ R) (IsConvexMeasureExistsPred82 : A 9 (F^[2] R) ≤ Z) (ac : MatrixLinearNs2194 D M θ ζ b O ψ) (fr : MatrixLinearNs718 D M b O ψ G G' S₀ S₁)
include l IsConvexMeasureExistsPred82 ac fr
theorem abelianHeightsDef_4 (c : PolynomialRingsNs50 ζ R 1000 φ) (mp : Set.MapsTo φ (MatrixLinearNs1610 1000 a) (ψ '' O)) : ∃ 𝔉 : _ → Prop,
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, LinearRecurrenceNs142 D θ Z fun x => 𝔉 (arithmeticAction γ x)) ∧ ∀ x ∈ ArtinGaloisNs846 a, ∃ w ∈ O, 𝔉 w ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := H.matrix_linear_le_lem_368 D
  have matrix_linear_eq_lem_6810 := c.1.matrix_linear_eq_lem_6810
  have IsMvpolyPolyExistsPred142 : ContainsSpecialLinear R := le_trans g.matrix_linear_le_lem_2338.1 l
  have gp : ∀ k, ∀ x ∈ MatrixLinearNs1610 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    convexMeasureDef_860 s ζ F R o IsMvpolyPolyExistsPred142 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (matrix_linear_eq_lem_6810 x u) k) (c.1.complex_analytic_eq_lem_432 k)
  have IsMvpolyPolyIrredExistsPred : R ≤ F^[2] R := abs_le_of_mono_lem_12 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp IsMvpolyPolyIrredExistsPred IsConvexMeasureExistsPred82
  obtain ⟨⟨matrixLinearDef_978, -, m, submodule_iff_lem_122, f, mvpoly_poly_eq_lem_1152, complex_analytic_eq_lem_432, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ContainsSpecialLinear S := le_trans IsMvpolyPolyExistsPred142 IsMvpolyPolyIrredExistsPred
  have artinGaloisDef_1354 := l.trans IsMvpolyPolyIrredExistsPred
  have convexMeasureDef_254 := g.matrix_linear_le_lem_2338.2.1.trans artinGaloisDef_1354
  have matrix_linear_le_lem_2040 : (1 : V a) ∈ ArtinGaloisNs846 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (complex_analytic_mem_lem_158 (by norm_num) matrix_linear_le_lem_2040)
  obtain ⟨γ, hγ, h_step_hyp_27466⟩ := ac.sum_ne_zero_of_abs_lem y₀ u₀
  obtain ⟨y, T, p, sumDef_200, e⟩ := mvpoly_poly_le_of_submodule_lem D M κ θ 𝒯 M0 LinearRecurrenceNs110 bs s ζ b r O ψ a φ ac matrix_linear_eq_lem_6810 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (complex_analytic_mem_lem_158 (by norm_num) matrix_linear_le_lem_2040)
    have := exp_le_lem_436 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (j := 0) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact sumDef_200 ▸ h_step_hyp_27466.trans this
  obtain ⟨N, matrixLinearDef_216, hT, gy⟩ := un D M (A 3 S) a y T (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (matrixLinearDef_978.trans IsMvpolyPolyIrredExistsPred)) p n0
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at matrixLinearDef_216 hT gy
  have hψ : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ k, ψ (y z) k = f (complexAnalyticDef_42 z) (ι k) := fun z u k => (congrFun (e z (lin_indep_iff_of_mvpoly_poly_lem u)).2 k).trans (hι k _ (abs_exists_lem_26 u))
  have finrankDef_12 : TensorLiouvilleNs16 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) :=
    polynomial_rings_eq_lem_3536 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ matrix_eq_zero_lem_44 (matrixLinearDef_216.2.2 j j j).2, polynomial_rings_le_lem_834 (hT j).2 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))⟩)
      ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred (matrixLinearDef_978.trans IsMvpolyPolyIrredExistsPred), ArtinGaloisNs2270.IsIdealAbsExistsPred convexMeasureDef_254, ArtinGaloisNs2270.IsIdealAbsExistsPred (fr.artin_galois_prop_lem_1672.1.trans artinGaloisDef_1354)⟩ fun z u v =>
      exp_le_lem_436 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => exp_norm_sum_le_lem_8 u j) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
        ((gy z u).trans (exp_norm_le_of_abs_lem_2 u v (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)) (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (lin_indep_iff_of_mvpoly_poly_lem u)).2 ▸
          submodule_zmod_eventually_lem_2 u (gp k _ (exp_mem_lem_18 u)) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred)))
        (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))
  have fl : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, CoreArithmeticNs2402 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)).1).2
  obtain ⟨mvpolyPolyIdealDef_138, hn⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) p (n0.trans (Nat.cast_le.2 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))) matrixLinearDef_216
    (fun j => (hT j).1) finrankDef_12 fl
  obtain ⟨Γ, h_step_hyp_39186, hΓ⟩ := fr.artinGaloisDef_1108
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at hn
  obtain ⟨ι₀, h₀⟩ := ac.mvpolyPolyDef_720
  have IsLogHeightDiscrFinrankExistsPred30 : S ≤ Z := (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans IsConvexMeasureExistsPred82
  refine ⟨(· ∈ y '' MatrixLinearNs2108 a), fun δ hδ => ?_, fun x u => ?_⟩
  · have artinGaloisDef_260 : IsMatrixLinearEqPred634 D.L D.y₀ δ⁻¹ := (((PureShimura.L.card_abs_eq_lem_4 D M).1 _).1 (inv_mem hδ)).1
    have mvpolyPolyProdDef_8 := fun z (u : z ∈ MatrixLinearNs2108 a) => p.2.1 (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))
    refine ⟨a, (matrixLinearDef_978.trans IsMvpolyPolyIrredExistsPred).trans IsLogHeightDiscrFinrankExistsPred30, fun z => arithmeticAction δ⁻¹ (y z), fun z i => f (complexAnalyticDef_42 z) (ι (ι₀ i)),
      fun x ⟨z, u, k⟩ => ⟨z, u, (congrArg (arithmeticAction δ⁻¹) k).trans (PolynomialRingsNs1358.matrixLinearDef_962 δ x)⟩, fun z u => ⟨WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 artinGaloisDef_260 (mvpolyPolyProdDef_8 z u), fun i => ?_,
        fun i => analyticAt_pi_iff.1 ((mvpoly_poly_eq_lem_1152.1 _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))).comp (deriv_eq_lem_706 z)) _, ?_, ?_⟩, fun J _ _ L z c b' hb combinatoricsGraphDef_40 IsNormNormLePred => ?_⟩
    · obtain ⟨χ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((ho D).2.1 _ (((ho D).2.1 (fun y => D.co D.y₀ y i)
        ⟨(· i), (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩).2.2 _ artinGaloisDef_260)).2.1
      exact polynomial_rings_eq_lem_6666 K p (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u)) (g := fun x => D.co D.y₀ (arithmeticAction δ⁻¹ x) i) ⟨χ, linear_recurrence_eq_lem_486 _ ⟨_, mvpolyPolyProdDef_8 z u, rfl⟩, eventually_mem_nhdsWithin.mono linear_recurrence_eq_lem_500⟩
    · obtain ⟨c, c0, k⟩ := h₀ _ (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))).1
      obtain ⟨c', c1, k'⟩ := (bs.sep _ (mvpolyPolyProdDef_8 z u) _ (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 artinGaloisDef_260 (mvpolyPolyProdDef_8 z u))).2 ⟨_, inv_mem hδ, rfl⟩
      exact ⟨c' * c, mul_ne_zero c1 c0, funext fun i => by
        rw [k', Pi.smul_apply, Pi.smul_apply, k, hψ z (artin_galois_eq_lem_2998 u), smul_eq_mul, smul_eq_mul, mul_assoc]⟩
    · refine ((abelian_heights_eventually_lem_10 (matrix_linear_eq_lem_6810 _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))).differentiableAt (im _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))) (φ (complexAnalyticDef_42 z))).and
        (nhdsWithin_le_nhds (complex_analytic_le_lem_4.mem_nhds (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))))).mono fun w v h => v.1 ?_
      rw [← (e w v.2).2, PolynomialRingsNs1358.inj _ h, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))).2]
    · have MatrixLinearNs1520 := IsLogHeightDiscrFinrankExistsPred30.trans hb
      obtain ⟨L₁, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338⟩ := ComplexAnalyticNs128.matrix_linear_prop_of_matrix_lem CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_1192 CoreArithmeticNs1418.ConvexMeasureNs2090.combinatorics_graph_eq_lem_2238 CoreArithmeticNs1418.ConvexMeasureNs2090.matrix_linear_eq_lem_9220 core_arithmetic_lt_lem_330 combinatoricsGraphDef_40 (polynomial_rings_le_lem_1272 IsNormNormLePred (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
        le_rfl (κ := matrix_linear_mem_lem_2370 D.L ℂ) (le_trans B MatrixLinearNs1520) ((submodule_iff_lem_122.trans IsMvpolyPolyIrredExistsPred).trans MatrixLinearNs1520) (mvpoly_poly_eq_lem_1152.mono (IsMvpolyPolyIrredExistsPred.trans MatrixLinearNs1520) subset_rfl)
        (fun i => (complex_analytic_eq_lem_432 i).mono (IsMvpolyPolyIrredExistsPred.trans MatrixLinearNs1520) subset_rfl fun _ _ => rfl) (ComplexAnalyticNs128.complex_analytic_le_lem_38 finrankDef_12 (IsConvexMeasureExistsPred82.trans hb))
        (core_arithmetic_eq_lem_18476 K p (fun z u => (e z u).1) fr mvpoly_poly_eq_lem_1152 hψ (((ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)).trans IsConvexMeasureExistsPred82).trans hb))
        (PureShimura.L.det_ne_zero_lem_14 D.mem) fun i k => ((CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (u := fun z => ψ (y z)) (h_step_hyp_39186 i k) fun t => CoreArithmeticNs226.matrix_linear_prop_lem_36 ⟨ι t, fun z u => hψ z u t⟩).mono
          ((mul_one b).trans_le (artinGaloisDef_1354.trans MatrixLinearNs1520))).congr fun z u => congrFun₂ (hΓ _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)).1) i k
      obtain ⟨L', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := polynomial_rings_exists_lem_432 H (le_trans B MatrixLinearNs1520) (convexMeasureDef_254.trans MatrixLinearNs1520) sqrtNormIntegralDef core_arithmetic_le_lem_1308 (P := fun t => CombinatoricsGraphNs1064.IsAbsPropPred2 D δ⁻¹ * (G (y (z t)) * S₁))
        (y := fun t => arithmeticAction δ⁻¹ (y (z t))) (fun i j => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_of_matrix_lem_288 (P := fun _ => CombinatoricsGraphNs1064.IsAbsPropPred2 D δ⁻¹) (fun _ _ => core_arithmetic_mem_lem_984 0 _)
          (core_arithmetic_eq_of_matrix_lem_288 core_arithmetic_le_lem_6338 (Q := fun _ => S₁) fun _ _ => core_arithmetic_mem_lem_984 0 _) i j) (by omega)) fun t =>
        ⟨by rw [Matrix.mul_assoc, Matrix.mul_assoc, (fl _ (artin_galois_eq_lem_2998 (combinatoricsGraphDef_40.artin_galois_eq_lem_2998 t))).1], (matrix_eq_lem_2120 (mvpolyPolyProdDef_8 _ (combinatoricsGraphDef_40.artin_galois_eq_lem_2998 t)) (fl _ (artin_galois_eq_lem_2998 (combinatoricsGraphDef_40.artin_galois_eq_lem_2998 t)))).mvpoly_poly_eq_lem_4
          (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 artinGaloisDef_260).1 ((CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 artinGaloisDef_260).2.2 _ (mvpolyPolyProdDef_8 _ (combinatoricsGraphDef_40.artin_galois_eq_lem_2998 t)))⟩
      exact ⟨L', fun u m => linear_recurrence_eq_lem_486 u (l1 u m), linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, fun i => core_arithmetic_mem_lem_1240 (core_arithmetic_eq_lem_20576 linear_recurrence_eq_lem_486 (core_arithmetic_le_lem_2090 _)) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)), linear_recurrence_eq_lem_844⟩
  · obtain ⟨z, hz, rfl⟩ := abs_le_lem_878 u
    have surjDef_24 : z ∈ MatrixLinearNs2108 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, IsCombinatoricsGraphLePred60, tr⟩ := hn z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := IsNormAbsLtPred D _ a N (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (polynomial_rings_le_lem_960 matrixLinearDef_216 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))) mvpolyPolyIdealDef_138 (fun j => (z j).im) (fun j => (hz j).2) x hx IsCombinatoricsGraphLePred60 _ tr
    rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at this
    exact ⟨y z, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 surjDef_24))).1, ⟨z, surjDef_24, rfl⟩, this, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 surjDef_24))).2⟩

theorem artin_galois_eq_lem_7100 {C} (cl : ConvexMeasureGenNs C) (ce : ∀ 𝔉, LinearRecurrenceNs142 D θ Z 𝔉 → C 𝔉 c₀) (IsNormLePred22 : CoreArithmeticNs1474 ζ R (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ b)) :
    ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, C (fun x => 𝔉 (arithmeticAction γ x)) (R * c₀)) ∧
      ∀ x ∈ O, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ x) ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) (arithmeticAction γ x) := by
  obtain ⟨N, hN, a, φ, c, IsNormLePred22⟩ := IsNormLePred22
  have : ∀ i, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, C (fun x => 𝔉 (arithmeticAction γ x)) c₀) ∧
      ∀ x ∈ ArtinGaloisNs846 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ ArtinGaloisNs846 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ MatrixLinearNs1610 1000 (a i) := complex_analytic_mem_lem_158 (by norm_num) u
      exact (abelianHeightsDef_4 H ho convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred core_arithmetic_lt_lem_330 M0 LinearRecurrenceNs110 bs o g l IsConvexMeasureExistsPred82 ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k =>
          ⟨fun γ m => ce _ (k.1 γ m), fun x u _ => k.2 x u⟩
    · exact ⟨fun _ => False, fun _ _ => cl.up _ _ _ _ (cl.un Empty (fun _ _ => False) c₀ 1 (·.elim) (by simp)) (fun _ => False.elim)
        (one_mul _).le, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨fun x => ∃ i, 𝔉 i x, fun γ m => cl.un _ _ _ _ (fun i => h i γ m) ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := IsNormLePred22 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.mvpolyPolyDef_720
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_ne_zero_hyp_170, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_ne_zero_hyp_170 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem SchemesCurvesNs32 (ce : IsComplexAnalyticLePred6) (sg : IsLinearRecurrenceIffPred8) (al : ArtinGaloisNs142 D M θ ζ b) {C} (cc : ConvexMeasureGenNs C) (IsConvexMeasureExistsPred82 : artinGaloisDef (IsCombinatoricsGraphLePred60 F) b ≤ Z) (hc : ∀ 𝔉, LinearRecurrenceNs142 D θ Z 𝔉 → C 𝔉 c₀) :
    C (ConvexMeasureNs1340 D b) (Z * (Z * (Z * c₀))) := by
  classical
  obtain ⟨𝒪, n, IsNormLePred22, h⟩ := al
  have B := g.matrix_linear_le_lem_2338.1
  have l : b ≤ F^[115 * b] b := abs_le_of_mono_lem_12 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) b := by
    have polynomial_rings_eq_lem_4406 : b + b ≤ IsCombinatoricsGraphLePred60 F b := ((ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)).trans (o.matrixLinearDef_1292.le b)).trans (abs_le_of_mono_lem_12 o (j := 1) (k := 99) (by decide) b)
    have mvpoly_poly_eq_lem_1986 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (k := 9 + 9) (by decide)).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.ge.trans ((o.matrixLinearDef_1292.le _).trans (o.matrixLinearDef_1292.mono (o.matrixLinearDef_1292.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, PureShimuraBounds.artinGaloisDef]
    generalize IsCombinatoricsGraphLePred60 F b = t at polynomial_rings_eq_lem_4406
    rw [IsCombinatoricsGraphLePred60, ← Function.iterate_mul]
    exact abs_le_of_mono_lem_12 o (by omega) b
  have cl : ∀ r ≤ b, CoreArithmeticNs1474 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (abs_le_of_mono_lem_12 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  replace L := L.trans IsConvexMeasureExistsPred82
  have : ∀ O : 𝒪, ∃ 𝔉 : _ → Prop, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, C (fun x => 𝔉 (arithmeticAction γ x)) (R * c₀)) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ x) ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) (arithmeticAction γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    artin_galois_eq_lem_7100 H ho convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred core_arithmetic_lt_lem_330 M0 LinearRecurrenceNs110 bs o g l ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans L) ac fr cc hc (cl r ac.op.1)
  choose 𝔉 k k' using this
  have IsMvpolyPolyIrredExistsPred : R ≤ F^[2] R := abs_le_of_mono_lem_12 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k' IsMvpolyPolyIrredExistsPred
  have artinGaloisDef_1354 : b ≤ A 8 S := ArtinGaloisNs2270.IsIdealAbsExistsPred (l.trans IsMvpolyPolyIrredExistsPred)
  have MatrixLinearNs1398 : ContainsSpecialLinear (A 8 S) := le_trans B artinGaloisDef_1354
  have h_ne_zero_hyp_1104 := g.matrix_linear_le_lem_2338.2.1.trans artinGaloisDef_1354
  obtain ⟨Γ, CoreArithmeticNs3954, G2⟩ := PolynomialRingsNs1194.inj_card_iff_lem D.n (PolynomialRingsNs274.tensorPower^[10] (A 2 (A 8 S)))
  have h_step_hyp_47984 : Γ.card ≤ Z := (CoreArithmeticNs3954.trans (PolynomialRingsNs1358.matrix_linear_le_lem_368 ((ArtinGaloisNs2270.IsIdealAbsExistsPred h_ne_zero_hyp_1104).trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 10 _)))).trans ((Function.iterate_add_apply PolynomialRingsNs274.tensorPower 2 10 _).ge.trans
    ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (MatrixLinearNs1398.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (by decide)).trans ((ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans ArtinGaloisNs2270.core_arithmetic_le_lem_2860).le.trans ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans L))))
  have CoreArithmeticNs1006 : R ≤ Z := (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred).trans L
  refine cc.up _ _ _ _ (cc.un (Γ.filter (· ∈ D.core_arithmetic_eq_of_matrix_lem_476 M)) (fun γ x => ∃ O, 𝔉 O (arithmeticAction γ.1 x)) _ Z (fun γ => cc.un _ _ _ Z
    (fun O => k O _ (Finset.mem_filter.1 γ.2).2) ((Fintype.card_coe 𝒪).trans_le (n.trans (l.trans CoreArithmeticNs1006))))
      ((Fintype.card_coe _).trans_le ((Γ.card_filter_le _).trans h_step_hyp_47984))) (fun x ⟨P, p1, p2⟩ => ?_) (by gcongr)
  obtain ⟨O, v, w⟩ := IsNormLePred22 x p2.1
  obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
  exact ⟨⟨γ, Finset.mem_filter.2 ⟨(G2 γ).2 (PolynomialRingsNs1358.small sg MatrixLinearNs1398 h_ne_zero_hyp_1104 (polynomial_rings_le_lem_834 p1 artinGaloisDef_1354) (((PureShimura.L.card_abs_eq_lem_4 D M).1 _).1 hγ).1 (polynomial_rings_eq_zero_lem_218 p2
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 artinGaloisDef_1354))) p'), hγ⟩⟩, _, p⟩
end
end MixedShimuraBounds.C
