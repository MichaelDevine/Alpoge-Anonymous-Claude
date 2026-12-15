module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.ArtinGaloisNs3136ArtinGaloisNs976

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

private theorem artin_galois_eq_zero_lem_538 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : (g • x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816]

private theorem artin_galois_eq_zero_lem_272 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : g • (0 : h.W.M.F) = 0 := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_490]

private theorem artin_galois_eq_lem_510 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← artin_galois_eq_zero_lem_272 (h := h) g]
  exact _root_.dist_smul g x 0

private theorem artin_galois_eq_lem_3940 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974]

private theorem artin_galois_eq_lem_9126 (x : h.W.M.F) : (injDef_80 h.toExt).φ x =
    ConvexMeasureNs826.matrix_linear_prop_lem_2170 (computable_eq_lem_48 (artin_galois_eq_lem_2234 h.toExt)) (fun B => combinatorics_graph_eq_lem_6212 (artin_galois_eq_lem_2234 h.toExt) Unit B) x := rfl

private theorem artin_galois_eq_lem_9690 (x : h.W.M.F) : ((injDef_80 h.toExt).φ x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem := by
  rw [artin_galois_eq_lem_9126]
  exact MatrixLinearNs370.convex_measure_iff_lem_26 _ _ x

private theorem artin_galois_eq_zero_lem_92 (x x' : h.W.M.F) :
    dist ((injDef_80 h.toExt).φ x) ((injDef_80 h.toExt).φ x') = dist x x' := by
  rw [artin_galois_eq_lem_9126, artin_galois_eq_lem_9126]
  exact (ConvexMeasureNs826.convex_measure_eq_lem_3730 _ _).dist_eq x x'

private theorem artin_galois_eq_lem_3232 (x : h.W.M.F) : norm_integral_eq_of_measurable_lem ((injDef_80 h.toExt).φ x) = norm_integral_eq_of_measurable_lem x := by
  rw [artin_galois_eq_lem_9126]
  exact MatrixLinearNs370.convex_measure_eq_lem_3402 _ _ x

private theorem artin_galois_eq_lem_638 (x x' : h.W.M.F) :
    (injDef_80 h.toExt).φ (x ⊞₂ x') = (injDef_80 h.toExt).φ x ⊞₂ (injDef_80 h.toExt).φ x' := by
  rw [artin_galois_eq_lem_9126, artin_galois_eq_lem_9126, artin_galois_eq_lem_9126]
  exact ConvexMeasureNs826.convex_measure_eq_lem_1150 _ _ x x'

private theorem artin_galois_eq_lem_9550 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (x : h.W.M.F) :
    (injDef_80 h.toExt).φ (g • x) = IsCoreArithmeticEqPred10 g • (injDef_80 h.toExt).φ x :=
  combinatorics_graph_eq_lem_3776 (artin_galois_eq_lem_2234 h.toExt) g x

private theorem artin_galois_eq_lem_7828 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {Λ : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X} (hΛ : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g Λ = Λ)
    (x : h.W.M.F) (n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X) :
    (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 Λ (g • x) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) =
      (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)).wittSubspaceDef_534 Λ x n := by
  have e1 := ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p g x n
  have e2 := ArtinGaloisNs3136.core_arithmetic_eq_lem_3396 h p g x Λ
  rw [hΛ] at e2
  show (h.norm_iff_lem p).b (g • x) ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) - (h.norm_iff_lem p).b (g • x) Λ =
    (h.norm_iff_lem p).b x n - (h.norm_iff_lem p).b x Λ
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, e1, e2]

private theorem artin_galois_eq_lem_3688 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (n : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.X) :
    (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.convex_measure_eq_lem_7024 ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 g n) = (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.convex_measure_eq_lem_7024 n :=
  (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_7024 g n.pt.2

private theorem artin_galois_eq_lem_8670 (s : MatrixLinearStateNs h p) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 (IsCoreArithmeticEqPred10 g) s.IsConvexMeasureExistsPred2 = s.IsConvexMeasureExistsPred2 :=
  Chain2.ext (Subtype.ext (s.polynomial_rings_exists_lem g))

private theorem artin_galois_eq_zero_lem_530 (s : MatrixLinearStateNs h p) : mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 Chain2.o = s.IsConvexMeasureExistsPred2 :=
  Chain2.ext (Subtype.ext (convex_measure_eq_lem_578 s.artin_galois_mem_lem_414.2))

private theorem artin_galois_eq_zero_lem_862 (s : MatrixLinearStateNs h p) {m : s.prodDef_4.X} (hm : s.prodDef_4.convex_measure_eq_lem_7024 m = 0) :
    (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 m) = 0 := by
  have h0 : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 s.IsConvexMeasureExistsPred2.pt.1 = 0 := s.artin_galois_mem_lem_414.1
  have hm' : ((h.core_arithmetic_eq_lem_17920 p).T.core_arithmetic_prop_lem_1400 s.IsConvexMeasureExistsPred2.pt.1 s.artin_galois_mem_lem_414.2).toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 = 0 := hm
  rw [card_eq_lem_20 s.artin_galois_mem_lem_414.2 m.pt.2, h0] at hm'
  have e : (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (mvpoly_poly_eq_lem_4 s.artin_galois_mem_lem_414.2 m).pt.1 = (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 m.pt.1 :=
    congrArg (h.core_arithmetic_eq_lem_17920 p).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (convex_measure_eq_lem_2320 s.artin_galois_mem_lem_414.2 m)
  exact e.trans (by simpa using hm')

private theorem witt_subspace_le_lem_216 {𝔏 X : Type*} [CoreArithmeticExtendNs4 𝔏] [MetricSpace X] (S : CoreArithmeticNs3676 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : FilteredRingGrading 𝔏} (ha : IsCardLePred12 a) (ha' : IsCardLePred12 a') :
    |S.wittSubspaceDef_534 Λ a M - S.wittSubspaceDef_534 Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.core_arithmetic_le_lem_1526 M hM Λ hΛ a a' ha ha'
  unfold CoreArithmeticNs3676.wittSubspaceDef_534
  convert e using 2
  ring

private theorem artin_galois_mem_lem_724 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset CombinatoricsGraphNs16, ConvexMeasureConeNs26 I x) :
    ∃ J₀ : Finset CombinatoricsGraphNs16, ∀ x ∈ l, ConvexMeasureConeNs26 J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (matrix_eq_zero_lem_168 x hx).mono Finset.subset_union_right

theorem abs_eq_lem_14 (U : ConvexMeasureNs30 h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      CoreArithmeticNs1634 h.toExt {y} {z} → ∀ m : U.s.prodDef_4.X, U.s.prodDef_4.convex_measure_eq_lem_7024 m = 0 → dist m Chain2.o ≤ A * ρ →
        U.s.prodDef_4.b y m + U.s.prodDef_4.b z m - A * γ ≤ U.s.prodDef_4.b (y ⊞₂ z) m := by
  intro y u h_step_hyp_306 z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := h_step_hyp_306
  set S := TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p) with hS
  set φ := (injDef_80 h.toExt).φ with hφ
  obtain ⟨k, I, J, h_step_hyp_7186, -, h_step_hyp_62032, h_zmod_hyp_30⟩ := disjoint_exists_lem_62 h.toExt hyz g⁻¹ U.I₀
  have h_mvpoly_poly_hyp_4 : k • y = g⁻¹ • y := (h_step_hyp_62032 y rfl).1
  have h_step_hyp_56120 : ConvexMeasureConeNs26 J (k • z) := h_zmod_hyp_30 z rfl
  obtain ⟨J₀, hJ₀⟩ := artin_galois_mem_lem_724 U.s.IsSchemesCurvesNeZeroPred10
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.log_eventually_lem_8 x hx; ⟨I', hI'⟩)
  obtain ⟨σ, h_step_hyp_50652, h_step_hyp_6148, val_fld_1388, h_step_hyp_21208, -, h_le_hyp_6006⟩ := artin_galois_prop_of_disjoint_lem_10 U.s J₀ hJ₀ h_step_hyp_7186.symm
  set Λ := U.s.IsConvexMeasureExistsPred2 with h_step_hyp_40176
  set M := (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 (IsCoreArithmeticEqPred10 k) (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.prodDef_4.b x m = S.wittSubspaceDef_534 Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.artin_galois_eq_lem_8352 x hm, hM, artin_galois_eq_lem_7828 σ h_step_hyp_50652, hφ, artin_galois_eq_lem_9550, artin_galois_eq_lem_7828 (IsCoreArithmeticEqPred10 k) (artin_galois_eq_lem_8670 U.s k)]
  have h_le_hyp_7514 : M ∈ S.Z := by
    show (h.core_arithmetic_eq_lem_17920 p).norm_iff_lem.convex_measure_eq_lem_7024 M = 0
    rw [hM, artin_galois_eq_lem_3688, artin_galois_eq_lem_3688]
    exact artin_galois_eq_zero_lem_862 U.s hm
  have h_lt_hyp_1876 : Λ ∈ S.ComplexAnalyticNs18 := U.s.artin_galois_mem_lem_414
  have h_mem_hyp_3806 : Λ ∈ S.Z := S.val_fld_1920 h_lt_hyp_1876
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m) Λ := by
      calc dist M Λ = dist ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 (IsCoreArithmeticEqPred10 k) (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m)))
            ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 (IsCoreArithmeticEqPred10 k) Λ)) := by rw [artin_galois_eq_lem_8670 U.s k, h_step_hyp_50652]
        _ = dist (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m) Λ := by
          rw [((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_5640 σ).dist_eq, ((h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convex_measure_eq_lem_5640 (IsCoreArithmeticEqPred10 k)).dist_eq]
    have e2 : dist (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m) Λ = dist m Chain2.o := by
      calc dist (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m) Λ = dist (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 m) (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2 Chain2.o) := by
            rw [artin_galois_eq_zero_lem_530 U.s]
        _ = dist m Chain2.o := (mvpoly_poly_eq_lem_4 U.s.artin_galois_mem_lem_414.2).dist_eq m Chain2.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.val_fld_2370 i).1 with hy₁
  have h_mem_hyp_300 : y₁ ∈ U.Y := (U.mem i).1
  have h_step_hyp_55816 : IsCardLePred12 y₁ := (U.IsCoreArithmeticMemPred22.1 y₁ h_mem_hyp_300).1
  set IsPolynomialRingsExistsPred146 := σ • φ (k • y) with h_mem_hyp_2608
  set CoreArithmeticNs3124 := σ • φ (k • z) with h_diff_hyp
  have h_step_hyp_10496 : IsCardLePred12 IsPolynomialRingsExistsPred146 := by
    show IsPolynomialRingsExistsPred146.integrable_integral_eq_of_tendsto_lem = 0
    rw [h_mem_hyp_2608, artin_galois_eq_zero_lem_538, artin_galois_eq_lem_9690, artin_galois_eq_zero_lem_538]
    exact hy0
  have h_step_hyp_56270 : CoreArithmeticNs3124.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [h_diff_hyp, artin_galois_eq_zero_lem_538, artin_galois_eq_lem_9690, artin_galois_eq_zero_lem_538]
    exact hz.1
  have h_le_hyp_8020 : norm_integral_eq_of_measurable_lem CoreArithmeticNs3124 ≤ ρ := by
    rw [h_diff_hyp, artin_galois_eq_lem_510, artin_galois_eq_lem_3232, artin_galois_eq_lem_510]
    exact hz.2
  have h_step_hyp_30406 : ConvexMeasureConeNs26 val_fld_1388 CoreArithmeticNs3124 := h_le_hyp_6006 (k • z) h_step_hyp_56120
  obtain ⟨h_step_hyp_54474, h_step_hyp_24532, h_step_hyp_16446, h_step_hyp_30928, h_step_hyp_41422⟩ := convex_measure_exists_lem_492 h.toExt h_step_hyp_56270 h_step_hyp_30406 U.val_fld_6056
  have h_le_hyp_13698 : norm_integral_eq_of_measurable_lem h_step_hyp_54474 ≤ ρ + U.θ := by
    have := dist_triangle h_step_hyp_54474 CoreArithmeticNs3124 0
    have e : norm_integral_eq_of_measurable_lem h_step_hyp_54474 = dist h_step_hyp_54474 0 := rfl
    have e' : norm_integral_eq_of_measurable_lem CoreArithmeticNs3124 = dist CoreArithmeticNs3124 0 := rfl
    rw [dist_comm] at h_step_hyp_41422
    linarith
  have h_step_hyp_18114 : U.t • h_step_hyp_54474 ∈ IsAbsExistsPred58 h.toExt U.r' := by
    refine ⟨CoreArithmeticNs3676.core_arithmetic_le_lem_5044 h_step_hyp_24532 U.t, ?_, ?_, val_fld_1388, h_step_hyp_21208, ?_⟩
    · obtain ⟨a, ha⟩ := h_step_hyp_16446
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
      calc (U.t : ℝ) * norm_integral_eq_of_measurable_lem h_step_hyp_54474 ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left h_le_hyp_13698 U.t.2
        _ ≤ U.r' := U.matrix_linear_le_lem_810
    · intro g' I' hg' hd
      have e := h_step_hyp_30928 g' I' hg' hd
      rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
      rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, e]
  have hsup := CoreArithmeticNs3676.CoreArithmeticNs50.abs_eq_lem_14 S h_lt_hyp_1876 U.schemes_curves_eq_lem_248 U.IsCoreArithmeticMemPred22 U.adm h_mem_hyp_300 h_step_hyp_24532 h_step_hyp_16446 U.convex_measure_le_lem_750 h_step_hyp_18114 h_le_hyp_7514
  have hdy : dist IsPolynomialRingsExistsPred146 y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := h_step_hyp_6148 (U.val_fld_2370 i).1 (U.abs_eq_zero_fld i).1
    rw [h_mem_hyp_2608, ← hfix, _root_.dist_smul, hy₁, artin_galois_eq_zero_lem_92, h_mvpoly_poly_hyp_4]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.val_fld_2370 i).1
    have matrix_linear_eq_lem_9940 := (U.sum_ne_zero_of_abs_lem i).1
    rw [dist_comm (U.val_fld_2370 i).1] at matrix_linear_eq_lem_9940
    linarith
  have h_norm_lt_hyp_44 : dist CoreArithmeticNs3124 h_step_hyp_54474 ≤ U.θ := h_step_hyp_41422
  have hdb : dist (IsPolynomialRingsExistsPred146 ⊞₂ CoreArithmeticNs3124) (y₁ ⊞₂ h_step_hyp_54474) ≤ 2 * U.θ := by
    have := convex_measure_eq_lem_7224 IsPolynomialRingsExistsPred146 CoreArithmeticNs3124 y₁ h_step_hyp_54474
    linarith
  have prod_prop_lem : σ • φ (k • (y ⊞₂ z)) = IsPolynomialRingsExistsPred146 ⊞₂ CoreArithmeticNs3124 := by
    rw [artin_galois_eq_lem_3940, hφ, artin_galois_eq_lem_638, artin_galois_eq_lem_3940]
  have h_step_hyp_7232 : IsCardLePred12 (IsPolynomialRingsExistsPred146 ⊞₂ CoreArithmeticNs3124) := by
    show (IsPolynomialRingsExistsPred146 ⊞₂ CoreArithmeticNs3124).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_10496, h_step_hyp_56270, add_zero]
  have h_step_hyp_32278 : IsCardLePred12 (y₁ ⊞₂ h_step_hyp_54474) := by
    show (y₁ ⊞₂ h_step_hyp_54474).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_55816, h_step_hyp_24532, add_zero]
  have l1 := witt_subspace_le_lem_216 S h_mem_hyp_3806 h_le_hyp_7514 h_step_hyp_10496 h_step_hyp_55816
  have sqrtNormIntegralDef := witt_subspace_le_lem_216 S h_mem_hyp_3806 h_le_hyp_7514 h_step_hyp_56270 h_step_hyp_24532
  have core_arithmetic_le_lem_1308 := witt_subspace_le_lem_216 S h_mem_hyp_3806 h_le_hyp_7514 h_step_hyp_32278 h_step_hyp_7232
  rw [dist_comm] at core_arithmetic_le_lem_1308
  rw [hb y, hb z, hb (y ⊞₂ z), prod_prop_lem]
  have hθ := U.val_fld_6056
  have h_le_hyp_9232 : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist IsPolynomialRingsExistsPred146 y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have log_sum_prod_exists_lem : dist CoreArithmeticNs3124 h_step_hyp_54474 * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul h_norm_lt_hyp_44 hD hD0 hθ.le
  have abelian_heights_eq_lem_2914 : dist (IsPolynomialRingsExistsPred146 ⊞₂ CoreArithmeticNs3124) (y₁ ⊞₂ h_step_hyp_54474) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.convex_measure_le_lem_750; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 sqrtNormIntegralDef).2
  have a3 := (abs_le.1 core_arithmetic_le_lem_1308).2
  nlinarith [mul_nonneg hθ.le h_le_hyp_9232]

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
