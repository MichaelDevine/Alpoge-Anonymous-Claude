import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.MatrixLinear.ArtinGaloisNs78CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs2150Den

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs2150 CoreArithmeticNs3622
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 matrixDef_792)
open OptimalSubvarieties (matrixLinearDef_962 matrixMatrixDef_14 linearRecurrenceDef IsMatrixLinearIffPred110)
section
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ x : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
theorem matrix_linear_exists_lem_1506 (a : CoreArithmeticStruct268) (o : CoreArithmeticNs20 D ℂ *ᵥ x = 0) : ∃ S, matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 (polynomialRingsDef_562 e x) S := by
  obtain ⟨v, S, h⟩ := sum_eq_lem_26 e a.l.val_fld_388 (prod_eq_lem_6 x)
  obtain ⟨S', h'⟩ := coreArithmeticDef_14 e a.l.val_fld_388 (log_sum_prod_exists_lem x)
  have : matrix_linear_eq_lem_5424 e x = linearRecurrenceDef 0 0 v (S + S') := by
    conv_lhs => rw [← matrix_linear_exists_lem_22 (D := D) x, o, zero_add, map_add, h, h', matrix_linear_eq_lem_13358 _ _ _ _ a.l.val_fld_388]
    simp
  exact ⟨_, matrix_eq_lem_922 e this ▸ this⟩
theorem matrix_linear_prop_of_matrix_lem_278 {q d : ℕ} (ε : Fin r → Fin q) (M : IsMatrixLinearIffPred110) {lam : ArtinGaloisNs1088 (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {CoreArithmeticNs782 : IsPolynomialRingsEqPred490 g ℂ →ₗ[ℂ] Fin q → IsPolynomialRingsEqPred490 n ℂ} (hm : ∀ b, (∀ t, CoreArithmeticNs782 b t ∈ G D ℂ 1) ∧
      suppSumDef e ε (CoreArithmeticNs782 b) = fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : ArtinGaloisNs1088 (g + r)) {Γ : CoreArithmeticNs1920 n ℂ} {δ : CoreArithmeticNs1920 B.D.n ℂ} {γ : AbelianHeightsNs14 g ℂ} (ha : mvpolyPolyMvpolyDef_106 ℂ e.α * Γ = δ * mvpolyPolyMvpolyDef_106 ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, matrix_linear_eq_lem_5424 e (Γ *ᵥ x) = linearRecurrenceDef 0 0 (γ * polynomialRingsDef_562 e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (PolynomialRingsNs1822 e ε lam (K * mvpolyPolyMvpolyDef_106 ℂ e.α) T ∘ₗ computable_eq_lem_48 q Γ ∘ₗ IsLogSqrtSumLePred C₁ CoreArithmeticNs782) =
      (K * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * C₁)).det ^ q * (matrixDef_792 (OptimalSubvarieties.tau_2 T) * γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).det := by
  rw [det_prod_exists_of_matrix_lem _ (computable_eq_lem_48 q (K * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * C₁))), matrix_det_eq_lem_154, det_prod_exists_of_matrix_lem _ (toLin' (matrixDef_792 (OptimalSubvarieties.tau_2 T) * γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (IsPolynomialRingsEqPred490 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (CoreArithmeticNs782 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (CoreArithmeticNs782 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S core_arithmetic_eq_lem_15176 using fun t => sum_eq_lem_26 e M ((hm b).1 t)
    choose S' hS using fun t => coreArithmeticDef_14 e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, sum_eq_of_matrix_lem_158 e ε core_arithmetic_eq_lem_15176]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, witt_subspace_eq_lem_2884, mulVec_add, h2 _ (c _).2, map_add, hT, hS, matrix_linear_eq_lem_13358 _ _ _ _ M, add_zero, add_zero, add_zero, matrix_linear_eq_lem_5152,
      Matrix.mul_assoc, matrix_eq_lem_922 e (core_arithmetic_eq_lem_15176 _)]
  · refine fun x y => funext fun t => ?_
    change (K * mvpolyPolyMvpolyDef_106 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (CoreArithmeticNs782 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, matrix_linear_eq_zero_lem_890 e ((hm _).1 _), matrix_linear_eq_zero_lem_890 e (y.2 t).2, mulVec_zero, add_zero]
end

theorem norm_integral_eq_of_measurable_lem (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) : MatrixLinearNs2598 := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨MatrixLinearNs328, M2, LinearRecurrenceNs110, MatrixLinearNs2616, l1, sqrtNormIntegralDef, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166, a.G.f.val_fld_574, a.G.f.val_fld_4024, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.matrix_linear_prop_lem_1014 B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := matrix_card_eq_zero_lem_2 e
  obtain ⟨CoreArithmeticNs782, hm⟩ := matrix_linear_mem_of_inj_lem e ε hε
  obtain ⟨lam, hl⟩ := matrix_linear_eq_lem_12378 e MatrixLinearNs328
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura.matrixLinearDef_510 B.D.L B.D.y₀)) ℂ) (δ δ' : CoreArithmeticNs1920 B.D.n ℂ), δᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * δ = matrix_linear_mem_lem_2370 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * δ * (mvpolyPolyMvpolyDef_106 ℂ e.α * (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : matrix_linear_mem_lem_2370 B.D.L ℂ * δ = δ'ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (mvpolyPolyMvpolyDef_106 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y = AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, LinearMap.det (PolynomialRingsNs1822 e ε lam ((AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ).2)ᵀ * matrix_linear_mem_lem_2370 B.D.L ℂ * mvpolyPolyMvpolyDef_106 ℂ e.α) (e.σ μ).1 ∘ₗ
      IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (IsLogSqrtSumLePred _ _), show LinearMap.id = computable_eq_lem_48 q (1 : CoreArithmeticNs1920 n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, matrix_linear_prop_of_matrix_lem_254 e ε MatrixLinearNs328 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, matrixLinearDef_962]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (matrix_linear_mem_lem_804 e h).2.1, matrixDef_792]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsFrame D μ₀ μ F) => det_eq_of_surj_lem (computable_eq_lem_48 q (of F)ᵀ) _ _ (fun p =>
    (artin_galois_eq_zero_lem_558 (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨computable_eq_lem_48 q R p, funext fun t => by rw [matrix_det_eq_lem_44, matrix_det_eq_lem_44, mulVec_mulVec, a, one_mulVec]⟩)
    (matrix_linear_iff_lem_202 e ε MatrixLinearNs328 hl MatrixLinearNs2616 l1 hc artinGaloisDef_260 h₀ hs f (fr _ (matrix_linear_mem_lem_804 e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (polynomial_rings_eq_lem_3638 a x artinGaloisDef_260 n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 (κ := Fin n × Fin (matrixLinearDef_510 D μ₀))
    { toFun c := computable_eq_lem_48 q (of fun i j => c (i, j))ᵀ ∘ₗ IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, schemesCurvesDef_666 s F = LinearMap.det (computable_eq_lem_48 q Fᵀ ∘ₗ IsLogSqrtSumLePred (β * ((matrix_linear_mem_lem_2370 B.D.L ℂ)⁻¹ * Cᵀ)) CoreArithmeticNs782 ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * schemesCurvesDef_666 s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, IsFrame D μ₀ μ F → ∀ (Γ : CoreArithmeticNs1920 n ℂ) (δ δ' : CoreArithmeticNs1920 B.D.n ℂ) (γ : AbelianHeightsNs14 g ℂ), mvpolyPolyMvpolyDef_106 ℂ e.α * Γ = δ * mvpolyPolyMvpolyDef_106 ℂ e.α → δ * δ' = 1 → MatrixLinearNs2814 B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, matrix_linear_eq_lem_5424 e (Γ *ᵥ x) = OptimalSubvarieties.linearRecurrenceDef 0 0 (γ * polynomialRingsDef_562 e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → schemesCurvesDef_666 s (Γᵀ * of F) =
        (C * (δ' * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ).2)).det ^ q * (matrixDef_792 (OptimalSubvarieties.tau_2 (e.σ μ).1) * γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).det * schemesCurvesDef_666 s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (matrix_linear_prop_of_matrix_lem_278 e ε MatrixLinearNs328 hl hm _ _ _ ha hr h2).symm.trans (k μ F f (computable_eq_lem_48 q Γ))
      rw [← LinearMap.comp_assoc, ← matrix_linear_eq_lem_13306, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.matrix_linear_mem_lem_2370 i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, matrix_linear_eq_lem_13306, LinearMap.comp_assoc, LinearMap.det_comp, matrix_det_eq_lem_154, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ tensorLiouvilleDef_126 hδ ha hr μ' h' (rfl : μ = artinGaloisDef_1108 ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨mvpolyPolyDef_182, ha, γ₀, b₀, hr, h4⟩ := polynomial_rings_eq_lem_5700 e M2 LinearRecurrenceNs110 MatrixLinearNs2616 sqrtNormIntegralDef tensorLiouvilleDef_126 hδ ha hr h'
    have h2 := (matrix_linear_prop_of_matrix_lem_254 e ε MatrixLinearNs328 hl hm _ _ _ ha hr).symm.trans (k (computable_eq_lem_48 q (artinGaloisDef_1108 ℂ γ)))
    rw [← LinearMap.comp_assoc, ← matrix_linear_eq_lem_13306, ← transpose_transpose (artinGaloisDef_1108 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (det_ne_zero_lem_166 hδ) (matrix_linear_eq_lem_8980 δ).1, mvpolyPolyDef_182] at h2
    have my := (matrix_linear_mem_lem_804 e h').2.1
    have h_measurable_hyp : arithmeticAction δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ h_measurable_hyp).2.2.2.2.2 (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 :) ⟨h_measurable_hyp, by
      change (ad B.D.L ℝ (arithmeticAction δ (e.σ μ').2)).map ofReal * (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2) = I • (artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2)
      rw [← matrix_eq_lem_400, matrix_eq_lem_1512, ← Matrix.mul_assoc, ← matrix_linear_eq_lem_11240 hδ, Matrix.mul_assoc, matrix_eq_lem_400, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 δ).1)).trans (fr _ my).1.2.2⟩
    replace b : artinGaloisDef_1108 ℂ δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 = AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (arithmeticAction δ (e.σ μ').2) * u := b
    have h3 : (C * (artinGaloisDef_1108 ℂ δ⁻¹ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (arithmeticAction δ (e.σ μ').2))).det * B.D.detDef_26 (artinGaloisDef_1108 ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (artinGaloisDef_1108 ℂ δ⁻¹), (matrix_linear_eq_lem_8980 δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨mvpolyPolyDef_182, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, matrix_linear_eq_lem_6000, matrix_linear_eq_zero_lem_890 e (k := 1) m, sum_eq_zero_lem_176]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, matrix_linear_eq_zero_lem_260 m u, add_zero, Matrix.one_mul]; exact matrix_linear_exists_lem_1506 e a (matrix_linear_eq_zero_lem_806 u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, matrix_linear_eq_zero_lem_1064 m u, add_zero]), Matrix.one_mul, d1 _ (matrix_linear_mem_lem_804 e f.1).2.1, matrixDef_792]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = matrixMatrixDef_14 A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := derivDef_8 e h₀ h
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 e a (matrix_linear_exists_lem_1506 e a) h₀ h
  have my := (matrix_linear_mem_lem_804 e h').2.1
  have h_measurable_hyp := (matrix_linear_mem_lem_804 e f.1).2.1
  have mvpolyPolyMvpolyDef_202 : mvpoly_poly_eq_lem_10 (e.σ (matrixMatrixDef_14 A *ᵥ μ')).2 = δ *ᵥ mvpoly_poly_eq_lem_10 (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := det_norm_eq_lem_8 l1 (τ := OptimalSubvarieties.tau_2 (e.σ (matrixMatrixDef_14 A *ᵥ μ')).1) (τ' := OptimalSubvarieties.tau_2 (e.σ μ').1) (matrix_linear_mem_lem_804 e f.1).1.2 (matrix_linear_mem_lem_804 e h').1.2 g1 (coreArithmeticDef_2204 _ h')
  erw [key _ F f (matrixMatrixDef_14 A) δ δ' (matrixMatrixDef_14 γ) ha i hδ (fun x u => g2 x (matrix_linear_eq_zero_lem_806 u).1 ▸ matrix_linear_exists_lem_1506 e a (matrix_linear_eq_zero_lem_1390 h₀ h (matrix_linear_eq_zero_lem_806 u).1)) fun _ => S.complex_analytic_mem_lem_166 h.2.2.1]
  generalize (e.σ (matrixMatrixDef_14 A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ h_measurable_hyp).2.2.2.2.2 (δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 :) ⟨h_measurable_hyp, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2) = I • (δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2)
    rw [← matrix_eq_lem_400, mvpolyPolyMvpolyDef_202, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, matrix_eq_lem_400, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ (e.σ μ').2 = AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * AbelianHeightsNs16.matrix_norm_sum_eq_lem B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : CombinatoricsGraphNs1064.matrixMatrixDef_4 B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * CombinatoricsGraphNs1064.matrixMatrixDef_4 B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ h_measurable_hyp).2.2.2.1]
    conv_lhs => rw [← hδ.matrix_linear_mem_lem_2370 i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, detDef_12, detDef_12, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end MixedShimuraBounds.ArtinGaloisNs78
