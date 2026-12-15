import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

private theorem matrix_exists_lem_86 {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : CoreArithmeticEvalNs φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have core_arithmetic_eq_lem_15176 : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [core_arithmetic_eq_lem_15176]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem sum_eq_of_matrix_lem_236 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : IsCoreArithmeticPropPred62 φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [sum_eq_lem_32, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem witt_subspace_prop_of_matrix_prime_lem_2 {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittSubspaceNs46 p)) (N : Matrix 𝒜 𝒜' (WittSubspaceNs46 p)) (h : IsFrame (M * N)) : IsFrame M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem witt_subspace_eq_of_matrix_lem {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have mvpoly_poly_coeff_eq_lem_106 := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at mvpoly_poly_coeff_eq_lem_106
  rw [← mvpoly_poly_coeff_eq_lem_106, h]
  simp

private def zmodMatrixDef (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surj_prop_of_matrix_lem_2 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (zmodMatrixDef q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, witt_subspace_eq_of_matrix_lem h, Matrix.one_mulVec]

private theorem zmod_eq_of_matrix_lem_18 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    zmodMatrixDef q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [zmodMatrixDef, Matrix.mulVec, dotProduct]

private theorem sum_zmod_eq_of_matrix_lem_2 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : zmodMatrixDef q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [zmodMatrixDef, Matrix.mulVec, dotProduct]

private theorem matrix_eq_lem_1898 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.CoreArithmeticNs16} {w' : σ → 𝒜' → A.CoreArithmeticNs16} (h : IsCoreArithmeticPropPred62 φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittSubspaceNs46 P.1) := by
  ext α l'
  simp [Matrix.mul_apply, sum_eq_of_matrix_lem_236 h hL α l', map_sum]

theorem witt_subspace_eq_lem_726 : IsCoreArithmeticEqPred912 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_54046, -, -, -, -, -, -, zmodZmodDef_144, h_step_hyp_61964, h_step_hyp_46282, -, -, h_step_hyp_22036,
    h_step_hyp_38768, -, h_step_hyp_34918, -, -, -, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have h_step_hyp_26672 : ∀ (g : SchemesCurvesNs400) (x : A.M.F), A.primeDef_126 P (g • x) = g • A.primeDef_126 P x :=
    fun g x => ConvexMeasureReductionNs.convex_measure_eq_lem_7158 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (h_step_hyp_34918 _ Z E p' p hE hp')
    have h2 : dist (A.primeDef_126 P y') (A.primeDef_126 P y) ≤ dist y' y := by
      simpa using (ConvexMeasureReductionNs.convex_measure_le_lem_2554 P).dist_le_mul y' y
    linarith [dist_triangle (A.primeDef_126 P y') (A.primeDef_126 P y) (S.IsConvexMeasureExistsPred2 w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.primeDef_126 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.primeDef_126 P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_6320, hc.IsAbsExistsPred204.smul _ _ _ _ hE.1 hF, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.primeDef_126 P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.primeDef_126 P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.primeDef_126 P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.IsAbsExistsPred204.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := convex_measure_eq_lem_7224 (A.primeDef_126 P y) (A.primeDef_126 P y') u v
    linarith [dist_triangle (A.primeDef_126 P (y ⊞₂ y')) (A.primeDef_126 P y ⊞₂ A.primeDef_126 P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' IsConvexMeasureExistsPred82 hoff analyticMatrixDef
    obtain ⟨L, R, h_le_hyp_10214, hL⟩ := matrix_exists_lem_86 analyticMatrixDef.1
    have hW := matrix_eq_lem_1898 P analyticMatrixDef hL
    have hF' : ConvexMeasureNs2250 P w' := by
      refine witt_subspace_prop_of_matrix_prime_lem_2 _ (R.map (Int.cast : ℤ → WittSubspaceNs46 P.1)) ?_
      rw [hW, Matrix.mul_assoc, witt_subspace_eq_of_matrix_lem h_le_hyp_10214, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' h_exp_le_hyp_114 => ?_⟩
    have hq : ∀ ω, zmodMatrixDef _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (matrix_linear_exists_lem_20 φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zmod_eq_of_matrix_lem_18]
      ext β
      simp [matrix_linear_exists_lem_20, hL]
    have h1 := h_step_hyp_46282 _ Z' E' (p - p') (matrix_linear_exists_lem_20 φ Z') (zmodMatrixDef _ L) h_exp_le_hyp_114 (surj_prop_of_matrix_lem_2 _ h_le_hyp_10214) hq
    have h2 := zmodZmodDef_144 _ _ _ _ _ _ h1 (h_step_hyp_38768 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := h_step_hyp_61964 _ _ _ _ h2 (fun α => (IsConvexMeasureExistsPred82 α).convex_measure_eq_lem_1760 g) g⁻¹
    have h_step_hyp_33202 : convexMeasureDef_90 g⁻¹ (convexMeasureDef_90 g Z) = Z := by
      rw [← h_step_hyp_54046, inv_mul_cancel]
      rfl
    rw [h_step_hyp_33202] at h3
    have h4 : dist (A.primeDef_126 P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => zmodMatrixDef _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact sum_zmod_eq_of_matrix_lem_2 _ L _ α
    have h_step_hyp_16948 : (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 g (MatrixLinearNs370.convex_measure_eq_lem_1760 g⁻¹
        (fun ω => zmodMatrixDef ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => zmodMatrixDef _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => zmodMatrixDef ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : MatrixLinearNs370.MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [sum_zmod_eq_of_matrix_lem_2] using h1.1
    change dist (A.primeDef_126 P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.IsAbsExistsPred204.pull E' L _ a h_exp_le_hyp_114.1 hU hF, ← hΦ, ← h_step_hyp_16948, ← hc.IsAbsExistsPred204.zmod_eq_lem_226 _ _ a g h3.1 hF,
      h_step_hyp_26672, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' IsConvexMeasureExistsPred82 ⟨E₀, h_step_hyp_40588⟩ hoff analyticMatrixDef hs
    obtain ⟨L, R, h_le_hyp_10214, hL⟩ := matrix_exists_lem_86 analyticMatrixDef.1
    have hW := matrix_eq_lem_1898 P analyticMatrixDef hL
    have hF' : ConvexMeasureNs2250 P w' := witt_subspace_prop_of_matrix_prime_lem_2 _ (L.map (Int.cast : ℤ → WittSubspaceNs46 P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' h_exp_le_hyp_114 => ?_⟩
    have hq : ∀ ω, zmodMatrixDef _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (matrix_linear_exists_lem_20 φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zmod_eq_of_matrix_lem_18]
      ext β
      simp [matrix_linear_exists_lem_20, hL]
    have h1 := h_step_hyp_46282 _ Z E₀ p (matrix_linear_exists_lem_20 φ Z) (zmodMatrixDef _ L) h_step_hyp_40588 (surj_prop_of_matrix_lem_2 _ h_le_hyp_10214) hq
    have h2 := h_step_hyp_61964 _ _ _ _ h1 (fun β => (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp fun v => φ v β) g
    have h3 := zmodZmodDef_144 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => zmodMatrixDef _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact sum_zmod_eq_of_matrix_lem_2 _ L _ α
    have hU : MatrixLinearNs370.MatrixLinearNs1134 fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [sum_zmod_eq_of_matrix_lem_2] using h1.1
    have h_eq_hyp_6100 : dist (A.primeDef_126 P (g • y))
        (S.ξ P.1 (fun α => MatrixLinearNs370.convex_measure_eq_lem_1760 g fun ω => zmodMatrixDef _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.IsAbsExistsPred204.zmod_eq_lem_226 _ _ a g h1.1 hF', hΦ, hc.IsAbsExistsPred204.pull E₀ L _ a h_step_hyp_40588.1 hU hF', ← hW, h_step_hyp_26672,
        _root_.dist_smul]
      exact hR E₀ h_step_hyp_40588
    have absDef_164 := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 h_exp_le_hyp_114.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg h_exp_le_hyp_114.2
    have diff_on_diff_exists_lem_8 : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.artinGaloisDef_1300 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(MatrixLinearNs370.H fun ω =>
        MatrixLinearNs370.convex_measure_eq_lem_1760 g (fun ω => zmodMatrixDef _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.artinGaloisDef_1300)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := h_step_hyp_22036 _ Z' _ E' (p + p') p'' h3 h_exp_le_hyp_114 hs α
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have h_mem_hyp_2252 := absDef_164.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.primeDef_126 P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h_eq_hyp_6100 h_mem_hyp_2252
      _ = _ := by
        rw [CoreArithmeticNs106.coreArithmeticDef_620]
        ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
