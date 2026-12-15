import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.SchemesCurves.TSchemesCurvesExists
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.CoreArithmeticNs3134
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 Matrix Module

def mkPlacedTensor {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem core_arithmetic_eq_lem_19170 (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : mkPlacedTensor (c • x) (d • y) = (c * d) • mkPlacedTensor x y := by
  funext p
  simp only [mkPlacedTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem core_arithmetic_eq_lem_23908 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : mkPlacedTensor (c • x) y = c • mkPlacedTensor x y := by
  funext p
  simp only [mkPlacedTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem core_arithmetic_ne_zero_lem_286 (c : ℂ) (x : I → ℂ) (y : J → ℂ) : mkPlacedTensor x (c • y) = c • mkPlacedTensor x y := by
  funext p
  simp only [mkPlacedTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem core_arithmetic_ne_zero_lem_66 {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : mkPlacedTensor x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem combinatorics_graph_ne_zero_lem_220 {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : sum_iff_lem_44 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem diff_eq_lem_68 (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : mkPlacedTensor (e ∘ a) (e ∘ b) = e ∘ sum_iff_lem_44 a b := by
  funext p
  simp only [mkPlacedTensor, sum_iff_lem_44, Function.comp_apply, map_mul]

theorem diff_eq_lem_118 [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => mkPlacedTensor (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem core_arithmetic_eq_lem_9422 (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem matrix_eq_lem_2288 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : coreArithmeticDef_20 H (z + w) l = coreArithmeticDef_20 H z l + coreArithmeticDef_20 H w l := by
  simp only [coreArithmeticDef_20, Matrix.mulVec_add, dotProduct_add]

theorem matrix_eq_lem_1888 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : coreArithmeticDef_20 H (z - w) l = coreArithmeticDef_20 H z l - coreArithmeticDef_20 H w l := by
  simp only [coreArithmeticDef_20, Matrix.mulVec_sub, dotProduct_sub]

theorem matrix_eq_lem_224 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : coreArithmeticDef_20 H (-z) l = -coreArithmeticDef_20 H z l := by
  simp only [coreArithmeticDef_20, Matrix.mulVec_neg, dotProduct_neg]

theorem core_arithmetic_eq_of_matrix_lem_590 (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : coreArithmeticDef_20 H z (-l) = -coreArithmeticDef_20 H z l := by
  simp only [coreArithmeticDef_20, star_neg, neg_dotProduct]

theorem schemesCurvesDef_318 {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : WittSubspaceNs580 (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => mkPlacedTensor (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => mkPlacedTensor (X p.1) (X p.2) :=
    diff_eq_lem_118 (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, CoreArithmeticNs1168.K.analytic_prop_of_diff_on_diff_lem_2 isOpen_univ hd.differentiableOn,
    fun p _ => core_arithmetic_ne_zero_lem_66 (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.matrix_linear_exists_lem_198
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show mkPlacedTensor (X p.1) (X p.2) = (c * d) • mkPlacedTensor (X z) (X w)
    rw [e1, e2, core_arithmetic_eq_lem_19170]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have polynomial_rings_le_lem_1128 := a3.unique (a1.mul a2)
      have polynomial_rings_le_lem_1056 : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => mkPlacedTensor (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun polynomial_rings_le_lem_1128 t
      rw [← polynomial_rings_le_lem_1056, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.core_arithmetic_eq_lem_19028 p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.core_arithmetic_eq_lem_19028 p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem core_arithmetic_eq_lem_4634 (h : MatrixLinearNs948 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    mkPlacedTensor (ϑ (z + l + w)) (ϑ (z + l - w)) = c • mkPlacedTensor (ϑ (z + w)) (ϑ (z - w)) ∧ mkPlacedTensor (ϑ (z + l)) (ϑ (z + l)) = c • mkPlacedTensor (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.convex_measure_exists_lem_240 l hl
  refine ⟨_, ?_, by rw [e, core_arithmetic_eq_lem_19170]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, core_arithmetic_eq_lem_19170]
  congr 1
  refine core_arithmetic_eq_lem_9422 _ _ _ _ _ _ ?_
  rw [matrix_eq_lem_2288, matrix_eq_lem_1888]
  ring

theorem core_arithmetic_eq_lem_23608 (h : MatrixLinearNs948 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    mkPlacedTensor (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • mkPlacedTensor (ϑ (z + w)) (ϑ (z - w)) ∧
      mkPlacedTensor (ϑ (w + l)) (ϑ (-(w + l))) = c • mkPlacedTensor (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.convex_measure_exists_lem_240 l hl
  obtain ⟨χ', -, e'⟩ := h.convex_measure_exists_lem_240 (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', core_arithmetic_eq_lem_19170]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', core_arithmetic_eq_lem_19170]
  congr 1
  refine core_arithmetic_eq_lem_9422 _ _ _ _ _ _ ?_
  simp only [matrix_eq_lem_2288, matrix_eq_lem_1888, matrix_eq_lem_224, core_arithmetic_eq_of_matrix_lem_590]
  ring

theorem core_arithmetic_eq_lem_12402 (h : MatrixLinearNs948 Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    mkPlacedTensor (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • mkPlacedTensor (ϑ (z + w)) (ϑ (z - w)) ∧
      mkPlacedTensor (mkPlacedTensor (ϑ (z + l)) (ϑ (z + l))) (mkPlacedTensor (ϑ (w + m)) (ϑ (-(w + m)))) = c • mkPlacedTensor (mkPlacedTensor (ϑ z) (ϑ z)) (mkPlacedTensor (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := core_arithmetic_eq_lem_4634 h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := core_arithmetic_eq_lem_23608 h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, core_arithmetic_eq_lem_19170]⟩

end CanonicalHeights.P.CoreArithmeticNs3134

open CanonicalHeights.P.CoreArithmeticNs3134 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_14012 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (core_arithmetic_eq_lem_23704 : CanonicalHeights.AbsStruct78) (cmp : CanonicalHeights.IsMatrixLinearEqPred1446) : CanonicalHeights.IsAbsExistsPred30 := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_15176⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.matrix_linear_iff_of_submodule_lem_24
  obtain ⟨r, hr⟩ := SchemesCurvesNs286.T.schemes_curves_exists_lem_94 hb.polynomial_rings_ne_zero_of_matrix_abs_lem
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => mkPlacedTensor (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => mkPlacedTensor (mkPlacedTensor (ϑ p.1) (ϑ p.1)) (mkPlacedTensor (ϑ p.2) (ϑ (-p.2))))
    (fun p => mkPlacedTensor (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (diff_eq_lem_118 (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (diff_eq_lem_118 (diff_eq_lem_118 (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (diff_eq_lem_118 (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨core_arithmetic_ne_zero_lem_66 (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _), core_arithmetic_ne_zero_lem_66 (core_arithmetic_ne_zero_lem_66 (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _)) (core_arithmetic_ne_zero_lem_66 (coeff_ne_zero_of_val_lem _) (coeff_ne_zero_of_val_lem _))⟩) (schemesCurvesDef_318 hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := core_arithmetic_eq_lem_12402 hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show mkPlacedTensor (X z) (X w) = (c1 * c2) • mkPlacedTensor (X (z + l)) (X (w + m))
      rw [← core_arithmetic_eq_lem_19170, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.combinatorics_graph_eq_lem_462 a
    obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 z a hz
    refine coeff_ne_zero_of_val_lem z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(CanonicalHeights.ht ∘ y) (a + b) + (CanonicalHeights.ht ∘ y) (a - b) - 2 * (CanonicalHeights.ht ∘ y) a - (CanonicalHeights.ht ∘ y) b -
      (CanonicalHeights.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.combinatorics_graph_eq_lem_462 a
    obtain ⟨w, hw⟩ := hb.combinatorics_graph_eq_lem_462 b
    obtain ⟨c1, e1⟩ := core_arithmetic_eq_lem_15176 (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := core_arithmetic_eq_lem_15176 (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_eq_lem_9940⟩ := core_arithmetic_eq_lem_15176 z a hz
    obtain ⟨combinatoricsGraphDef_634, matrix_linear_eq_lem_662⟩ := core_arithmetic_eq_lem_15176 w b hw
    obtain ⟨combinatoricsGraphDef_290, matrix_linear_eq_lem_8308⟩ := core_arithmetic_eq_lem_15176 (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (CanonicalHeights.sum_iff_lem_44 (y (a + b)) (y (a - b))) (CanonicalHeights.sum_iff_lem_44 (CanonicalHeights.sum_iff_lem_44 (y a) (y a)) (CanonicalHeights.sum_iff_lem_44 (y b) (y (-b))))
      (c1 * c2) (matrix_linear_eq_lem_12938 * matrix_linear_eq_lem_12938 * (combinatoricsGraphDef_634 * combinatoricsGraphDef_290)) (by
        show mkPlacedTensor (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, core_arithmetic_eq_lem_19170, diff_eq_lem_68]) (by
        show mkPlacedTensor (mkPlacedTensor (ϑ z) (ϑ z)) (mkPlacedTensor (ϑ w) (ϑ (-w))) = _
        rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_19170, core_arithmetic_eq_lem_19170, core_arithmetic_eq_lem_19170, diff_eq_lem_68, diff_eq_lem_68, diff_eq_lem_68])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (combinatorics_graph_ne_zero_lem_220 (hy _) (hy _)) (combinatorics_graph_ne_zero_lem_220 (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := core_arithmetic_eq_lem_23704 G (CanonicalHeights.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
