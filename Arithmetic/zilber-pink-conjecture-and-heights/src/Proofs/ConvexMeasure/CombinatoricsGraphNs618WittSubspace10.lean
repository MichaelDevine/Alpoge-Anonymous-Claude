module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618CoreArithmetic824

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 MatrixLinearNs370.ConvexMeasureNs878
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l η' l' : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {u Φ : W.M.F}
include h hG
theorem MatrixLinearNs2860.wittSubspaceDef_10 (hΦ : MatrixLinearNs2860 O η' l' u Φ) : Φ ⊞₂ PolynomialRingsNs1156 η' l' • G.up (j + 1) (zmodDef_278 p j 2) =
    rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2) • Φ ⊞₂ PolynomialRingsNs1156 η' l' • G.up (j + 1) (zmodDef_278 p j 1) := by
  have K := (closed_eq_lem_12 h hG (1 : MatrixLinearNs806 p j)).1
  have mem := matrix_linear_mem_lem_408 h hG O 1
  have coreArithmeticDef_1832 := fun a => K.smul (PolynomialRingsNs1156 η' l') _ (mem a)
  have core_arithmetic_eq_lem_6734 := fun {x y : W.M.F} (hx : x ∈ IsAbsExistsPred384 G 1) (hy : y ∈ IsAbsExistsPred384 G 1) => matrix_linear_eq_lem_7658 h hG O.T hx hy
  have e₀ : matrix_linear_exists_lem (matrixLinearDef_956 p j 1 2) 0 = convexMeasureDef_40 0 := matrix_linear_exists_lem_1338 1 2 0
  have e₁ : matrix_linear_exists_lem (matrixLinearDef_956 p j 1 2) 1 = convexMeasureDef_40 2 := matrix_linear_exists_lem_1338 1 2 1
  obtain ⟨hm, hgr, -⟩ := hΦ.move h hG (matrixLinearDef_956 p j 1 2)
  have hm' := MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (g' := 1) e₀ e₁) hm)
  have h_step_hyp_48670 := MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250
  have h_step_hyp_8276 := fun a => O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η' l') _ (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 a))
  have matrix_linear_eventually_lem_148 := fun a b =>
    O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η' l') _ (zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 a) (matrix_linear_ne_zero_lem_162 b))
  obtain ⟨u₀, -, ind⟩ := convex_measure_iff_lem_102.1
    (matrix_linear_ne_lem_4.comp (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodDef_278 p j 0) (coreArithmeticDef_2466 p j 1 2)))
  have f := fun a => (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2302 a).deriv_norm_eventually_lem
  have artinGaloisDef_132 := fun {y y'} (hy : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 1 2) y) (hy' : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 1 2) y') =>
    (convex_measure_eq_lem_3186 ind ((convex_measure_ne_lem_26 h hG).coreArithmeticDef_824 _ u₀) (f 0) hy hy').2
  have f₁ := (f 1).mono (convex_measure_eq_lem_7102 _ (zmodDef_278 p j 2))
  have f₂ := (f 2).mono (inj_eq_lem_156 (zmodDef_278 p j 1) _)
  have det_eq_lem_342 : ∀ a b c, (O.G' (convexMeasureDef_40 a) ⊞₂ O.G' (convexMeasureDef_40 b)) ⊞₂ O.G' (convexMeasureDef_40 c) =
      O.matrixLinearDef_1292 ((G.up (j + 1) (zmodDef_278 p j a) ⊞₂ G.up (j + 1) (zmodDef_278 p j b)) ⊞₂ G.up (j + 1) (zmodDef_278 p j c)) :=
    fun a b c => ((core_arithmetic_eq_lem_6734 (K.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (core_arithmetic_eq_lem_6734 (mem a) (mem b)).2.1)).symm
  refine dist_eq_zero.1 ((core_arithmetic_eq_lem_6734 (K.box _ h_step_hyp_48670 _ (coreArithmeticDef_1832 2)) (K.box _ hm' _ (coreArithmeticDef_1832 1))).1.symm.trans ?_)
  rw [(core_arithmetic_eq_lem_6734 h_step_hyp_48670 (coreArithmeticDef_1832 2)).2.1, (core_arithmetic_eq_lem_6734 hm' (coreArithmeticDef_1832 1)).2.1, O.T.convex_measure_mem_lem_444, O.T.convex_measure_mem_lem_444, dist_eq_zero]
  change O.matrixLinearDef_1292 _ ⊞₂ _ • O.G' (convexMeasureDef_40 2) = O.matrixLinearDef_1292 _ ⊞₂ _ • O.G' (convexMeasureDef_40 1)
  rw [hΦ.matrixLinearDef_1292, hgr, e₀, e₁, convexMeasureDef_500, convexMeasureDef_500, matrix_linear_eq_lem_5156 (integral_eq_lem_66 η' l') (matrix_linear_eventually_lem_148 0 1) (h_step_hyp_8276 2) (matrix_linear_ne_zero_lem_162 0),
    matrix_linear_eq_lem_5156 (integral_eq_lem_66 η' l') (matrix_linear_eventually_lem_148 0 2) (h_step_hyp_8276 1) (matrix_linear_ne_zero_lem_162 0), ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, det_eq_lem_342, det_eq_lem_342,
    ← artinGaloisDef_132 f₁ f₂, ← artinGaloisDef_132 f₂ f₁, convex_measure_eq_lem_5090 (G.up _ (zmodDef_278 p j 1))]
theorem MatrixLinearNs2860.split (hΦ : MatrixLinearNs2860 O η' l' u Φ) :
    Φ = PolynomialRingsNs1156 η' l' • G.up (j + 1) (zmodDef_278 p j 1) ⊞₂ absDef_484 (zmodDef_278 p j 0) Φ := by
  have h_le_hyp_672 := core_arithmetic_eq_lem_6528 (convex_measure_ne_lem_26 h hG) (PolynomialRingsNs1156 η' l')
  have hfix := hΦ.polynomial_rings_exists_lem h hG
  have σ₀ : convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2)) (zmodDef_278 p j 0) = zmodDef_278 p j 0 :=
    (matrix_linear_eq_lem_8320 _ _).trans (congrArg artinGaloisDef_1418 (matrix_linear_exists_lem_1338 1 2 0))
  have σ₁ : convex_measure_eq_lem_1760 (rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2)) (zmodDef_278 p j 1) = zmodDef_278 p j 2 :=
    (matrix_linear_eq_lem_8320 _ _).trans (congrArg artinGaloisDef_1418 (matrix_linear_exists_lem_1338 1 2 1))
  have h_val_hyp_268 : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 2) (rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2) • Φ) := by
    rw [coreArithmeticDef_2466, ← σ₀, ← σ₁]
    exact hfix.smul _
  have f₀ : ConvexMeasureConeNs2 (zmodDef_278 p j 0) (absDef_484 (zmodDef_278 p j 0) Φ) := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1
  have keep := convex_measure_eq_lem_4778 (rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2)) (zmodDef_278 p j 0) Φ
  rw [σ₀, f₀ _ σ₀] at keep
  have e := congrArg (absDef_484 (coreArithmeticDef_2466 p j 0 1)) (hΦ.wittSubspaceDef_10 h hG)
  rwa [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (_ • Φ),
    convex_measure_eq_lem_982 (convex_measure_iff_lem_102.1 matrix_linear_ne_lem_4).2.2.symm (fun _ _ e => e)
      (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_2302 2).deriv_norm_eventually_lem) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2302 2).deriv_norm_eventually_lem) hfix, absDef_484,
    convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) hfix,
    convex_measure_eq_lem_4194 (Z := coreArithmeticDef_2466 p j 0 1) (Z' := coreArithmeticDef_2466 p j 1 0) (convex_measure_exists_lem_434 _ Prod.swap)
      (convex_measure_exists_lem_434 _ Prod.swap),
    convex_measure_eq_lem_5218 (convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_2584 matrix_linear_ne_lem_4)).2.2 (convex_measure_eq_lem_7102 _ _)
      (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem) h_val_hyp_268, ← keep] at e
theorem MatrixLinearNs2860.lift (hΦ : MatrixLinearNs2860 O η' l' u Φ) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') {a a' : ℝ → ℝ≥0}
    (hu : CoreArithmeticNs2430 O (primeCardDef p l') a a' u) :
    O.Lift (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') (IsConvexMeasureIffPred24 (zmodDef_278 p j 0) (absDef_484 (zmodDef_278 p j 0) Φ)) := by
  have hψ := integral_eq_lem_66 (p := p) η' l'
  have h_le_hyp_672 := core_arithmetic_eq_lem_6528 (convex_measure_ne_lem_26 h hG) (PolynomialRingsNs1156 η' l')
  have split := hΦ.split h hG
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  have f₀ : ConvexMeasureConeNs2 (zmodDef_278 p j 0) (absDef_484 (zmodDef_278 p j 0) Φ) := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1
  obtain ⟨eqv, h_step_hyp_47002⟩ := convex_measure_eq_lem_4758 u₀ f₀
  set q₀ := absDef_484 (zmodDef_278 p j 0) Φ
  set q := IsConvexMeasureIffPred24 (zmodDef_278 p j 0) q₀
  have n₀ : ConvexMeasureConeNs14 q₀ := (convex_measure_iff_lem_368 _).2 (by
    rw [← (convex_measure_eq_lem_350 ind.symm (h_le_hyp_672.coreArithmeticDef_824 _ u₁) (h_le_hyp_672.eqv.polynomial_rings_exists_lem u₁) f₀).1, ← split]
    exact (convex_measure_iff_lem_368 _).1 hΦ.coreArithmeticDef_824)
  have convex_measure_eq_lem_1910 : ConvexMeasureStruct116 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 u₀ hL
    rw [← eqv g _ u₀, h_step_hyp_47002]
    exact n₀.g g⟩
  have abs_le_lem_984 := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0)
  have h_step_hyp_7414 : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (q L) (G.up (j + 1) L) = PolynomialRingsNs1156 η' l' * (j * absDef_16 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 u₀ hL
    rw [← eqv g _ u₀, ← (convex_measure_ne_lem_26 h hG).eqv g _ u₀, convex_measure_eq_lem_3466, h_step_hyp_47002,
      ← convex_measure_eq_lem_3396 ind.symm (h_le_hyp_672.coreArithmeticDef_824 _ u₁) (h_le_hyp_672.eqv.polynomial_rings_exists_lem u₁) f₀ ((convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₀), ← split]
    refine (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (matrix_linear_mem_lem_408 h hG O 1 0)).2.2.symm.trans ?_
    have matrix_linear_eq_lem_3368 := O.Z.matrix_linear_eq_lem_3368 hψ (matrix_linear_eventually_lem_150 0) (d := zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (by simp [zmod_eq_lem_800])
    have matrix_linear_eventually_lem_148 := O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η' l') _
      (zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1))
    change tensorLiouvilleDef_126 (O.matrixLinearDef_1292 Φ) (O.G' (convexMeasureDef_40 0)) = _
    rw [hΦ.matrixLinearDef_1292, convexMeasureDef_500, convex_measure_eq_lem_500, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (matrix_linear_prop_lem_772 hψ matrix_linear_eventually_lem_148 (by simp [zmod_eq_lem_800]))
        (matrix_linear_prop_lem_772 hψ abs_le_lem_984 (by simp [zmod_eq_lem_800])), (abs_le_lem_984.convex_measure_ne_zero_lem_166 hψ).1 _ (matrix_linear_ne_zero_lem_162 0), convex_measure_eq_lem_5064,
      convex_measure_eq_lem_5090, convex_measure_eq_lem_2582, convex_measure_eq_lem_6682, zmod_eq_zero_lem_18 h hG u₀,
      show tensorLiouvilleDef_126 (O.G' (convexMeasureDef_40 0)) (O.G' (convexMeasureDef_40 1)) = _ from
        (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_408 h hG O 1 0) (matrix_linear_mem_lem_408 h hG O 1 1)).2.2]
    simp [show tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 0))) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 1))) = 0 from
      convex_measure_eq_zero_of_zmod_lem_48 h hG (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem]
  have le : Le q fun E => PolynomialRingsNs1156 η' l' • IsMvpolyPolyIdealEqZeroPred12 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, tensorLiouvilleDef_56, i₂⟩ := convex_measure_iff_lem_102.1 (matrix_linear_ne_lem_4 (p := p) (j := j))
    have plus := ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (Z := mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (zmodDef_278 p j 2))
        ((closed_abs_eq_lem_2 _).1.box _
          (((closed_abs_eq_lem_2 _).1.smul (primeCardDef p l') _ (convex_measure_eq_lem_6708 tensorLiouvilleDef_56.1)).mono (inj_eq_lem_156 _ _)) _
          (hu.fix.mono (convex_measure_eq_lem_7102 _ _))) matrix_linear_ne_lem_4.1
    have e := convex_measure_eq_lem_7094 τ plus (matrixLinearDef_20 η' l')
    rw [fixed, convex_measure_eq_lem_570 tensorLiouvilleDef_56 i₂.symm hu.fix (prime_eq_lem_186 h' ▸ le_add_self), prime_eq_lem_186 h',
      add_tsub_cancel_right, hΦ.cut (hΦ.polynomial_rings_exists_lem h hG), split, ← h_step_hyp_47002, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm,
      smul_comm τ, convex_measure_eq_lem_5350 τ tensorLiouvilleDef_56.1, eqv τ _ u₀, (convex_measure_ne_lem_26 h hG).eqv τ _ u₁, t₀, t₁, t₂, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_5090 (_ • IsMvpolyPolyIdealEqZeroPred12 W _)] at e
    have u₃ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodDef_278 p j 1) fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) (zmodDef_278 p j 2)) :=
      convex_measure_prop_of_bij_lem_18 matrix_linear_ne_lem_4 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
          ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have cont_eq_zero_lem := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 u₃).1).2.1
    have sh := matrix_linear_eq_lem_2750 h_le_hyp_672.eqv ((hG.zmod_lt_lem_36 h j.le_succ).2.2.1.smul (PolynomialRingsNs1156 η' l')) u₃
      (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ cont_eq_zero_lem) (eqv.polynomial_rings_exists_lem cont_eq_zero_lem)
    obtain ⟨-, h_step_hyp_31604, i₁⟩ := convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_2584 (matrix_linear_ne_lem_4 (p := p) (j := j)))
    have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 2) (PolynomialRingsNs1156 η' l' • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2)) :=
      ((closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 tensorLiouvilleDef_56.1)).mono (inj_eq_lem_156 _ _)
    have matrixMatrixDef_222 := (eqv.polynomial_rings_exists_lem u₀).mono (convex_measure_eq_lem_7102 _ (zmodDef_278 p j 2))
    have h_step_hyp_29608 := (eqv.polynomial_rings_exists_lem cont_eq_zero_lem).mono (convex_measure_exists_lem_434 (coreArithmeticDef_2466 p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
      convex_measure_eq_lem_3186 i₁ (y := y) (y' := y') (h_le_hyp_672.coreArithmeticDef_824 _ u₁) (h_le_hyp_672.eqv.polynomial_rings_exists_lem u₁) hy hy'
    have base : (q fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) ⊞₂ PolynomialRingsNs1156 η' l' • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) =
        q (zmodDef_278 p j 0) ⊞₂ PolynomialRingsNs1156 η' l' • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) := by
      rw [← dist_eq_zero,
        ← (cancel ((closed_abs_eq_lem_2 _).1.box _ h_step_hyp_29608 _ IsArtinGaloisExistsPred252) ((closed_abs_eq_lem_2 _).1.box _ matrixMatrixDef_222 _ IsArtinGaloisExistsPred252)).1,
        (cancel h_step_hyp_29608 IsArtinGaloisExistsPred252).2, (cancel matrixMatrixDef_222 IsArtinGaloisExistsPred252).2, ← e, dist_eq_zero, convex_measure_eq_lem_5090 _ (q _), convex_measure_eq_lem_5090 _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 h_step_hyp_31604 hE
    obtain rfl : convex_measure_eq_lem_1760 g (zmodDef_278 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : convex_measure_eq_lem_1760 g (zmodDef_278 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [convex_measure_eq_lem_3814] at this
    rwa [eqv g _ cont_eq_zero_lem, eqv g _ u₀, smul_comm, convex_measure_eq_lem_5350 g tensorLiouvilleDef_56.1] at this
  refine ⟨hψ, convex_measure_eq_lem_1910, le, h_step_hyp_7414, ?_, fun L hL => ?_⟩
  · have mvpolyPolyMvpolyDef_106 : q₀ ∈ IsAbsExistsPred384 G 1 := h_step_hyp_47002 ▸ matrix_linear_mem_lem_1918 (matrix_linear_prop_lem_2054 h hG 1 0 eqv le h_step_hyp_7414)
    have mG := (closed_eq_lem_12 h hG (1 : MatrixLinearNs806 p j)).1.smul (PolynomialRingsNs1156 η' l') _ (matrix_linear_mem_lem_408 h hG O 1 1)
    have e : O.matrixLinearDef_1292 Φ = PolynomialRingsNs1156 η' l' • O.G' (convexMeasureDef_40 1) ⊞₂ O.matrixLinearDef_1292 q₀ := by
      rw [← O.T.convex_measure_mem_lem_444, split]
      exact (matrix_linear_eq_lem_7658 h hG O.T mG mvpolyPolyMvpolyDef_106).2.1
    obtain ⟨matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := O.matrix_linear_eq_zero_lem_436 h hG 1 1
    have off : ∀ {y : W.M.F}, ConvexMeasureConeNs2 (zmodDef_278 p j 0) y → (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) 1).MatrixLinearNs2764 W y := fun hy => by
      rw [convexMeasureDef_594, map_one]
      exact convex_measure_iff_lem_262.2 (((convex_measure_eq_lem_2302 0).convex_measure_prop_lem_1182 hy).IsTensorLiouvilleLtPred (by simp [prime_iff_lem_12]))
    have par := fun {y} hy => (convex_measure_eq_lem_526 (x := y) matrix_linear_eq_lem_3368 hy).abs_eq_lem_10 (PolynomialRingsNs1156 η' l')
    have k₀ := (abs_prop_lem_42 matrix_linear_eq_lem_3368).smul (PolynomialRingsNs1156 η' l') _ (polynomial_rings_prop_lem_2038 _ (off ((convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₀))).1
    have k₁ := (O.matrix_linear_eq_zero_lem_1682 h hG hψ 1 1 (matrix_linear_ne_zero_lem_162 (j := j) 0)).1
    have h_step_hyp_8276 := fun a => O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η' l') _ (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 a))
    rw [hΦ.matrixLinearDef_1292, convexMeasureDef_500, convex_measure_eq_lem_5054, ← matrix_linear_eq_lem_5156 hψ (h_step_hyp_8276 0) (h_step_hyp_8276 1) (matrix_linear_ne_zero_lem_162 0),
      convex_measure_eq_lem_5090 _ (O.matrixLinearDef_1292 q₀)] at e
    rw [h_step_hyp_47002, ← zmod_eq_lem_800 (j := j), ← dist_eq_zero, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 (PolynomialRingsNs1156 η' l'))
      (par (polynomial_rings_prop_lem_2038 _ (off f₀)).1) (par ((abs_prop_lem_42 matrix_linear_eq_lem_3368).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 u₀ hL
    have p₁ := convex_measure_eq_lem_2480 (D := D) (j := j + 1)
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') hψ)
    have p₂ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') (ConvexMeasureNs1140.const (p := p) 0)
    rw [← eqv g _ u₀, ← zmod_eq_lem_108 _ g _ u₀, matrix_linear_le_lem_12, ← p₁.eqv g _ u₀, h_step_hyp_47002]
    refine ConvexMeasureNs878.convex_measure_eq_lem_4234 g
      (le_antisymm (le_trans (convex_measure_le_lem_248 fun t => ?_) hΦ.sum_ne_zero_of_abs_lem.le) (convex_measure_le_lem_3508 _ _ _))
    have hp : 3 ≤ p := by linarith [h.val_fld_5902]
    have x₀ := (closed_abs_eq_lem_2 _).1.smul t _ (convex_measure_eq_of_zmod_lem_422 (W := W) u₀).2
    have x₁ := (closed_abs_eq_lem_2 _).1.smul t _ (convex_measure_eq_of_zmod_lem_422 (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, ConvexMeasureConeNs14 x → ConvexMeasureConeNs2 (zmodDef_278 p j 1) x → ConvexMeasureConeNs14 (x ⊞₂ t • matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 1)) →
        ConvexMeasureConeNs2 (zmodDef_278 p j 0) y →
          absDef_484 (zmodDef_278 p j 0) ((x ⊞₂ y) ⊞₂ t • convexMeasureDef_122 W j) = y ⊞₂ t • matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 0) :=
      fun IsCombinatoricsGraphLePred60 fx h_step_hyp_55462 polynomial_rings_eq_lem_7266 => by
        have h_eq_hyp_1952 := (closed_abs_eq_lem_2 _).1.box _ polynomial_rings_eq_lem_7266 _ x₀
        rw [convexMeasureDef_122, convex_measure_eq_lem_5090 (matrixDerivDef_4 W _ _), convex_measure_eq_lem_5054,
          (convex_measure_eq_lem_7626 ind.symm IsCombinatoricsGraphLePred60 ((convex_measure_eq_of_zmod_lem_422 u₁).1.smul t) h_step_hyp_55462 fx x₁ polynomial_rings_eq_lem_7266 x₀).2.2,
          convex_measure_eq_lem_982 ind.symm (fun _ _ e => e) h_step_hyp_55462 ((closed_abs_eq_lem_2 _).1.box _ fx _ x₁) h_eq_hyp_1952, absDef_484,
          convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) h_eq_hyp_1952]
    have prop_fld_1360 := ((O.convex_measure_prop_lem_1486 h hG).smul h hG (PolynomialRingsNs1156 η' l')).sum_ne_zero_of_abs_lem _ u₁
    rw [← pr (h_le_hyp_672.coreArithmeticDef_824 _ u₁) (h_le_hyp_672.eqv.polynomial_rings_exists_lem u₁)
        ((prop_fld_1360.zmodZmodDef_58 u₁ hp (convex_measure_eq_lem_7244 ((ConvexMeasureNs1140.const 0).smul _))).1 t) f₀,
      ← pr ((convex_measure_eq_lem_2480 p₂).coreArithmeticDef_824 _ u₁) ((convex_measure_eq_lem_2480 (D := D) p₂).eqv.polynomial_rings_exists_lem u₁)
        (((convex_measure_eq_zero_lem_328 _ _).zmodZmodDef_58 u₁ hp p₂).1 t) (p₁.eqv.polynomial_rings_exists_lem u₀), ← split,
      convex_measure_eq_lem_5090 (convexMeasureDef_818 D _ _ (zmodDef_278 p j 1))]
    exact ((convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 (zmodDef_278 p j 0)).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2)).dist_le_mul _ _).trans_eq
      (one_mul _)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
