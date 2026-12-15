module

public import Proofs.MatrixLinear.ConvexMeasureNs1594MatrixLinearEventually

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_le_lem_248 convex_measure_eq_lem_2582 convex_measure_eq_lem_3396)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (convex_measure_eq_lem_7594)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_570 convex_measure_eq_lem_7094 convex_measure_eq_lem_4778 convex_measure_iff_lem_368 convex_measure_eq_lem_982 convex_measure_eq_lem_4758)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

theorem convex_measure_eq_lem_6604 {Γ : Type} [Fintype Γ] {E E' : towerBound → Γ} (h : MatrixLinearNs1134 E) (h' : MatrixLinearNs1134 E') :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem convex_measure_eq_lem_4234 (g : convexMeasureDef_312) {Ξ x y : W.M.F} (h : MatrixLinearExpansionNs Ξ x y) : MatrixLinearExpansionNs (g • Ξ) (g • x) (g • y) := by
  unfold MatrixLinearExpansionNs convexMeasureDef_746 at h ⊢
  simpa only [← smul_comm g _ Ξ, ← convex_measure_eq_lem_3814, _root_.dist_smul] using h
variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {u Φ : W.M.F}
include h hG
theorem MatrixLinearNs2860.wittSubspaceDef_10 (hΦ : MatrixLinearNs2860 O u Φ) : Φ ⊞₂ PolynomialRingsNs1156 η l • G.up (j + 1) (zmodDef_278 p j 2) =
    rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2) • Φ ⊞₂ PolynomialRingsNs1156 η l • G.up (j + 1) (zmodDef_278 p j 1) := by
  have ub := (closed_eq_lem_12 h hG (1 : MatrixLinearNs806 p j)).1
  have U : ∀ i, G.up (j + 1) (zmodDef_278 p j i) ∈ IsAbsExistsPred384 G 1 := matrix_linear_mem_lem_408 h hG O 1
  have R := fun i => ub.smul (PolynomialRingsNs1156 η l) _ (U i)
  have mv := hΦ.move h hG (matrixLinearDef_956 p j 1 2)
  have s₀ : matrix_linear_exists_lem (matrixLinearDef_956 p j 1 2) 0 = convexMeasureDef_40 0 := matrix_linear_exists_lem_1338 1 2 0
  have s₁ : matrix_linear_exists_lem (matrixLinearDef_956 p j 1 2) 1 = convexMeasureDef_40 2 := matrix_linear_exists_lem_1338 1 2 1
  have sU := MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2302 i).deriv_norm_eventually_lem
  have c := fun {a b : W.M.F} (ha : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 1 2) a) (hb : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 1 2) b) =>
    (convex_measure_eq_lem_3186 ((convex_measure_eq_lem_2302 0).mvpoly_poly_val_le_lem (prime_disjoint_ne_lem_2 (by norm_num)) (by simp [IsPrimeIffPred4, prime_iff_lem_12]))
      ((convex_measure_ne_lem_26 h hG).coreArithmeticDef_824 _ (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem) (F 0) ha hb).2
  refine dist_eq_zero.1 ((matrix_linear_eq_lem_7658 h hG O.T (ub.box _ (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η l) _
    (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 (j := j) a))
  have matrix_linear_eventually_lem_148 := fun a b => O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η l) _
    (zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 (j := j) a) (matrix_linear_ne_zero_lem_162 (j := j) b))
  rw [(matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (R 2)).2.1, (matrix_linear_eq_lem_7658 h hG O.T sU (R 1)).2.1,
    ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476, ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476]
  change O.matrixLinearDef_1292 Φ ⊞₂ _ = O.matrixLinearDef_1292 (_ • Φ) ⊞₂ _
  rw [hΦ.matrixLinearDef_1292, mv.2.1, s₀, s₁, convexMeasureDef_500, convexMeasureDef_500, matrix_linear_eq_lem_5156 (integral_eq_lem_66 η l) (matrix_linear_eventually_lem_148 0 1) (k 2) (matrix_linear_ne_zero_lem_162 0),
    matrix_linear_eq_lem_5156 (integral_eq_lem_66 η l) (matrix_linear_eventually_lem_148 0 2) (k 1) (matrix_linear_ne_zero_lem_162 0), ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054]
  simp only [ConvexMeasureNs1798.G', ConvexMeasureNs1798.matrixLinearDef_1292]
  rw [← (matrix_linear_eq_lem_7658 h hG O.T (U 0) (U 1)).2.1, ← (matrix_linear_eq_lem_7658 h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (matrix_linear_eq_lem_7658 h hG O.T (U 0) (U 2)).2.1, ← (matrix_linear_eq_lem_7658 h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (convex_measure_eq_lem_7102 _ _)) ((F 2).mono (inj_eq_lem_156 _ _)), convex_measure_eq_lem_5090 (G.up _ (zmodDef_278 p j 1)),
    c ((F 2).mono (inj_eq_lem_156 _ _)) ((F 1).mono (convex_measure_eq_lem_7102 _ _))]
theorem MatrixLinearNs2860.split (hΦ : MatrixLinearNs2860 O u Φ) : Φ = PolynomialRingsNs1156 η l • G.up (j + 1) (zmodDef_278 p j 1) ⊞₂ absDef_484 (zmodDef_278 p j 0) Φ := by
  set g := rho _ convexMeasureDef_470 (matrixLinearDef_956 p j 1 2)
  have n := core_arithmetic_eq_lem_6528 (convex_measure_ne_lem_26 h hG) (PolynomialRingsNs1156 η l)
  have A := fun i => n.coreArithmeticDef_824 _ (convex_measure_eq_lem_2302 i).deriv_norm_eventually_lem
  have B := fun i => n.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_2302 i).deriv_norm_eventually_lem
  have e₀ : convex_measure_eq_lem_1760 g (zmodDef_278 p j 0) = zmodDef_278 p j 0 := by rw [matrix_linear_eq_lem_8320]; exact congrArg artinGaloisDef_1418 (matrix_linear_exists_lem_1338 1 2 0)
  have e₂ : convex_measure_eq_lem_1760 g (zmodDef_278 p j 1) = zmodDef_278 p j 2 := by rw [matrix_linear_eq_lem_8320]; exact congrArg artinGaloisDef_1418 (matrix_linear_exists_lem_1338 1 2 1)
  have IsCoreArithmeticEqPred1338 : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 2) (g • Φ) := by
    have := (hΦ.polynomial_rings_exists_lem h hG).smul g
    rwa [show convex_measure_eq_lem_1760 g (coreArithmeticDef_2466 p j 0 1) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g (zmodDef_278 p j 0)) (convex_measure_eq_lem_1760 g (zmodDef_278 p j 1)) from rfl, e₀, e₂]
      at this
  have val_fld_4082 : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 1 0) Φ :=
    (hΦ.polynomial_rings_exists_lem h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = absDef_484 (coreArithmeticDef_2466 p j 1 0) (PolynomialRingsNs1156 η l • G.up (j + 1) (zmodDef_278 p j 2) ⊞₂ Φ) := by
        rw [convex_measure_eq_lem_982 ((convex_measure_eq_lem_2302 2).mvpoly_poly_val_le_lem (prime_disjoint_ne_lem_2 one_ne_zero) (by simp [IsPrimeIffPred4, prime_iff_lem_12]))
          (fun _ _ e => e)
          (A 2) (B 2) val_fld_4082, absDef_484, convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 _).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) val_fld_4082]
    _ = absDef_484 (coreArithmeticDef_2466 p j 1 0) (PolynomialRingsNs1156 η l • G.up (j + 1) (zmodDef_278 p j 1) ⊞₂ g • Φ) := by
        rw [convex_measure_eq_lem_5090, hΦ.wittSubspaceDef_10 h hG, convex_measure_eq_lem_5090]
    _ = _ := by
        rw [convex_measure_eq_lem_5218 ((convex_measure_eq_lem_2302 1).mvpoly_poly_val_le_lem (prime_disjoint_ne_lem_2 (by norm_num)) (by simp [IsPrimeIffPred4, prime_iff_lem_12]))
          (convex_measure_eq_lem_7102 _ _) (A 1) (B 1) IsCoreArithmeticEqPred1338, ← e₀, ← convex_measure_eq_lem_4778, e₀,
          (show ConvexMeasureConeNs2 (zmodDef_278 p j 0) (absDef_484 (zmodDef_278 p j 0) Φ) from
            (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1) g e₀]
theorem MatrixLinearNs2860.lift (hΦ : MatrixLinearNs2860 O u Φ) {a a' : ℝ → ℝ≥0} (hu : CoreArithmeticNs2430 O (primeCardDef p l) a a' u) :
    O.Lift (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) (IsConvexMeasureIffPred24 (zmodDef_278 p j 0) (absDef_484 (zmodDef_278 p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := absDef_484 (zmodDef_278 p j 0) Φ
  have hψ := integral_eq_lem_66 (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 (prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).deriv_norm_eventually_lem
  have polynomial_rings_eq_lem_7266 : ConvexMeasureConeNs2 (zmodDef_278 p j 0) y := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 Φ).1
  obtain ⟨eqv, h_step_hyp_47002⟩ := convex_measure_eq_lem_4758 u₀ polynomial_rings_eq_lem_7266
  set q := IsConvexMeasureIffPred24 (zmodDef_278 p j 0) y
  have h_le_hyp_672 := core_arithmetic_eq_lem_6528 (convex_measure_ne_lem_26 h hG) (PolynomialRingsNs1156 η l)
  have a₁ := h_le_hyp_672.coreArithmeticDef_824 _ u₁
  have b₁ := h_le_hyp_672.eqv.polynomial_rings_exists_lem u₁
  have h_le_hyp_10430 := (convex_measure_ne_lem_26 h hG).eqv
  have cf := fun {Γ : Type} (Z : towerBound → Γ) => (closed_abs_eq_lem_2 (X := W.M.F) Z).1
  have ny : ConvexMeasureConeNs14 y := by
    rw [convex_measure_iff_lem_368, ← (convex_measure_eq_lem_350 ind.symm a₁ b₁ polynomial_rings_eq_lem_7266).1, ← sp, ← convex_measure_iff_lem_368]
    exact hΦ.coreArithmeticDef_824
  have convex_measure_eq_lem_1910 : ConvexMeasureStruct116 q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 u₀ hL
    rw [← eqv g _ u₀, h_step_hyp_47002]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (zmodDef_278 p j i) ∈ IsAbsExistsPred384 G 1 := matrix_linear_mem_lem_408 h hG O 1
  have h_step_hyp_8276 := fun a => O.Z.abs_ne_zero_lem_122.cone.smul (PolynomialRingsNs1156 η l) _
    (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 (j := j) a))
  have h_step_hyp_7414 : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (q L) (G.up (j + 1) L) = PolynomialRingsNs1156 η l * (j * absDef_16 η) := fun L hL => by
    obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 u₀ hL
    rw [← eqv g _ u₀, ← h_le_hyp_10430 g _ u₀, convex_measure_eq_lem_3466, h_step_hyp_47002,
      ← convex_measure_eq_lem_3396 ind.symm a₁ b₁ polynomial_rings_eq_lem_7266 (h_le_hyp_10430.polynomial_rings_exists_lem u₀), ← sp,
      ← (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (U 0)).2.2]
    have matrix_linear_eq_lem_3368 := O.Z.matrix_linear_eq_lem_3368 hψ (matrix_linear_eventually_lem_150 0) (d := zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (by simp [zmod_eq_lem_800])
    have k := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 (p := p) (j := j) 0)
    change tensorLiouvilleDef_126 (O.matrixLinearDef_1292 Φ) (O.G' (convexMeasureDef_40 0)) = _
    rw [hΦ.matrixLinearDef_1292, convexMeasureDef_500, convex_measure_eq_lem_500, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 matrix_linear_eq_lem_3368 (matrix_linear_prop_lem_772 hψ (O.Z.abs_ne_zero_lem_122.cone.smul _ _
        (zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1))) (by simp [zmod_eq_lem_800]))
        (matrix_linear_prop_lem_772 hψ k (by simp [zmod_eq_lem_800])), (k.convex_measure_ne_zero_lem_166 hψ).1 _ (matrix_linear_ne_zero_lem_162 0), convex_measure_eq_lem_5064,
      convex_measure_eq_lem_5090,
      convex_measure_eq_lem_2582, convex_measure_eq_lem_6682, zmod_eq_zero_lem_18 h hG u₀,
      show tensorLiouvilleDef_126 (O.G' (convexMeasureDef_40 0)) (O.G' (convexMeasureDef_40 1)) = _ from (matrix_linear_eq_lem_7658 h hG O.T (U 0) (U 1)).2.2]
    simp [show tensorLiouvilleDef_126 (G.up (j + 1) (zmodDef_278 p j 0)) (G.up (j + 1) (zmodDef_278 p j 1)) = 0 from
      convex_measure_eq_zero_of_zmod_lem_48 h hG (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem]
  have le : Le q fun E => PolynomialRingsNs1156 η l • IsMvpolyPolyIdealEqZeroPred12 W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, tensorLiouvilleDef_56, i₂⟩ := convex_measure_iff_lem_102.1 (matrix_linear_ne_lem_4 (p := p) (j := j))
    have pl : ConvexMeasureNs956 (primeCardDef p l • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) ⊞₂ u) :=
      ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (Z := mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (zmodDef_278 p j 2)) ((cf _).box _
        (((cf _).smul _ _ (convex_measure_eq_lem_6708 tensorLiouvilleDef_56.1)).mono (inj_eq_lem_156 _ _)) _ (hu.fix.mono (convex_measure_eq_lem_7102 _ _)))
      matrix_linear_ne_lem_4.1
    have e := convex_measure_eq_lem_7094 τ pl (matrixLinearDef_20 η l)
    rw [fixed, convex_measure_eq_lem_570 tensorLiouvilleDef_56 i₂.symm hu.fix (prime_eq_lem_186 h ▸ le_add_self), prime_eq_lem_186 h,
      add_tsub_cancel_right, hΦ.cut (hΦ.polynomial_rings_exists_lem h hG), sp, ← h_step_hyp_47002, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm, smul_comm τ,
      convex_measure_eq_lem_5350 τ tensorLiouvilleDef_56.1, eqv τ _ u₀,
      h_le_hyp_10430 τ _ u₁, t₀, t₁, t₂, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (_ • IsMvpolyPolyIdealEqZeroPred12 W _)] at e
    have u₃ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodDef_278 p j 1) fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) (zmodDef_278 p j 2)) :=
      convex_measure_prop_of_bij_lem_18 matrix_linear_ne_lem_4 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have cont_eq_zero_lem := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 u₃).1).2.1
    obtain ⟨-, h_step_hyp_31604, i₁⟩ := convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_2584 (matrix_linear_ne_lem_4 (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 2) a) (hb : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 2) b) =>
      convex_measure_eq_lem_3186 i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (PolynomialRingsNs1156 η l) _ (convex_measure_eq_lem_6708 tensorLiouvilleDef_56.1)).mono (inj_eq_lem_156 (zmodDef_278 p j 0) _)
    have f₀ := (eqv.polynomial_rings_exists_lem u₀).mono (convex_measure_eq_lem_7102 _ (zmodDef_278 p j 2))
    have f₁ := (eqv.polynomial_rings_exists_lem cont_eq_zero_lem).mono (convex_measure_exists_lem_434 (coreArithmeticDef_2466 p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) ⊞₂ PolynomialRingsNs1156 η l • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) =
        q (zmodDef_278 p j 0) ⊞₂ PolynomialRingsNs1156 η l • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, convex_measure_eq_lem_5090 _ (q _), convex_measure_eq_lem_5090 _ (q _)]
      exact (matrix_linear_eq_lem_2750 h_le_hyp_672.eqv ((hG.zmod_lt_lem_36 h j.le_succ).2.2.1.smul (PolynomialRingsNs1156 η l)) u₃ (convex_measure_eq_lem_1910.coreArithmeticDef_824 _ cont_eq_zero_lem)
        (eqv.polynomial_rings_exists_lem cont_eq_zero_lem)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := convex_measure_eq_lem_6604 h_step_hyp_31604 hE
    obtain rfl : convex_measure_eq_lem_1760 g (zmodDef_278 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : convex_measure_eq_lem_1760 g (zmodDef_278 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [convex_measure_eq_lem_3814] at this
    rwa [eqv g _ cont_eq_zero_lem, eqv g _ u₀, smul_comm, convex_measure_eq_lem_5350 g tensorLiouvilleDef_56.1] at this
  refine ⟨hψ, convex_measure_eq_lem_1910, le, h_step_hyp_7414, ?_, fun L hL => ?_⟩
  · have e : O.matrixLinearDef_1292 Φ = PolynomialRingsNs1156 η l • O.G' (convexMeasureDef_40 1) ⊞₂ O.matrixLinearDef_1292 y := by
      rw [← O.T.convex_measure_mem_lem_444, sp]
      exact (matrix_linear_eq_lem_7658 h hG O.T ((closed_eq_lem_12 h hG 1).1.smul _ _ (U 1))
        (h_step_hyp_47002 ▸ matrix_linear_mem_lem_1918 (matrix_linear_prop_lem_2054 h hG 1 0 eqv le h_step_hyp_7414))).2.1
    obtain ⟨matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := O.matrix_linear_eq_zero_lem_436 h hG 1 1
    have off : ∀ {x : W.M.F}, ConvexMeasureConeNs2 (zmodDef_278 p j 0) x → (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) 1).MatrixLinearNs2764 W x := fun hx => by
      rw [convexMeasureDef_594, map_one]
      exact convex_measure_iff_lem_262.2 (((convex_measure_eq_lem_2302 0).convex_measure_prop_lem_1182 hx).IsTensorLiouvilleLtPred (by simp [prime_iff_lem_12]))
    have par := fun {x} hx => (convex_measure_eq_lem_526 (x := x) matrix_linear_eq_lem_3368 hx).abs_eq_lem_10 (PolynomialRingsNs1156 η l)
    rw [hΦ.matrixLinearDef_1292, convexMeasureDef_500, convex_measure_eq_lem_5054, ← matrix_linear_eq_lem_5156 hψ (h_step_hyp_8276 0) (h_step_hyp_8276 1) (matrix_linear_ne_zero_lem_162 0), convex_measure_eq_lem_5090 _ (O.matrixLinearDef_1292 y)] at e
    rw [h_step_hyp_47002, ← zmod_eq_lem_800 (j := j), ← dist_eq_zero, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_7224 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 (PolynomialRingsNs1156 η l))
      (par (polynomial_rings_prop_lem_2038 _ (off polynomial_rings_eq_lem_7266)).1) (par ((abs_prop_lem_42 matrix_linear_eq_lem_3368).box _
        ((abs_prop_lem_42 matrix_linear_eq_lem_3368).smul _ _ (polynomial_rings_prop_lem_2038 _ (off (h_le_hyp_10430.polynomial_rings_exists_lem u₀))).1) _
        (O.matrix_linear_eq_zero_lem_1682 h hG hψ 1 1 (matrix_linear_ne_zero_lem_162 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := convex_measure_eq_lem_6604 u₀ hL
    have p₁ := convex_measure_eq_lem_2480 (D := D) (j := j + 1)
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) hψ)
    have p₂ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) (ConvexMeasureNs1140.const (p := p) 0)
    rw [← eqv g _ u₀, ← zmod_eq_lem_108 _ g _ u₀, matrix_linear_le_lem_12, ← p₁.eqv g _ u₀, h_step_hyp_47002]
    refine convex_measure_eq_lem_4234 g (le_antisymm (le_trans (convex_measure_le_lem_248 fun t => ?_) hΦ.sum_ne_zero_of_abs_lem.le) (convex_measure_le_lem_3508 _ _ _))
    have hp : 3 ≤ p := by linarith [h.val_fld_5902]
    have x₀ := (cf _).smul t _ (convex_measure_eq_of_zmod_lem_422 (W := W) u₀).2
    have x₁ := (cf _).smul t _ (convex_measure_eq_of_zmod_lem_422 (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, ConvexMeasureConeNs14 a → ConvexMeasureConeNs2 (zmodDef_278 p j 1) a → ConvexMeasureConeNs14 (a ⊞₂ t • matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 1)) →
        ConvexMeasureConeNs2 (zmodDef_278 p j 0) b →
          absDef_484 (zmodDef_278 p j 0) ((a ⊞₂ b) ⊞₂ t • convexMeasureDef_122 W j) = b ⊞₂ t • matrixDerivDef_4 W (j + 1) (zmodDef_278 p j 0) :=
      fun sum_le_lem_288 fa na' fb => by
        have h_step_hyp_35278 := (cf _).box _ fb _ x₀
        rw [convexMeasureDef_122, convex_measure_eq_lem_5090 (matrixDerivDef_4 W _ _), convex_measure_eq_lem_5054,
          (convex_measure_eq_lem_7626 ind.symm sum_le_lem_288 ((convex_measure_eq_of_zmod_lem_422 u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          convex_measure_eq_lem_982 ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) h_step_hyp_35278, absDef_484,
          convex_measure_mem_lem_500 ((cf _).convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2) h_step_hyp_35278]
    rw [← pr a₁ b₁ (((((O.convex_measure_prop_lem_1486 h hG).smul h hG (PolynomialRingsNs1156 η l)).sum_ne_zero_of_abs_lem _ u₁).zmodZmodDef_58 u₁ hp
        (convex_measure_eq_lem_7244 ((ConvexMeasureNs1140.const 0).smul _))).1 t) polynomial_rings_eq_lem_7266,
      ← pr ((convex_measure_eq_lem_2480 p₂).coreArithmeticDef_824 _ u₁) ((convex_measure_eq_lem_2480 (D := D) p₂).eqv.polynomial_rings_exists_lem u₁)
        (((convex_measure_eq_zero_lem_328 _ _).zmodZmodDef_58 u₁ hp p₂).1 t) (p₁.eqv.polynomial_rings_exists_lem u₀), ← sp,
      convex_measure_eq_lem_5090 (convexMeasureDef_818 D _ _ (zmodDef_278 p j 1))]
    exact ((convex_measure_exists_lem_332 ((cf _).convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
