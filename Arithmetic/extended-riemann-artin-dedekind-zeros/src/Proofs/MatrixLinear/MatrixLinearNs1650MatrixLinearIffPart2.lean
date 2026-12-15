module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370 ConvexMeasureNs826
variable {p m : ℕ} [Fact p.Prime] {Ω M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
  (h : ∀ A : Ω.Sub Unit, matrixLinearDef_900 (M := M) (φ.app Unit A) = matrixLinearDef_900 A)

theorem matrix_linear_iff_lem_204 (x : Ω.F) : norm_integral_eq_of_measurable_lem (matrix_linear_prop_lem_2170 φ h x) = norm_integral_eq_of_measurable_lem x := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← (convex_measure_eq_lem_3730 φ h).dist_eq x 0, ConvexMeasureNs826.convex_measure_eq_zero_lem_734]

theorem matrix_linear_iff_lem_40 {x : Ω.F} : PolynomialRingsNs74 (matrix_linear_prop_lem_2170 φ h x) ↔ PolynomialRingsNs74 x := by
  rw [PolynomialRingsNs74, PolynomialRingsNs74, ConvexMeasureNs826.convex_measure_eq_lem_1608, matrix_linear_iff_lem_204]

theorem Cone.matrix_linear_prop_lem_2170 {gen : Set Ω.F} {matrix_linear_eq_zero_lem_1600 : Set M.F} (e : ∀ y ∈ gen, matrix_linear_prop_lem_2170 φ h y ∈ matrix_linear_eq_zero_lem_1600)
    {y : Ω.F} (hy : Cone gen y) : Cone matrix_linear_eq_zero_lem_1600 (matrix_linear_prop_lem_2170 φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ h ▸ .zero
  | box _ _ ih ih' => exact ConvexMeasureNs826.convex_measure_eq_lem_1150 φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact ConvexMeasureNs826.convex_measure_eq_zero_lem_1064 φ h c _ ▸ .smul c ih

theorem matrix_linear_eq_lem_5968 (a b c : Ω.F) :
    (fun v => matrix_linear_prop_lem_2170 φ h (primeDef_210 a b c v)) = primeDef_210 (matrix_linear_prop_lem_2170 φ h a) (matrix_linear_prop_lem_2170 φ h b) (matrix_linear_prop_lem_2170 φ h c) := by
  ext1 v; unfold primeDef_210; split_ifs <;> rfl

theorem matrix_linear_eq_lem_8828 {N : Finset (OnePoint (AlgClosureLoc6 p))} {z z' : OnePoint (AlgClosureLoc6 p) → Ω.F}
    (e : submoduleDef p N (fun v => matrix_linear_prop_lem_2170 φ h (z v)) = submoduleDef p N fun v => matrix_linear_prop_lem_2170 φ h (z' v)) :
    submoduleDef p N z = submoduleDef p N z' := by
  refine ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => (convex_measure_eq_lem_3730 φ h).injective ?_
  simpa only [convex_measure_eq_lem_6696, convex_measure_prop_lem_1358] using congrArg (ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_120 · s) e

omit [Fact p.Prime] in
theorem submodule_prime_zmod_eq_lem {s : Set (IsSubmoduleIffPred42 p m)} (hs : s.Finite) : MatrixLinearNs1468 (Submodule.span _ s : CoreArithmeticNs3798 p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_58 (g : MatrixLinearNs806 p m) (s : ZMod (p ^ (m + 1))) : MatrixLinearNs1468 (submoduleAbsZmodDef g s) :=
  submodule_prime_zmod_eq_lem ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {h_step_hyp_11688 : CoreArithmeticNs3798 p m → Ω.F} {ζ : CoreArithmeticNs3798 p m → M.F}
  (e : ∀ N, MatrixLinearNs1468 N → matrix_linear_prop_lem_2170 φ h (h_step_hyp_11688 N) = ζ N)
include e

private theorem sum_lt_lem_6 {N : CoreArithmeticNs3798 p m} (hN : MatrixLinearNs1468 N) {y : Ω.F} (hy : ζ N = matrix_linear_prop_lem_2170 φ h y) :
    h_step_hyp_11688 N = y :=
  (convex_measure_eq_lem_3730 φ h).injective ((e N hN).trans hy)

private theorem matrix_linear_eq_lem_9804 {N N' : CoreArithmeticNs3798 p m} (hN : MatrixLinearNs1468 N) (hN' : MatrixLinearNs1468 N') :
    tensorLiouvilleDef_126 (h_step_hyp_11688 N) (h_step_hyp_11688 N') = tensorLiouvilleDef_126 (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', ConvexMeasureNs826.convex_measure_eq_lem_7356]

private theorem submodule_eq_lem_278 (s : Set (IsSubmoduleIffPred42 p m)) [Finite s] :
    matrix_linear_prop_lem_2170 φ h (h_step_hyp_11688 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (submodule_prime_zmod_eq_lem (Set.toFinite s))

theorem MatrixLinearNs722.pull (mass : Ω.mass_2 = M.mass_2) (z : MatrixLinearNs722 m κ ζ) : MatrixLinearNs722 m κ h_step_hyp_11688 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := sum_lt_lem_6 φ h e (.inl Submodule.fg_bot) (z.bot.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ h).symm)
  top := sum_lt_lem_6 φ h e (.inr matrix_linear_eq_lem_7696) (z.top.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ h).symm)
  mod N N' hN hN' := (convex_measure_eq_lem_3730 φ h).injective <| by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_lem_1150, e N hN, e N' hN', e _ (hN.abs_eq_lem_14 hN'), e _ (hN.convex_measure_prop_lem_8 hN')]
    exact z.mod N N' hN hN'
  prop_fld_856 N N' hN hN' := (matrix_linear_eq_lem_9804 φ h e (.inl hN) (.inl hN')).trans (z.prop_fld_856 N N' hN hN')
  matrix_linear_eq_lem_1706 N C hN hC := (matrix_linear_eq_lem_9804 φ h e (.inl hN) (.inr hC)).trans (z.matrix_linear_eq_lem_1706 N C hN hC)
  matrix_linear_eq_lem_12364 C C' hC hC' := (matrix_linear_eq_lem_9804 φ h e (.inr hC) (.inr hC')).trans (z.matrix_linear_eq_lem_12364 C C' hC hC')

theorem convex_measure_ne_zero_lem_206 (g : MatrixLinearNs806 p m) {y : Ω.F} (hy : Cone (h_step_hyp_11688 '' {N | MatrixLinearNs30 g N}) y) :
    Cone (ζ '' {N | MatrixLinearNs30 g N}) (matrix_linear_prop_lem_2170 φ h y) := by
  refine Cone.matrix_linear_prop_lem_2170 φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.abs_eq_lem_368).symm⟩

theorem MatrixLinearNs2222.pull (mass : Ω.mass_2 = M.mass_2) (z : MatrixLinearNs2222 m κ ζ) : MatrixLinearNs2222 m κ h_step_hyp_11688 where
  toMatrixLinearNs722 := MatrixLinearNs722.pull φ h e mass z.toMatrixLinearNs722
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_lem_7356] using (z.flat g).add _
          (convex_measure_ne_zero_lem_206 φ h e g hx) _ (convex_measure_ne_zero_lem_206 φ h e g hy) _ (convex_measure_ne_zero_lem_206 φ h e g hw) }
  normal g y hy := (matrix_linear_iff_lem_40 φ h).1 (z.normal g _ (convex_measure_ne_zero_lem_206 φ h e g hy))
  base g := matrix_linear_eq_lem_8828 φ h <| by
    simpa only [matrix_linear_eq_lem_5968, submoduleAbsZmodDef, submodule_eq_lem_278 φ h e] using z.base g
  zmod_fld_6 g s := (convex_measure_eq_lem_3730 φ h).injective <| by
    simpa only [← convex_measure_prop_lem_1358, matrix_linear_eq_lem_5968, ConvexMeasureNs826.convex_measure_eq_lem_1150, submoduleAbsZmodDef, submodule_eq_lem_278 φ h e] using
      z.zmod_fld_6 g s

end PlacedTensorLiouville.MatrixLinearNs1650
