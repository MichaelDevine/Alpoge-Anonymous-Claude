module
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370 ConvexMeasureNs826
variable {p m : ℕ} [Fact p.Prime] {Ω M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
  (h : ∀ A : Ω.Sub Unit, matrixLinearDef_900 (M := M) (φ.app Unit A) = matrixLinearDef_900 A)

theorem matrix_linear_iff_lem_204 (x : Ω.F) : norm_integral_eq_of_measurable_lem (matrix_linear_prop_lem_2170 φ h x) = norm_integral_eq_of_measurable_lem x := by
  rw [norm_integral_eq_of_measurable_lem, ← ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ h, (convex_measure_eq_lem_3730 φ h).dist_eq, norm_integral_eq_of_measurable_lem]

theorem matrix_linear_iff_lem_40 {x : Ω.F} : PolynomialRingsNs74 (matrix_linear_prop_lem_2170 φ h x) ↔ PolynomialRingsNs74 x := by
  rw [PolynomialRingsNs74, PolynomialRingsNs74, ConvexMeasureNs826.convex_measure_eq_lem_1608, matrix_linear_iff_lem_204]

theorem Cone.matrix_linear_prop_lem_2170 {gen : Set Ω.F} {matrix_linear_eq_zero_lem_1600 : Set M.F} (e : ∀ y ∈ gen, matrix_linear_prop_lem_2170 φ h y ∈ matrix_linear_eq_zero_lem_1600) {y : Ω.F} (hy : Cone gen y) :
    Cone matrix_linear_eq_zero_lem_1600 (matrix_linear_prop_lem_2170 φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_734]; exact .zero
  | box _ _ a b => rw [ConvexMeasureNs826.convex_measure_eq_lem_1150]; exact .box a b
  | smul c _ a => rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]; exact .smul c a

theorem matrix_linear_eq_lem_5968 (a b c : Ω.F) :
    (fun v => matrix_linear_prop_lem_2170 φ h (primeDef_210 a b c v)) = primeDef_210 (matrix_linear_prop_lem_2170 φ h a) (matrix_linear_prop_lem_2170 φ h b) (matrix_linear_prop_lem_2170 φ h c) := by
  funext v
  simp only [primeDef_210, apply_ite (matrix_linear_prop_lem_2170 φ h)]

theorem matrix_linear_eq_lem_8828 {N : Finset (OnePoint (AlgClosureLoc6 p))} {z z' : OnePoint (AlgClosureLoc6 p) → Ω.F}
    (e : submoduleDef p N (fun v => matrix_linear_prop_lem_2170 φ h (z v)) = submoduleDef p N fun v => matrix_linear_prop_lem_2170 φ h (z' v)) : submoduleDef p N z = submoduleDef p N z' :=
  ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => (convex_measure_eq_lem_3730 φ h).injective <| by
    rw [convex_measure_eq_lem_6696, convex_measure_eq_lem_6696, ← convex_measure_prop_lem_1358, ← convex_measure_prop_lem_1358, ← convex_measure_eq_lem_6696, ← convex_measure_eq_lem_6696, e]

omit [Fact p.Prime] in
theorem submodule_prime_zmod_eq_lem {s : Set (IsSubmoduleIffPred42 p m)} (hs : s.Finite) : MatrixLinearNs1468 (Submodule.span _ s : CoreArithmeticNs3798 p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem matrix_linear_eq_of_zmod_lem_58 (g : MatrixLinearNs806 p m) (s : ZMod (p ^ (m + 1))) : MatrixLinearNs1468 (submoduleAbsZmodDef g s) := submodule_prime_zmod_eq_lem (Set.toFinite _)

variable {κ : ℝ} {h_step_hyp_11688 : CoreArithmeticNs3798 p m → Ω.F} {ζ : CoreArithmeticNs3798 p m → M.F} (e : ∀ N, MatrixLinearNs1468 N → matrix_linear_prop_lem_2170 φ h (h_step_hyp_11688 N) = ζ N)
include e

theorem MatrixLinearNs722.pull (mass : Ω.mass_2 = M.mass_2) (z : MatrixLinearNs722 m κ ζ) : MatrixLinearNs722 m κ h_step_hyp_11688 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (convex_measure_eq_lem_3730 φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, ConvexMeasureNs826.convex_measure_eq_zero_lem_734])
  top := (convex_measure_eq_lem_3730 φ h).injective (by rw [e _ (.inr matrix_linear_eq_lem_7696), z.top, ConvexMeasureNs826.convex_measure_eq_zero_lem_734])
  mod N N' a b := (convex_measure_eq_lem_3730 φ h).injective <| by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_lem_1150, e _ a, e _ b, e _ (a.abs_eq_lem_14 b), e _ (a.convex_measure_prop_lem_8 b), z.mod N N' a b]
  prop_fld_856 N N' a b := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h, e _ (.inl a), e _ (.inl b), z.prop_fld_856 N N' a b]
  matrix_linear_eq_lem_1706 N N' a b := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h, e _ (.inl a), e _ (.inr b), z.matrix_linear_eq_lem_1706 N N' a b]
  matrix_linear_eq_lem_12364 N N' a b := by rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h, e _ (.inr a), e _ (.inr b), z.matrix_linear_eq_lem_12364 N N' a b]

theorem convex_measure_ne_zero_lem_206 (g : MatrixLinearNs806 p m) {y : Ω.F} (hy : Cone (h_step_hyp_11688 '' {N | MatrixLinearNs30 g N}) y) :
    Cone (ζ '' {N | MatrixLinearNs30 g N}) (matrix_linear_prop_lem_2170 φ h y) :=
  hy.matrix_linear_prop_lem_2170 φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.abs_eq_lem_368).symm⟩)

theorem MatrixLinearNs2222.pull (mass : Ω.mass_2 = M.mass_2) (z : MatrixLinearNs2222 m κ ζ) : MatrixLinearNs2222 m κ h_step_hyp_11688 where
  toMatrixLinearNs722 := z.toMatrixLinearNs722.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h, ← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h w x, ← ConvexMeasureNs826.convex_measure_eq_lem_2520 φ h w y, ConvexMeasureNs826.convex_measure_eq_lem_1150]
        exact (z.flat g).add _ (convex_measure_ne_zero_lem_206 φ h e g hx) _ (convex_measure_ne_zero_lem_206 φ h e g hy) _ (convex_measure_ne_zero_lem_206 φ h e g hw) }
  normal g y hy := (matrix_linear_iff_lem_40 φ h).1 (z.normal g _ (convex_measure_ne_zero_lem_206 φ h e g hy))
  base g := by
    refine matrix_linear_eq_lem_8828 φ h ?_
    rw [matrix_linear_eq_lem_5968, matrix_linear_eq_lem_5968, e _ (matrix_linear_eq_of_zmod_lem_58 g 0), e _ (matrix_linear_eq_of_zmod_lem_58 g 1), e _ (submodule_prime_zmod_eq_lem (Set.finite_singleton _)),
      e _ (submodule_prime_zmod_eq_lem (Set.finite_singleton _)), e _ (submodule_prime_zmod_eq_lem (Set.finite_singleton _))]
    exact z.base g
  zmod_fld_6 g s := by
    refine (convex_measure_eq_lem_3730 φ h).injective ?_
    rw [← convex_measure_prop_lem_1358, matrix_linear_eq_lem_5968, ConvexMeasureNs826.convex_measure_eq_lem_1150, e _ (matrix_linear_eq_of_zmod_lem_58 g _), e _ (matrix_linear_eq_of_zmod_lem_58 g _),
      e _ (submodule_prime_zmod_eq_lem (Set.finite_singleton _)), e _ (submodule_prime_zmod_eq_lem (Set.finite_singleton _)),
      e _ (submodule_prime_zmod_eq_lem (Set.toFinite _))]
    exact z.zmod_fld_6 g s

end PlacedTensorLiouville.MatrixLinearNs1650
