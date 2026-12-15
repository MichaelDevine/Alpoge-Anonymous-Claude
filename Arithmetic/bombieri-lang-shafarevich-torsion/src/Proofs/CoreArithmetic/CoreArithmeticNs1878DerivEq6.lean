import Proofs.MatrixLinear.CoreArithmeticNs1878MatrixLinearEq
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1878
variable {n r : ℕ}

theorem deriv_eq_lem_6 {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (poly_tot_deg_mem_of_mvpoly_lem z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => artinGaloisDef_1108 θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (poly_tot_deg_mem_of_mvpoly_lem z i) (Pi.single k a) else 0 := by
  have e : (fun z => artinGaloisDef_1108 θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ contDef_4 ℝ i :=
    funext fun z => congrFun (matrix_linear_eq_lem_270 (fun i => θ i (poly_tot_deg_mem_of_mvpoly_lem z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (contDef_4 ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (contDef_4 ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (poly_tot_deg_mem_of_mvpoly_lem z i) (poly_tot_deg_mem_of_mvpoly_lem (Pi.single _ a) i) = _
  rw [matrix_linear_eq_lem_9592]
  by_cases t : i = i' <;> simp [t]

@[reducible] def core_arithmetic_le_lem (r : ℕ) (X : MatrixLinearNs2890 n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (matrix_linear_iff_lem_1246 _ _).convex_measure_mem_lem_12.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem tensorLiouvilleDef_76 (X : MatrixLinearNs2890 n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (matrix_linear_mem_lem_1498 : ∀ y, TensorLiouvilleNs122 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, IsDiffMemPred c ∧ y ∈ c.source ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 (fun y => IsMvpolyPolyCardExistsPred10 fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.tensorLiouvilleDef_76 (π y i)
  have h := matrix_linear_iff_lem_1246 π c
  refine ⟨mk π c, artinGaloisDef_1108 θ, artin_galois_prop_lem_1672 matrix_linear_mem_lem_1498 h hc, h.convex_measure_mem_lem_12.2 hm, (h.ev (h.convex_measure_mem_lem_12.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : convexMeasureDef_610 (fun y => IsMvpolyPolyCardExistsPred10 fun i => X.g (π y i)) (mk π c) (mk π c x) = IsMvpolyPolyCardExistsPred10 fun i => convexMeasureDef_610 X.g (c i) (c i (π x i)) := by
    unfold convexMeasureDef_610
    rw [(matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 h hc hx).1, (mk π c).left_inv hx, sum_eq_lem_134]
    exact congrArg IsMvpolyPolyCardExistsPred10 (funext fun i => by rw [(c i).left_inv (h.convex_measure_mem_lem_12.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨matrix_linear_eq_lem_6918 fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [polynomialRingsDef_2, core_arithmetic_eq_zero_lem_70, deriv_eq_lem_6 fun i => (q i).1, matrix_linear_eq_lem_12218]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem matrix_linear_mem_lem_1498 (r : ℕ) (X : MatrixLinearNs2890 n) (y : Fin r → X.M) :
    TensorLiouvilleNs122 (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (core_arithmetic_le_lem r X) y) :=
  matrix_linear_iff_lem_1246 (.refl _) fun i => chartAt (E n) (y i)

def tensorPower (r : ℕ) (X : MatrixLinearNs2890 n) : MatrixLinearNs2890 (r * n) :=
  letI := core_arithmetic_le_lem r X
  { M := Fin r → X.M
    ch := core_arithmetic_le_lem r X
    artin_galois_prop_lem_1672 := fun y => artin_galois_prop_lem_1672 (π := .refl _) (matrix_linear_mem_lem_1498 r X) (matrix_linear_mem_lem_1498 r X y) fun i => X.artin_galois_prop_lem_1672 (y i)
    g := fun y => IsMvpolyPolyCardExistsPred10 fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => matrix_linear_eq_lem_13334 fun _ => X.pos _
    tensorLiouvilleDef_76 := tensorLiouvilleDef_76 X (π := .refl _) (matrix_linear_mem_lem_1498 r X) }
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1878

namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem core_arithmetic_eq_lem_8010 : PolynomialRingsNs32 → IsMatrixLinearExistsPred58 := fun _ _ r X =>
  ⟨CoreArithmeticNs1878.tensorPower r X, .refl (Fin r → X.M), fun y => ⟨(CoreArithmeticNs1878.matrix_linear_mem_lem_1498 r X y).1, (CoreArithmeticNs1878.matrix_linear_mem_lem_1498 r X y).2⟩, fun y w => CoreArithmeticNs1878.sum_eq_lem_1936 (fun i => X.g (y i)) w⟩
end ProjectiveVarieties.CoreArithmeticNs3214
