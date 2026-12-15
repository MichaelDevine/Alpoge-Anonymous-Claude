module
public import Proofs.CoreArithmetic.FieldZmod370

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {κ : Type} [Fintype κ] [DecidableEq κ] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs2386

theorem core_arithmetic_prop_lem_388 {m n : ℕ} (hmn : m = n) {F : towerBound → convexMeasureDef_696 D m} {G : towerBound → convexMeasureDef_696 D n} (h : HEq F G) (o : towerBound) :
    HEq (F o) (G o) := by
  subst hmn
  cases eq_of_heq h
  rfl

theorem core_arithmetic_eq_lem_7854 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {m n : ℕ} (hmn : m = n) {x : convexMeasureDef_696 D m}
    {y : convexMeasureDef_696 D n} (h : HEq x y) : core_arithmetic_iff_lem_206 b x = core_arithmetic_iff_lem_206 b y := by
  subst hmn
  cases eq_of_heq h
  rfl

end CoreArithmeticNs2386

def IsCoreArithmeticPropPred42 {N : κ → ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) {M : ℕ} (X : towerBound → convexMeasureDef_696 D M) :
    ∀ α, towerBound → convexMeasureDef_696 D (Function.update N α₀ M α) := fun α =>
  if h : α = α₀ then cast (by subst h; rw [Function.update_self]) X
  else cast (by rw [Function.update_of_ne h]) (CoreArithmeticNs428 α)

def IsAbsNePred {N : κ → ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) : towerBound → ∀ α : {α // α ≠ α₀}, convexMeasureDef_696 D (N α) :=
  fun o α => CoreArithmeticNs428 α o

theorem core_arithmetic_prop_lem_410 (N : κ → ℕ) [∀ α, NeZero (N α)] (α₀ : κ) (M : ℕ) [NeZero M] (α : κ) :
    NeZero (Function.update N α₀ M α) := by
  rcases eq_or_ne α α₀ with rfl | h
  · rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne h]
    infer_instance

theorem core_arithmetic_prop_lem_3164 {N : κ → ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) {M : ℕ} (X : towerBound → convexMeasureDef_696 D M) {α : κ}
    (h : α ≠ α₀) : HEq (IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X α) (CoreArithmeticNs428 α) := by
  simp only [IsCoreArithmeticPropPred42, dif_neg h]
  exact cast_heq _ _

theorem core_arithmetic_prop_lem_2914 {N : κ → ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) {M : ℕ} (X : towerBound → convexMeasureDef_696 D M) :
    HEq (IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X α₀) X := by
  simp only [IsCoreArithmeticPropPred42, dif_pos (rfl : α₀ = α₀)]
  exact cast_heq _ _

theorem core_arithmetic_eq_lem_15272 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {N : κ → ℕ} (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α))
    (α₀ : κ) {M : ℕ} (X : towerBound → convexMeasureDef_696 D M) :
    (fun o => core_arithmetic_iff_lem_206 b (IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X α₀ o)) = fun o => core_arithmetic_iff_lem_206 b (X o) := by
  funext o
  exact CoreArithmeticNs2386.core_arithmetic_eq_lem_7854 b (Function.update_self α₀ M N)
    (CoreArithmeticNs2386.core_arithmetic_prop_lem_388 (Function.update_self α₀ M N) (core_arithmetic_prop_lem_2914 CoreArithmeticNs428 α₀ X) o)

theorem convex_measure_eq_lem_2132 {N : κ → ℕ} [∀ α, NeZero (N α)] {CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)} (α₀ : κ)
    (h : MatrixLinearNs1134 fun o α => CoreArithmeticNs428 α o) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (CoreArithmeticNs428 α₀) (IsAbsNePred CoreArithmeticNs428 α₀)) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt α₀ fun α => convexMeasureDef_696 D (N α))

theorem core_arithmetic_prop_lem_158 {N : κ → ℕ} [∀ α, NeZero (N α)] (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : towerBound → convexMeasureDef_696 D M} {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Z) (IsAbsNePred CoreArithmeticNs428 α₀))) :
    haveI := core_arithmetic_prop_lem_410 N α₀ M
    MatrixLinearNs1134 fun o => ((fun α => IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X α o), Z o) := by
  haveI := core_arithmetic_prop_lem_410 N α₀ M
  have hM : convexMeasureDef_696 D M = convexMeasureDef_696 D (Function.update N α₀ M α₀) := by rw [Function.update_self]
  have hO : ∀ α : {α // α ≠ α₀}, convexMeasureDef_696 D (N α) = convexMeasureDef_696 D (Function.update N α₀ M α) := fun α => by
    rw [Function.update_of_ne α.2]
  let E : (convexMeasureDef_696 D M × Γ) × (∀ α : {α // α ≠ α₀}, convexMeasureDef_696 D (N α)) ≃
      (∀ α, convexMeasureDef_696 D (Function.update N α₀ M α)) × Γ :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (Equiv.cast hM) (Equiv.piCongrRight fun α => Equiv.cast (hO α))).trans
          (Equiv.piSplitAt α₀ fun α => convexMeasureDef_696 D (Function.update N α₀ M α)).symm) (Equiv.refl _))))
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h E
  convert h' using 1
  funext o
  refine Prod.ext ?_ rfl
  funext α
  apply eq_of_heq
  by_cases hα : α = α₀
  · subst hα
    refine (CoreArithmeticNs2386.core_arithmetic_prop_lem_388 (Function.update_self α M N) (core_arithmetic_prop_lem_2914 CoreArithmeticNs428 α X) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_pos (rfl : α = α)]
    exact (cast_heq _ _).symm
  · refine (CoreArithmeticNs2386.core_arithmetic_prop_lem_388 (Function.update_of_ne hα M N) (core_arithmetic_prop_lem_3164 CoreArithmeticNs428 α₀ X hα) o).trans ?_
    simp only [E, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Equiv.prodComm_apply, Equiv.prodAssoc_symm_apply, Prod.map, id, Prod.swap, Equiv.piSplitAt,
      Equiv.coe_fn_symm_mk, Equiv.cast_apply, dif_neg hα, Equiv.piCongrRight_apply]
    exact (cast_heq _ _).symm

theorem core_arithmetic_prop_lem_1386 {N : κ → ℕ} [∀ α, NeZero (N α)] (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ) {M : ℕ} [NeZero M]
    {X : towerBound → convexMeasureDef_696 D M} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (IsAbsNePred CoreArithmeticNs428 α₀))) :
    haveI := core_arithmetic_prop_lem_410 N α₀ M
    MatrixLinearNs1134 fun o α => IsCoreArithmeticPropPred42 CoreArithmeticNs428 α₀ X α o := by
  haveI := core_arithmetic_prop_lem_410 N α₀ M
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X fun _ => ()) (IsAbsNePred CoreArithmeticNs428 α₀)) := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
      ((Equiv.prodCongr (Equiv.prodPUnit (convexMeasureDef_696 D M)).symm (Equiv.refl _)))
    exact this
  have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (core_arithmetic_prop_lem_158 CoreArithmeticNs428 α₀ (Z := fun _ => ()) IsConvexMeasureExistsPred82)
    (Equiv.prodPUnit (∀ α, convexMeasureDef_696 D (Function.update N α₀ M α)))
  exact this

theorem matrix_linear_eq_lem_8256 {N : κ → ℕ} [∀ α, NeZero (N α)] (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 D (N α)) (α₀ : κ)
    {X : towerBound → convexMeasureDef_696 D (N α₀)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (IsAbsNePred CoreArithmeticNs428 α₀))) :
    MatrixLinearNs1134 fun o α => Function.update CoreArithmeticNs428 α₀ X α o := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.piSplitAt α₀ fun α => convexMeasureDef_696 D (N α)).symm
  convert h' using 1
  funext o α
  by_cases hα : α = α₀
  · subst hα
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hα, IsAbsNePred, Function.update_of_ne hα]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs3154
