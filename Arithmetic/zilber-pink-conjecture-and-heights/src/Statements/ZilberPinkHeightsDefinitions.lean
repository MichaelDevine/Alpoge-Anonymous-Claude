import Statements.ZilberPinkHeights
import Proofs.CoreArithmetic.PureShimuraBoundsCoreArithmeticExists
import Proofs.MatrixLinear.QMatrixLinearNs466

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace CoreArithmeticPureNs2

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : PureShimura.MatrixMatrixSumStruct n := ⟨L.c, L.alt, L.jac⟩
def coreArithmeticDef_1992 (L : PureShimura.MatrixMatrixSumStruct n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem core_arithmetic_eq_lem_16698 (L : PureShimura.MatrixMatrixSumStruct n) : toL (coreArithmeticDef_1992 L) = L := rfl
theorem core_arithmetic_eq_lem_6490 (L : ZilberPinkHeights.PureShimura.LieLattice n) : coreArithmeticDef_1992 (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : MixedShimura.SchemesCurvesNs262 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def coreArithmeticDef_596 (D : MixedShimura.SchemesCurvesNs262 n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨coreArithmeticDef_1992 D.L, D.w, D.u, D.deg, D.cen, D.low⟩
theorem core_arithmetic_eq_lem_11988 (D : MixedShimura.SchemesCurvesNs262 n) : toD (coreArithmeticDef_596 D) = D := rfl
theorem core_arithmetic_eq_lem_18742 (D : ZilberPinkHeights.MixedShimura.Datum n) : coreArithmeticDef_596 (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem matrix_linear_nonempty_lem_12 : ZilberPinkHeights.PureShimura.periodPoints L = PureShimura.matrix_linear_nonempty_lem_12 (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (toL L) J₀ := rfl
theorem matrixLinearDef_510 : ZilberPinkHeights.PureShimura.complexDimension L J₀ = PureShimura.matrixLinearDef_510 (toL L) J₀ := rfl
theorem mvpolyPolyDef_276 : ZilberPinkHeights.PureShimura.Special L J₀ Γ = PureShimura.WittSubspaceNs904 (toL L) J₀ Γ := rfl
theorem core_arithmetic_eq_lem_11634 : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = PureShimura.IsForm (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = PureShimura.Closed2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed PureShimura.Closed2
  rewrite [core_arithmetic_eq_lem_11634 L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_7748 : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = PureShimura.Subvariety (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety PureShimura.Subvariety
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = PureShimura.chains_2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains PureShimura.chains_2
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = PureShimura.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension PureShimura.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = PureShimura.defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect PureShimura.defect
  rewrite [mvpolyPolyDef_276 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_21638 : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = PureShimura.Optimal (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal PureShimura.Optimal
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds.Comp2 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp PureShimuraBounds.Comp2
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_of_matrix_lem_476 : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = PureShimuraBounds.WittSubspaceNs16 (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = PureShimuraBounds.ConvexMeasurePermNs (toL L) := rfl
theorem diff_prop_of_deriv_lem_2 : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = PureShimuraBounds.IsSubmoduleAbsExistsPred56 (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = PureShimuraBounds.FinitelyGeneratedOfDegree := rfl
theorem ackermannBound : ZilberPinkHeights.PureShimuraBounds.ackermannBound = PureShimuraBounds.ackermannBound := rfl

theorem absDef_436 (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = PureShimuraBounds.absDef_436 k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds.absDef_436]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds.absDef_436, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = PureShimuraBounds.towerBound := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound PureShimuraBounds.towerBound
  exact absDef_436 _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = PureShimuraBounds.cone_2 (toL L) J₀ θ := rfl
theorem IsAbsExistsPred16 : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = PureShimuraBounds.IsMvpolyPolyCoeffExistsPred22 (toL L) J₀ θ := rfl
theorem core_arithmetic_iff_lem_922 : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = PureShimuraBounds.IsMvpolyPolyAbsExistsPred52 (toL L) J₀ θ := rfl

theorem mvpolyPolyDef_1368 (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ PureShimuraBounds.MvpolyPolyStruct254 (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [core_arithmetic_eq_lem_11634 L J₀ Γ] at f
    exact f
  · rewrite [core_arithmetic_eq_lem_11634 L J₀ Γ]
    exact h.form

theorem abs_sum_le_of_matrix_det_lem : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = PureShimuraBounds.FewOptimal (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal PureShimuraBounds.FewOptimal
  rewrite [core_arithmetic_eq_lem_21638 L J₀ Γ, comp L J₀ Γ, IsAbsExistsPred16 L J₀ θ, mvpolyPolyDef_276 L J₀ Γ, diff_prop_of_deriv_lem_2 L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_2408 : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = PureShimuraBounds.ModelBound (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound PureShimuraBounds.ModelBound
  rewrite [closed L J₀ Γ, abs_sum_le_of_matrix_det_lem L J₀ Γ θ, IsAbsExistsPred16 L J₀ θ, fg]
  exact rfl

theorem polynomial_rings_eq_lem_3504 : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = PureShimuraBounds.OptimalHeights (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights PureShimuraBounds.OptimalHeights
  rewrite [closed L J₀ Γ, core_arithmetic_eq_lem_21638 L J₀ Γ, dim L J₀ Γ, core_arithmetic_iff_lem_922 L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (PureShimuraBounds.MvpolyPolyStruct254 (toL L) J₀ θ (Γ ⊓ PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 (toL L) J₀ M) (PureShimuraBounds.ackermannBound s) ζ ∧
      PureShimuraBounds.ModelBound (toL L) J₀ θ Γ ζ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights (toL L) J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)) := by
  rewrite [core_arithmetic_eq_lem_2408 L J₀ Γ θ, polynomial_rings_eq_lem_3504 L J₀ Γ θ, om, ackermannBound, core_arithmetic_eq_of_matrix_lem_476 L J₀]
  exact and_congr (mvpolyPolyDef_1368 L J₀ _ θ _ _) Iff.rfl

end pure

theorem core_arithmetic_eq_lem_17956 : @ZilberPinkHeights.OptimalSubvarieties.Closed = @OptimalSubvarieties.Closed2 := rfl
theorem core_arithmetic_eq_lem_3648 : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @OptimalSubvarieties.Subvariety := rfl
theorem core_arithmetic_eq_lem_23278 : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @OptimalSubvarieties.Optimal := rfl

section absDef_574
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem core_arithmetic_eq_lem_23776 : ZilberPinkHeights.MixedShimura.periodPoints D = MixedShimura.matrix_linear_nonempty_lem_12 (toD D) := rfl
theorem core_arithmetic_eq_lem_3356 : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (toD D) μ₀ := rfl
theorem core_arithmetic_eq_lem_6036 : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = MixedShimura.matrixLinearDef_510 (toD D) μ₀ := rfl
theorem core_arithmetic_eq_lem_23874 : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura.SchemesCurvesGaloisNs (toD D) μ₀ Γ := rfl
theorem core_arithmetic_eq_lem_23404 : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = MixedShimura.WittSubspaceNs904 (toD D) μ₀ Γ := rfl
theorem core_arithmetic_eq_lem_7896 : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = MixedShimura.IsForm (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem IsMatrixAbsSumExistsPred4 : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = MixedShimura.forms (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms MixedShimura.forms
  rewrite [core_arithmetic_eq_lem_7896 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_10908 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin MixedShimuraBounds.OptimalWithin
  rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_23450 : ZilberPinkHeights.MixedShimura.forms D μ₀ = MixedShimura.forms (toD D) μ₀ := funext fun Γ => IsMatrixAbsSumExistsPred4 D μ₀ Γ
theorem core_arithmetic_eq_lem_4176 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ := funext fun Γ => core_arithmetic_eq_lem_10908 D μ₀ Γ
theorem core_arithmetic_eq_lem_10208 : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = MixedShimuraBounds.WittSubspaceNs16 (toD D) μ₀ Γ := rfl
theorem core_arithmetic_eq_lem_12226 : ZilberPinkHeights.MixedShimuraBounds.Small D = MixedShimuraBounds.ConvexMeasurePermNs (toD D) := rfl
theorem core_arithmetic_eq_lem_12962 : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = MixedShimuraBounds.Q.ackermannBound := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem core_arithmetic_eq_lem_7948 : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = MixedShimuraBounds.Q.IsMvpolyPolyAbsExistsPred52 (toD D) μ₀ θ := rfl
theorem core_arithmetic_eq_lem_24152 : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = MixedShimuraBounds.Q.IsSubmoduleAbsExistsPred (toD D) μ₀ Γ θ := rfl

theorem core_arithmetic_iff_lem_38 : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = MixedShimuraBounds.Q.HeightsAtMost (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost MixedShimuraBounds.Q.HeightsAtMost
  rewrite [core_arithmetic_eq_lem_23450 D μ₀, core_arithmetic_eq_lem_4176 D μ₀, core_arithmetic_eq_lem_7948 D μ₀ θ]
  exact rfl

theorem card_iff_lem_54 [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ MixedShimuraBounds.Q.ArtinGaloisNs80 (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [core_arithmetic_eq_lem_7896 D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ] at f
    exact f
  · rewrite [core_arithmetic_eq_lem_7896 D μ₀ Γ]
    exact h.form
  · rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ]
    exact h.cl

theorem finrank_eq_lem_270 [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (MixedShimuraBounds.WittSubspaceNs16 (toD D) μ₀ Γ (MixedShimuraBounds.Q.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      MixedShimuraBounds.Q.ArtinGaloisNs80 (toD D) μ₀ Γ θ (MixedShimuraBounds.Q.ackermannBound s) ∧
      MixedShimuraBounds.Q.IsSubmoduleAbsExistsPred (toD D) μ₀ Γ θ (fun ω => MixedShimuraBounds.Q.ackermannBound (ω + s)) ∧
      MixedShimuraBounds.Q.HeightsAtMost (toD D) μ₀ Γ θ fun b => MixedShimuraBounds.Q.ackermannBound (b + s)) := by
  rewrite [core_arithmetic_eq_lem_10208 D μ₀ Γ, core_arithmetic_eq_lem_24152 D μ₀ Γ θ, core_arithmetic_iff_lem_38 D μ₀ Γ θ, core_arithmetic_eq_lem_12962]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (card_iff_lem_54 D μ₀ Γ θ _) Iff.rfl))

end absDef_574

def ModelHeights : Prop := PureShimuraBounds.CoreArithmeticNs186 fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds.WittSubspaceNs16 L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → PureShimura.MatrixLinearNs718 L J₀ → ℂ), ∃ ζ,
    PureShimuraBounds.MvpolyPolyStruct254 L J₀ θ (Γ ⊓ PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (PureShimuraBounds.ackermannBound s) ζ ∧
      PureShimuraBounds.ModelBound L J₀ θ Γ ζ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)

def AnyModelBounds : Prop := PureShimuraBounds.CoreArithmeticNs186 fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds.WittSubspaceNs16 L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → PureShimura.MatrixLinearNs718 L J₀ → ℂ) ζ, PureShimuraBounds.MvpolyPolyStruct254 L J₀ θ (Γ ⊓ PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J₀ M) s ζ → ∃ ξ,
    PureShimuraBounds.MvpolyPolyStruct254 L J₀ θ (Γ ⊓ PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J₀ M) (PureShimuraBounds.ackermannBound s) ξ ∧
      PureShimuraBounds.ModelBound L J₀ θ Γ ξ (PureShimuraBounds.towerBound n (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s))) (PureShimuraBounds.ackermannBound (PureShimuraBounds.ackermannBound s)) ∧
      PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => PureShimuraBounds.ackermannBound^[12] (b + s)

theorem core_arithmetic_eq_lem_1628 (h : PureShimuraBounds.IsPolynomialRingsExistsPred402) : ModelHeights := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem core_arithmetic_eq_lem_9520 (h : PureShimuraBounds.IsCoreArithmeticExistsPred456) : AnyModelBounds := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem core_arithmetic_iff_lem_580 : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ ModelHeights :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (coreArithmeticDef_1992 L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (coreArithmeticDef_1992 L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem core_arithmetic_iff_lem_712 : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ AnyModelBounds :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (coreArithmeticDef_1992 L) J₀ M s a b c d e Γ i r θ ζ ((mvpolyPolyDef_1368 (coreArithmeticDef_1992 L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (coreArithmeticDef_1992 L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((mvpolyPolyDef_1368 L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem absDef_574 : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ MixedShimuraBounds.Q.Heights :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (coreArithmeticDef_596 D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (finrank_eq_lem_270 (coreArithmeticDef_596 D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (finrank_eq_lem_270 D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ ModelHeights ∧ AnyModelBounds ∧ MixedShimuraBounds.Q.Heights :=
  and_congr core_arithmetic_iff_lem_580 (and_congr core_arithmetic_iff_lem_712 absDef_574)

theorem of (a : PureShimuraBounds.IsPolynomialRingsExistsPred402) (b : PureShimuraBounds.IsCoreArithmeticExistsPred456) (c : MixedShimuraBounds.Q.Heights) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨core_arithmetic_eq_lem_1628 a, core_arithmetic_eq_lem_9520 b, c⟩

end CoreArithmeticPureNs2
