import Statements.ZilberPinkConjecture
import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.MatrixLinear.MixedShimuraBoundsAbelianHeightsNs252

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace CoreArithmeticPureNs

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : PureShimura.MatrixMatrixSumStruct n := ⟨L.c, L.alt, L.jac⟩
def coreArithmeticDef_1992 (L : PureShimura.MatrixMatrixSumStruct n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem core_arithmetic_eq_lem_16698 (L : PureShimura.MatrixMatrixSumStruct n) : toL (coreArithmeticDef_1992 L) = L := rfl
theorem core_arithmetic_eq_lem_6490 (L : ZilberPinkConjecture.PureShimura.LieLattice n) : coreArithmeticDef_1992 (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : MixedShimura.SchemesCurvesNs262 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def coreArithmeticDef_596 (D : MixedShimura.SchemesCurvesNs262 n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨coreArithmeticDef_1992 D.L, D.w, D.u, D.deg, D.cen, D.low⟩
theorem core_arithmetic_eq_lem_11988 (D : MixedShimura.SchemesCurvesNs262 n) : toD (coreArithmeticDef_596 D) = D := rfl
theorem core_arithmetic_eq_lem_18742 (D : ZilberPinkConjecture.MixedShimura.Datum n) : coreArithmeticDef_596 (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem matrix_linear_nonempty_lem_12 : ZilberPinkConjecture.PureShimura.periodPoints L = PureShimura.matrix_linear_nonempty_lem_12 (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (toL L) J₀ := rfl
theorem matrixLinearDef_510 : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = PureShimura.matrixLinearDef_510 (toL L) J₀ := rfl
theorem artin_galois_prop_lem_664 : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = PureShimura.SchemesCurvesGaloisNs (toL L) J₀ Γ := rfl
theorem mvpolyPolyDef_276 : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = PureShimura.WittSubspaceNs904 (toL L) J₀ Γ := rfl
theorem core_arithmetic_eq_lem_11634 : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = PureShimura.IsForm (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = PureShimura.Closed2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed PureShimura.Closed2
  rewrite [core_arithmetic_eq_lem_11634 L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_7748 : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = PureShimura.Subvariety (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety PureShimura.Subvariety
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = PureShimura.chains_2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains PureShimura.chains_2
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = PureShimura.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension PureShimura.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = PureShimura.defect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect PureShimura.defect
  rewrite [mvpolyPolyDef_276 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_21638 : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = PureShimura.Optimal (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal PureShimura.Optimal
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_20358 : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = PureShimura.Atypical (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical PureShimura.Atypical
  rewrite [mvpolyPolyDef_276 L J₀ Γ, core_arithmetic_eq_lem_7748 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_20230 : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = PureShimura.AtypFinite (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite PureShimura.AtypFinite
  rewrite [mvpolyPolyDef_276 L J₀ Γ, core_arithmetic_eq_lem_7748 L J₀ Γ, core_arithmetic_eq_lem_20358 L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = PureShimura.WellDefined (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined PureShimura.WellDefined
  rewrite [mvpolyPolyDef_276 L J₀ Γ, core_arithmetic_eq_lem_7748 L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds.Comp2 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp PureShimuraBounds.Comp2
  rewrite [core_arithmetic_eq_lem_7748 L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = PureShimuraBounds.CutOutInWeight (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight PureShimuraBounds.CutOutInWeight
  rewrite [core_arithmetic_eq_lem_11634 L J₀ Γ]
  exact rfl

theorem abs_eq_lem_956 : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = PureShimuraBounds.OptimalBound (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound PureShimuraBounds.OptimalBound
  rewrite [closed L J₀ Γ, cut L J₀ Γ, core_arithmetic_eq_lem_21638 L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem abs_eq_lem_50 :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (PureShimura.WellDefined (toL L) J₀ Γ ∧
      (∀ V, PureShimura.Subvariety (toL L) J₀ Γ V → {W | PureShimura.Optimal (toL L) J₀ Γ V W}.Finite) ∧
        PureShimura.AtypFinite (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, core_arithmetic_eq_lem_7748 L J₀ Γ, core_arithmetic_eq_lem_21638 L J₀ Γ, core_arithmetic_eq_lem_20230 L J₀ Γ]
  exact rfl

end pure

theorem core_arithmetic_eq_lem_17956 : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @OptimalSubvarieties.Closed2 := rfl
theorem core_arithmetic_eq_lem_3648 : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @OptimalSubvarieties.Subvariety := rfl
theorem core_arithmetic_eq_lem_23278 : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @OptimalSubvarieties.Optimal := rfl
theorem core_arithmetic_eq_lem_19736 : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @OptimalSubvarieties.ZilberPinkHolds := rfl

section absDef_574
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem core_arithmetic_eq_lem_23776 : ZilberPinkConjecture.MixedShimura.periodPoints D = MixedShimura.matrix_linear_nonempty_lem_12 (toD D) := rfl
theorem core_arithmetic_eq_lem_3356 : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (toD D) μ₀ := rfl
theorem core_arithmetic_eq_lem_6036 : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = MixedShimura.matrixLinearDef_510 (toD D) μ₀ := rfl
theorem core_arithmetic_eq_lem_23874 : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura.SchemesCurvesGaloisNs (toD D) μ₀ Γ := rfl
theorem core_arithmetic_eq_lem_23404 : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = MixedShimura.WittSubspaceNs904 (toD D) μ₀ Γ := rfl
theorem core_arithmetic_eq_lem_7896 : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = MixedShimura.IsForm (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem IsMatrixAbsSumExistsPred4 : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = MixedShimura.forms (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms MixedShimura.forms
  rewrite [core_arithmetic_eq_lem_7896 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_20952 : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = MixedShimuraBounds.formsLe (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe MixedShimuraBounds.formsLe
  rewrite [core_arithmetic_eq_lem_7896 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_19388 : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = MixedShimuraBounds.CutOutInWeight (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight MixedShimuraBounds.CutOutInWeight
  rewrite [core_arithmetic_eq_lem_20952 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_10908 : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = MixedShimuraBounds.OptimalWithin (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin MixedShimuraBounds.OptimalWithin
  rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_21068 : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = MixedShimuraBounds.Comp2 (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp MixedShimuraBounds.Comp2
  rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ]
  exact rfl

theorem core_arithmetic_eq_lem_10768 : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = MixedShimuraBounds.OptimalBound (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound MixedShimuraBounds.OptimalBound
  rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ, core_arithmetic_eq_lem_19388 D μ₀ Γ, core_arithmetic_eq_lem_10908 D μ₀ Γ, core_arithmetic_eq_lem_21068 D μ₀ Γ]
  exact rfl

theorem finrank_eq_lem_270 :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    OptimalSubvarieties.ZilberPinkHolds (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (toD D) μ₀) (MixedShimura.forms (toD D) μ₀ Γ) (MixedShimura.WittSubspaceNs904 (toD D) μ₀ Γ) (MixedShimura.Eqv (toD D) Γ)
      (MixedShimura.matrixLinearDef_510 (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [IsMatrixAbsSumExistsPred4 D μ₀ Γ, core_arithmetic_eq_lem_23404 D μ₀ Γ, core_arithmetic_eq_lem_3356 D μ₀, core_arithmetic_eq_lem_6036 D μ₀, core_arithmetic_eq_lem_19736]
  exact rfl

end absDef_574

theorem core_arithmetic_iff_lem_276 : ZilberPinkConjecture.PureShimura.ZilberPink ↔ PureShimura.ZilberPink :=
  ⟨fun h n L J₀ Γ a b => (abs_eq_lem_50 (coreArithmeticDef_1992 L) J₀ Γ).mp (h n (coreArithmeticDef_1992 L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (abs_eq_lem_50 L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem core_arithmetic_iff_lem_576 : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ MixedShimura.ZilberPink :=
  ⟨fun h n D μ₀ Γ a b => (finrank_eq_lem_270 (coreArithmeticDef_596 D) μ₀ Γ).mp (h n (coreArithmeticDef_596 D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (finrank_eq_lem_270 D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem core_arithmetic_iff_lem_110 : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ PureShimuraBounds.EffectiveBound :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (abs_eq_lem_956 (coreArithmeticDef_1992 L) J₀ Γ) _).mp (h n (coreArithmeticDef_1992 L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (abs_eq_lem_956 L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem core_arithmetic_iff_lem_380 : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ MixedShimuraBounds.EffectiveBound :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (core_arithmetic_eq_lem_10768 (coreArithmeticDef_596 D) μ₀ Γ) _).mp (h n (coreArithmeticDef_596 D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (core_arithmetic_eq_lem_10768 D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound :=
  and_congr core_arithmetic_iff_lem_276 (and_congr core_arithmetic_iff_lem_576 (and_congr core_arithmetic_iff_lem_110 core_arithmetic_iff_lem_380))

end CoreArithmeticPureNs
