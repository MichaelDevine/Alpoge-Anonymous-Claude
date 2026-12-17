import Statements.ZilberPinkHeights
import Proofs.Complex.ComplexMod18
import Proofs.MvPolynomial.MvpolyMatrixSubmodule51

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace SubgroupComplexNs7

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : aux_sym_6671.MatrixSumStruct n := ⟨L.c, L.alt, L.jac⟩
def auxDef_9528 (L : aux_sym_6671.MatrixSumStruct n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem aux_eq_lem_10792 (L : aux_sym_6671.MatrixSumStruct n) : toL (auxDef_9528 L) = L := rfl
theorem aux_eq_lem_4280 (L : ZilberPinkHeights.PureShimura.LieLattice n) : auxDef_9528 (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : AuxNs1671.aux_sym_2482 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def auxDef_2677 (D : AuxNs1671.aux_sym_2482 n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨auxDef_9528 D.L, D.w, D.u, D.deg, D.aux_sym_5619, D.low⟩
theorem aux_eq_lem_7699 (D : AuxNs1671.aux_sym_2482 n) : toD (auxDef_2677 D) = D := rfl
theorem aux_eq_lem_12107 (D : ZilberPinkHeights.MixedShimura.Datum n) : auxDef_2677 (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem aux_sym_8060 : ZilberPinkHeights.PureShimura.periodPoints L = aux_sym_6671.aux_sym_8060 (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = aux_sym_6671.aux_sym_94 (toL L) J₀ := rfl
theorem aux_sym_3558 : ZilberPinkHeights.PureShimura.complexDimension L J₀ = aux_sym_6671.aux_sym_3558 (toL L) J₀ := rfl
theorem aux_sym_2069 : ZilberPinkHeights.PureShimura.Special L J₀ Γ = aux_sym_6671.AuxNs5216 (toL L) J₀ Γ := rfl
theorem aux_eq_lem_7475 : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = aux_sym_6671.AuxNs2025 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = aux_sym_6671.aux_sym_223 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed aux_sym_6671.aux_sym_223
  rewrite [aux_eq_lem_7475 L J₀ Γ]
  exact rfl

theorem aux_eq_lem_5011 : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = aux_sym_6671.auxDef_14139 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety aux_sym_6671.auxDef_14139
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = aux_sym_6671.aux_decl_20 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains aux_sym_6671.aux_decl_20
  rewrite [aux_eq_lem_5011 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = aux_sym_6671.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension aux_sym_6671.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = aux_sym_6671.aux_sym_3781 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect aux_sym_6671.aux_sym_3781
  rewrite [aux_sym_2069 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem aux_eq_lem_13935 : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = aux_sym_6671.auxDef_1201 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal aux_sym_6671.auxDef_1201
  rewrite [aux_eq_lem_5011 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = aux_sym_4729.AuxNs5 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp aux_sym_4729.AuxNs5
  rewrite [aux_eq_lem_5011 L J₀ Γ]
  exact rfl

theorem aux_sym_5807 : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = aux_sym_4729.aux_sym_5807 (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = aux_sym_4729.AuxNs73 (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = aux_sym_4729.aux_sym_270 (toL L) := rfl
theorem aux_decl_946 : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = aux_sym_4729.submoduleDef_86 (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = aux_sym_4729.AuxNs317 := rfl
theorem aux_sym_10288 : ZilberPinkHeights.PureShimuraBounds.ackermannBound = aux_sym_4729.aux_sym_10288 := rfl

theorem aux_sym_8248 (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = aux_sym_4729.aux_sym_8248 k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, aux_sym_4729.aux_sym_8248]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, aux_sym_4729.aux_sym_8248, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = aux_sym_4729.aux_sym_1797 := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound aux_sym_4729.aux_sym_1797
  exact aux_sym_8248 _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = aux_sym_4729.aux_decl_194 (toL L) J₀ θ := rfl
theorem aux_decl_464 : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = aux_sym_4729.mvpolyComplexCoeffDef_13 (toL L) J₀ θ := rfl
theorem aux_eq_lem_14506 : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = aux_sym_4729.mvpolyComplexOptionDef_6 (toL L) J₀ θ := rfl

theorem complex_aux_7 (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ aux_sym_4729.MvpolyComplexCardStruct2 (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [aux_eq_lem_7475 L J₀ Γ] at f
    exact f
  · rewrite [aux_eq_lem_7475 L J₀ Γ]
    exact h.form

theorem aux_sym_3750 : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = aux_sym_4729.AuxNs1384 (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal aux_sym_4729.AuxNs1384
  rewrite [aux_eq_lem_13935 L J₀ Γ, comp L J₀ Γ, aux_decl_464 L J₀ θ, aux_sym_2069 L J₀ Γ, aux_decl_946 L J₀ Γ]
  exact rfl

theorem aux_eq_lem_1671 : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = aux_sym_4729.intermediateFieldComplexDef_2 (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound aux_sym_4729.intermediateFieldComplexDef_2
  rewrite [closed L J₀ Γ, aux_sym_3750 L J₀ Γ θ, aux_decl_464 L J₀ θ, fg]
  exact rfl

theorem aux_lem_15866 : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = aux_sym_4729.mvpolyAevalDef_99 (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights aux_sym_4729.mvpolyAevalDef_99
  rewrite [closed L J₀ Γ, aux_eq_lem_13935 L J₀ Γ, dim L J₀ Γ, aux_eq_lem_14506 L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (aux_sym_4729.MvpolyComplexCardStruct2 (toL L) J₀ θ (Γ ⊓ aux_sym_4729.aux_sym_5807 (toL L) J₀ M) (aux_sym_4729.aux_sym_10288 s) ζ ∧
      aux_sym_4729.intermediateFieldComplexDef_2 (toL L) J₀ θ Γ ζ (aux_sym_4729.aux_sym_1797 n (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s))) (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s)) ∧
      aux_sym_4729.mvpolyAevalDef_99 (toL L) J₀ θ Γ fun b => aux_sym_4729.aux_sym_10288^[12] (b + s)) := by
  rewrite [aux_eq_lem_1671 L J₀ Γ θ, aux_lem_15866 L J₀ Γ θ, om, aux_sym_10288, aux_sym_5807 L J₀]
  exact and_congr (complex_aux_7 L J₀ _ θ _ _) Iff.rfl

end pure

theorem aux_eq_lem_11593 : @ZilberPinkHeights.OptimalSubvarieties.Closed = @aux_sym_2832.aux_sym_223 := rfl
theorem aux_eq_lem_2493 : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @aux_sym_2832.auxDef_14139 := rfl
theorem aux_eq_lem_15036 : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @aux_sym_2832.auxDef_1201 := rfl

section aux_sym_10858
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem aux_eq_lem_15333 : ZilberPinkHeights.MixedShimura.periodPoints D = AuxNs1671.aux_sym_8060 (toD D) := rfl
theorem aux_eq_lem_2284 : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = AuxNs1671.aux_sym_94 (toD D) μ₀ := rfl
theorem aux_eq_lem_3981 : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = AuxNs1671.aux_sym_3558 (toD D) μ₀ := rfl
theorem aux_eq_lem_15387 : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = AuxNs1671.AuxNs326 (toD D) μ₀ Γ := rfl
theorem aux_eq_lem_15130 : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = AuxNs1671.AuxNs5216 (toD D) μ₀ Γ := rfl
theorem aux_eq_lem_5109 : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = AuxNs1671.AuxNs2025 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem aux_decl_776 : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = AuxNs1671.aux_sym_4531 (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms AuxNs1671.aux_sym_4531
  rewrite [aux_eq_lem_5109 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_7024 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = AuxNs5875.aux_sym_4123 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin AuxNs5875.aux_sym_4123
  rewrite [aux_decl_776 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_15164 : ZilberPinkHeights.MixedShimura.forms D μ₀ = AuxNs1671.aux_sym_4531 (toD D) μ₀ := funext fun Γ => aux_decl_776 D μ₀ Γ
theorem aux_eq_lem_2859 : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = AuxNs5875.aux_sym_4123 (toD D) μ₀ := funext fun Γ => aux_eq_lem_7024 D μ₀ Γ
theorem aux_eq_lem_6555 : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = AuxNs5875.AuxNs73 (toD D) μ₀ Γ := rfl
theorem aux_eq_lem_7867 : ZilberPinkHeights.MixedShimuraBounds.Small D = AuxNs5875.aux_sym_270 (toD D) := rfl
theorem aux_eq_lem_8343 : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = AuxNs5875.Q.aux_sym_10288 := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem aux_eq_lem_5138 : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = AuxNs5875.Q.mvpolyComplexOptionDef_6 (toD D) μ₀ θ := rfl
theorem aux_eq_lem_15549 : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = AuxNs5875.Q.auxDef_147 (toD D) μ₀ Γ θ := rfl

theorem aux_eq_lem_470 : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = AuxNs5875.Q.auxDef_7968 (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost AuxNs5875.Q.auxDef_7968
  rewrite [aux_eq_lem_15164 D μ₀, aux_eq_lem_2859 D μ₀, aux_eq_lem_5138 D μ₀ θ]
  exact rfl

theorem aux_iff_lem_2011 [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ AuxNs5875.Q.AuxNs400 (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [aux_eq_lem_5109 D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [aux_decl_776 D μ₀ Γ] at f
    exact f
  · rewrite [aux_eq_lem_5109 D μ₀ Γ]
    exact h.form
  · rewrite [aux_decl_776 D μ₀ Γ]
    exact h.cl

theorem aux_lem_26036 [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (AuxNs5875.AuxNs73 (toD D) μ₀ Γ (AuxNs5875.Q.aux_sym_10288 s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      AuxNs5875.Q.AuxNs400 (toD D) μ₀ Γ θ (AuxNs5875.Q.aux_sym_10288 s) ∧
      AuxNs5875.Q.auxDef_147 (toD D) μ₀ Γ θ (fun ω => AuxNs5875.Q.aux_sym_10288 (ω + s)) ∧
      AuxNs5875.Q.auxDef_7968 (toD D) μ₀ Γ θ fun b => AuxNs5875.Q.aux_sym_10288 (b + s)) := by
  rewrite [aux_eq_lem_6555 D μ₀ Γ, aux_eq_lem_15549 D μ₀ Γ θ, aux_eq_lem_470 D μ₀ Γ θ, aux_eq_lem_8343]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (aux_iff_lem_2011 D μ₀ Γ θ _) Iff.rfl))

end aux_sym_10858

def complexDef_632 : Prop := aux_sym_4729.AuxNs366 fun {n} L J₀ M s => ∀ Γ, aux_sym_4729.AuxNs73 L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → aux_sym_6671.aux_sym_2504 L J₀ → ℂ), ∃ ζ,
    aux_sym_4729.MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_4729.aux_sym_5807 L J₀ M) (aux_sym_4729.aux_sym_10288 s) ζ ∧
      aux_sym_4729.intermediateFieldComplexDef_2 L J₀ θ Γ ζ (aux_sym_4729.aux_sym_1797 n (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s))) (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s)) ∧
      aux_sym_4729.mvpolyAevalDef_99 L J₀ θ Γ fun b => aux_sym_4729.aux_sym_10288^[12] (b + s)

def complexDef_261 : Prop := aux_sym_4729.AuxNs366 fun {n} L J₀ M s => ∀ Γ, aux_sym_4729.AuxNs73 L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → aux_sym_6671.aux_sym_2504 L J₀ → ℂ) ζ, aux_sym_4729.MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_4729.aux_sym_5807 L J₀ M) s ζ → ∃ ξ,
    aux_sym_4729.MvpolyComplexCardStruct2 L J₀ θ (Γ ⊓ aux_sym_4729.aux_sym_5807 L J₀ M) (aux_sym_4729.aux_sym_10288 s) ξ ∧
      aux_sym_4729.intermediateFieldComplexDef_2 L J₀ θ Γ ξ (aux_sym_4729.aux_sym_1797 n (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s))) (aux_sym_4729.aux_sym_10288 (aux_sym_4729.aux_sym_10288 s)) ∧
      aux_sym_4729.mvpolyAevalDef_99 L J₀ θ Γ fun b => aux_sym_4729.aux_sym_10288^[12] (b + s)

theorem aux_lem_2275 (h : aux_sym_4729.complexDef_507) : complexDef_632 := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem aux_lem_12313 (h : aux_sym_4729.complexDef_559) : complexDef_261 := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem aux_iff_lem_1153 : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ complexDef_632 :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (auxDef_9528 L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (auxDef_9528 L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem aux_iff_lem_1411 : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ complexDef_261 :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (auxDef_9528 L) J₀ M s a b c d e Γ i r θ ζ ((complex_aux_7 (auxDef_9528 L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (auxDef_9528 L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((complex_aux_7 L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem aux_sym_10858 : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ AuxNs5875.Q.AuxNs1028 :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (auxDef_2677 D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (aux_lem_26036 (auxDef_2677 D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (aux_lem_26036 D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ complexDef_632 ∧ complexDef_261 ∧ AuxNs5875.Q.AuxNs1028 :=
  and_congr aux_iff_lem_1153 (and_congr aux_iff_lem_1411 aux_sym_10858)

theorem of (a : aux_sym_4729.complexDef_507) (b : aux_sym_4729.complexDef_559) (c : AuxNs5875.Q.AuxNs1028) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨aux_lem_2275 a, aux_lem_12313 b, c⟩

end SubgroupComplexNs7
