import Statements.ZilberPinkConjecture
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix26
import Proofs.Matrix.MatrixSubmoduleSubgroup6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace FinrankSubgroupNs

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : aux_sym_6671.MatrixSumStruct n := ⟨L.c, L.alt, L.jac⟩
def auxDef_9528 (L : aux_sym_6671.MatrixSumStruct n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem aux_eq_lem_10792 (L : aux_sym_6671.MatrixSumStruct n) : toL (auxDef_9528 L) = L := rfl
theorem aux_eq_lem_4280 (L : ZilberPinkConjecture.PureShimura.LieLattice n) : auxDef_9528 (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : AuxNs1671.aux_sym_2482 n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def auxDef_2677 (D : AuxNs1671.aux_sym_2482 n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨auxDef_9528 D.L, D.w, D.u, D.deg, D.aux_sym_5619, D.low⟩
theorem aux_eq_lem_7699 (D : AuxNs1671.aux_sym_2482 n) : toD (auxDef_2677 D) = D := rfl
theorem aux_eq_lem_12107 (D : ZilberPinkConjecture.MixedShimura.Datum n) : auxDef_2677 (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem aux_sym_8060 : ZilberPinkConjecture.PureShimura.periodPoints L = aux_sym_6671.aux_sym_8060 (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = aux_sym_6671.aux_sym_94 (toL L) J₀ := rfl
theorem aux_sym_3558 : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = aux_sym_6671.aux_sym_3558 (toL L) J₀ := rfl
theorem aux_lem_6717 : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = aux_sym_6671.AuxNs326 (toL L) J₀ Γ := rfl
theorem aux_sym_2069 : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = aux_sym_6671.AuxNs5216 (toL L) J₀ Γ := rfl
theorem aux_eq_lem_7475 : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = aux_sym_6671.AuxNs2025 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = aux_sym_6671.aux_sym_223 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed aux_sym_6671.aux_sym_223
  rewrite [aux_eq_lem_7475 L J₀ Γ]
  exact rfl

theorem aux_eq_lem_5011 : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = aux_sym_6671.auxDef_14139 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety aux_sym_6671.auxDef_14139
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = aux_sym_6671.aux_decl_20 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains aux_sym_6671.aux_decl_20
  rewrite [aux_eq_lem_5011 L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = aux_sym_6671.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension aux_sym_6671.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = aux_sym_6671.aux_sym_3781 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect aux_sym_6671.aux_sym_3781
  rewrite [aux_sym_2069 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem aux_eq_lem_13935 : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = aux_sym_6671.auxDef_1201 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal aux_sym_6671.auxDef_1201
  rewrite [aux_eq_lem_5011 L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem aux_eq_lem_13114 : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = aux_sym_6671.auxDef_552 (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical aux_sym_6671.auxDef_552
  rewrite [aux_sym_2069 L J₀ Γ, aux_eq_lem_5011 L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem aux_eq_lem_13039 : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = aux_sym_6671.auxDef_13087 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite aux_sym_6671.auxDef_13087
  rewrite [aux_sym_2069 L J₀ Γ, aux_eq_lem_5011 L J₀ Γ, aux_eq_lem_13114 L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = aux_sym_6671.auxDef_3 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined aux_sym_6671.auxDef_3
  rewrite [aux_sym_2069 L J₀ Γ, aux_eq_lem_5011 L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = aux_sym_4729.AuxNs5 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp aux_sym_4729.AuxNs5
  rewrite [aux_eq_lem_5011 L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = aux_sym_4729.AuxNs200 (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight aux_sym_4729.AuxNs200
  rewrite [aux_eq_lem_7475 L J₀ Γ]
  exact rfl

theorem aux_eq_lem_10431 : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = aux_sym_4729.AuxNs6479 (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound aux_sym_4729.AuxNs6479
  rewrite [closed L J₀ Γ, cut L J₀ Γ, aux_eq_lem_13935 L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem aux_lem_924 :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (aux_sym_6671.auxDef_3 (toL L) J₀ Γ ∧
      (∀ V, aux_sym_6671.auxDef_14139 (toL L) J₀ Γ V → {W | aux_sym_6671.auxDef_1201 (toL L) J₀ Γ V W}.Finite) ∧
        aux_sym_6671.auxDef_13087 (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, aux_eq_lem_5011 L J₀ Γ, aux_eq_lem_13935 L J₀ Γ, aux_eq_lem_13039 L J₀ Γ]
  exact rfl

end pure

theorem aux_eq_lem_11593 : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @aux_sym_2832.aux_sym_223 := rfl
theorem aux_eq_lem_2493 : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @aux_sym_2832.auxDef_14139 := rfl
theorem aux_eq_lem_15036 : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @aux_sym_2832.auxDef_1201 := rfl
theorem aux_eq_lem_12716 : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @aux_sym_2832.AuxNs6434 := rfl

section aux_sym_10858
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem aux_eq_lem_15333 : ZilberPinkConjecture.MixedShimura.periodPoints D = AuxNs1671.aux_sym_8060 (toD D) := rfl
theorem aux_eq_lem_2284 : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = AuxNs1671.aux_sym_94 (toD D) μ₀ := rfl
theorem aux_eq_lem_3981 : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = AuxNs1671.aux_sym_3558 (toD D) μ₀ := rfl
theorem aux_eq_lem_15387 : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = AuxNs1671.AuxNs326 (toD D) μ₀ Γ := rfl
theorem aux_eq_lem_15130 : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = AuxNs1671.AuxNs5216 (toD D) μ₀ Γ := rfl
theorem aux_eq_lem_5109 : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = AuxNs1671.AuxNs2025 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem aux_decl_776 : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = AuxNs1671.aux_sym_4531 (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms AuxNs1671.aux_sym_4531
  rewrite [aux_eq_lem_5109 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_13505 : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = AuxNs5875.complexFinsetSumDef_3 (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe AuxNs5875.complexFinsetSumDef_3
  rewrite [aux_eq_lem_5109 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_12517 : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = AuxNs5875.AuxNs200 (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight AuxNs5875.AuxNs200
  rewrite [aux_eq_lem_13505 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_7024 : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = AuxNs5875.aux_sym_4123 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin AuxNs5875.aux_sym_4123
  rewrite [aux_decl_776 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_13560 : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = AuxNs5875.AuxNs5 (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp AuxNs5875.AuxNs5
  rewrite [aux_decl_776 D μ₀ Γ]
  exact rfl

theorem aux_eq_lem_6932 : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = AuxNs5875.AuxNs6479 (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound AuxNs5875.AuxNs6479
  rewrite [aux_decl_776 D μ₀ Γ, aux_eq_lem_12517 D μ₀ Γ, aux_eq_lem_7024 D μ₀ Γ, aux_eq_lem_13560 D μ₀ Γ]
  exact rfl

theorem aux_lem_26036 :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    aux_sym_2832.AuxNs6434 (AuxNs1671.aux_sym_94 (toD D) μ₀) (AuxNs1671.aux_sym_4531 (toD D) μ₀ Γ) (AuxNs1671.AuxNs5216 (toD D) μ₀ Γ) (AuxNs1671.Eqv (toD D) Γ)
      (AuxNs1671.aux_sym_3558 (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [aux_decl_776 D μ₀ Γ, aux_eq_lem_15130 D μ₀ Γ, aux_eq_lem_2284 D μ₀, aux_eq_lem_3981 D μ₀, aux_eq_lem_12716]
  exact rfl

end aux_sym_10858

theorem aux_iff_lem_505 : ZilberPinkConjecture.PureShimura.ZilberPink ↔ aux_sym_6671.auxDef_11364 :=
  ⟨fun h n L J₀ Γ a b => (aux_lem_924 (auxDef_9528 L) J₀ Γ).mp (h n (auxDef_9528 L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (aux_lem_924 L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem aux_iff_lem_1127 : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ AuxNs1671.auxDef_11364 :=
  ⟨fun h n D μ₀ Γ a b => (aux_lem_26036 (auxDef_2677 D) μ₀ Γ).mp (h n (auxDef_2677 D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (aux_lem_26036 D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem aux_iff_lem_197 : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ aux_sym_4729.auxDef_3690 :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (aux_eq_lem_10431 (auxDef_9528 L) J₀ Γ) _).mp (h n (auxDef_9528 L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (aux_eq_lem_10431 L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem aux_iff_lem_693 : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ AuxNs5875.auxDef_3690 :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (aux_eq_lem_6932 (auxDef_2677 D) μ₀ Γ) _).mp (h n (auxDef_2677 D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (aux_eq_lem_6932 D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ aux_sym_6671.auxDef_11364 ∧ AuxNs1671.auxDef_11364 ∧ aux_sym_4729.auxDef_3690 ∧ AuxNs5875.auxDef_3690 :=
  and_congr aux_iff_lem_505 (and_congr aux_iff_lem_1127 (and_congr aux_iff_lem_197 aux_iff_lem_693))

end FinrankSubgroupNs
