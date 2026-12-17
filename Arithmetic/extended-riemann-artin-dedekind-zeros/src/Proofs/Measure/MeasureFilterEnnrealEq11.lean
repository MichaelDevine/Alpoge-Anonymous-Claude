module

public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R] {M N P : aux_sym_3844.{u} R}
open aux_sym_10020
section h_step_32092
variable (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h : ∀ A : M.Sub Unit, aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_6360 A)
@[simp] theorem aux_eq_lem_13902 (x : M.F) (a : ℝ) : (aux_decl_926 φ h x).step a = φ.app Unit (x.step a) := rfl
theorem aux_lem_16599 : Isometry (aux_decl_926 φ h) :=
  aux_sym_6440.aux_lem_12860 _ h φ.aux_eq_lem_15408 φ.aux_eq_lem_2067
theorem aux_sym_1736 (x y : M.F) : aux_decl_926 φ h (x ⊞₂ y) = aux_decl_926 φ h x ⊞₂ aux_decl_926 φ h y :=
  aux_sym_6440.aux_eq_lem_7921 _ h _ φ.aux_eq_lem_2067 x y
theorem aux_sym_10195 (t : ℝ≥0) (x : M.F) : aux_decl_926 φ h (t • x) = t • aux_decl_926 φ h x :=
  aux_sym_6440.eq_of_nnreal_lem_495 _ h _ t x
theorem aux_eq_zero_lem_1355 : aux_decl_926 φ h 0 = 0 :=
  aux_sym_6440.aux_eq_zero_lem_473 _ h _
theorem aux_eq_lem_15852 (x y : M.F) : aux_sym_6129 (aux_decl_926 φ h x) (aux_decl_926 φ h y) = aux_sym_6129 x y :=
  aux_sym_6440.aux_eq_lem_433 _ h _ φ.aux_eq_lem_2067 x y
theorem aux_eq_lem_3425 (x : M.F) : (aux_decl_926 φ h x).aux_decl_3 = x.aux_decl_3 :=
  aux_sym_6440.aux_eq_lem_5424 _ h _ x
theorem aux_eq_lem_10418 (A : ℝ≥0) (x : M.F) : aux_decl_926 φ h (x.aux_decl_133 A) = (aux_decl_926 φ h x).aux_decl_133 A :=
  aux_sym_6440.eq_of_nnreal_lem_240 _ h _ A x
theorem aux_lem_8935 {x x' : M.F} (e : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6440.aux_sym_9799 (aux_decl_926 φ h x) (aux_decl_926 φ h x') :=
  e.aux_decl_211 _ h _ <| (aux_lem_16599 φ h).dist_eq x x'
end h_step_32092

structure AuxStruct247 (G : Type) [Group G] (M : aux_sym_3844.{u} R) extends AuxStruct26.AuxStruct247 G M.toAuxStruct26 where
  aux_sym_6360 : ∀ g ι [Fintype ι] (S : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) ((hom g).app ι S) = aux_sym_3844.aux_sym_6360 S
namespace AuxStruct247
variable {G : Type} [Group G] (a : AuxStruct247 G M)
theorem aux_lem_29522 (g : G) : AuxNs2400 (a.hom g) := a.aux_sym_6360 g
def aux_sym_4638 (g : G) (x : M.F) : M.F := aux_decl_926 (a.hom g) (a.aux_sym_6360 g Unit) x
@[simp] theorem aux_sym_1662 (g : G) (x : M.F) (c : ℝ) :
    (a.aux_sym_4638 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem aux_eq_lem_5438 (x : M.F) : a.aux_sym_4638 1 x = x :=
  aux_sym_6440.ext <| funext fun _ => a.one Unit _
theorem aux_eq_lem_7609 (g h : G) (x : M.F) : a.aux_sym_4638 (g * h) x = a.aux_sym_4638 g (a.aux_sym_4638 h x) :=
  aux_sym_6440.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def auxDef_183 : MulAction G M.F where
  smul := a.aux_sym_4638
  one_smul := a.aux_eq_lem_5438
  mul_smul := a.aux_eq_lem_7609
theorem aux_eq_lem_15705 (g : G) (x y : M.F) : a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y :=
  aux_sym_1736 _ _ x y
theorem aux_eq_zero_lem_919 (g : G) : a.aux_sym_4638 g 0 = 0 :=
  aux_eq_zero_lem_1355 _ _
def aux_sym_254 {H : Type} [Group H] (f : H →* G) : AuxStruct247 H M := ⟨a.toAuxStruct247.aux_sym_254 f, fun h => a.aux_sym_6360 (f h)⟩
@[simp] theorem aux_eq_lem_6173 {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.aux_sym_254 f).aux_sym_4638 h x = a.aux_sym_4638 (f h) x := rfl
end AuxStruct247
end aux_sym_3844

end aux_sym_4249
