module

public import Proofs.Convex.ConvexFilterCompactDefs2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

structure AuxNs5457 (D : AuxNs6751 B) (Z W : Type) : Type 1 where
  aux_sym_1288 : Type
  aux_sym_9049 : Type
  Dc : D.J → Type
  [h_step_43309 : Fintype aux_sym_1288]
  [h_step_5978 : DecidableEq aux_sym_1288]
  [h_step_25683 : Nonempty aux_sym_1288]
  [h_step_41022 : Fintype aux_sym_9049]
  [h_step_7476 : DecidableEq aux_sym_9049]
  [h_step_55501 : Nonempty aux_sym_9049]
  [h_step_33390 : ∀ j, Fintype (Dc j)]
  [h_step_23108 : ∀ j, Nonempty (Dc j)]
  u : B → aux_sym_1288 → Z → W
  θ : B → aux_sym_1288 → Z → ℚ
  η : ∀ j, aux_sym_1288 → Dc j → aux_sym_9049 → ℚ

attribute [instance] AuxNs5457.h_step_43309 AuxNs5457.h_step_5978 AuxNs5457.h_step_25683 AuxNs5457.h_step_41022 AuxNs5457.h_step_7476 AuxNs5457.h_step_55501 AuxNs5457.h_step_33390
  AuxNs5457.h_step_23108

namespace AuxNs5457
variable {D : AuxNs6751 B} (t : AuxNs5457 D Z W)

def aux_decl_60 (b : B) : ℝ := Real.log (Fintype.card t.aux_sym_1288) * aux_sym_8658 (D.aux_sym_31 b) +
  Real.log (Fintype.card t.aux_sym_9049) * ∑ j with D.auxDef_12353 j = b, D.aux_sym_272 j

@[reducible] def auxDef_6352 : D.A ⊕ D.J ⊕ D.J → Type := aux_sym_10363 (fun _ => t.aux_sym_1288) (aux_sym_10363 t.Dc fun _ => t.aux_sym_9049)

def aux_sym_1333 (T : AuxStruct302 B Z W V X) (x : ∀ p, aux_sym_10363 X t.auxDef_6352 p) : ℚ :=
  ∑ l : B → t.aux_sym_1288, if ∀ a, D.aux_sym_3239 a = none → x (.inr (.inl a)) = l (D.node a) then
    (∏ j, t.η j (l (D.auxDef_12353 j)) (x (.inr (.inr (.inl j)))) (x (.inr (.inr (.inr j))))) *
      T.aux_decl_17 (fun b => t.u b (l b)) (fun b => t.θ b (l b)) fun v => x (.inl v) else 0

def aux_decl_754 (i : D.C) : ℝ := Real.log (Fintype.card t.aux_sym_1288) * D.sumDef_127 i +
  ∑ j with D.fld_1598 j = i, D.aux_sym_272 j * (Real.log (Fintype.card t.aux_sym_9049) - Real.log (Fintype.card (t.Dc j)))

end AuxNs5457

def AuxNs6751.auxDef_5393 (D : AuxNs6751 B) (y : V → AuxNs119) : V ⊕ D.A ⊕ D.J ⊕ D.J → AuxNs119 :=
  Sum.elim y (Sum.elim D.pos (Sum.elim (fun j => D.pos (D.aux_sym_4640 j)) D.aux_sym_6377))

end aux_sym_4249.AuxNs65
