module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixEnnrealNnreal3
import Proofs.Measure.MeasureSubmoduleFilterIff
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
open aux_sym_3844 AuxStruct26

variable {R : Type} [CommRing R]

section System
variable {M : AuxStruct26.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem iff_of_matrix_lem_32 (t : Matrix κ κ M.subalgebraDef_25) (B : M.Sub κ) : ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrixLinearMapSumDef_5 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.matrixComapDef (Matrix.fromCols (-t) 1)).aux_sym_254
    (aux_sym_10991 R (Sum.elim (fun k => (.inl (), k)) fun k => (.inr (), k))), fun x => Sub.aux_iff_lem_777.trans ?_⟩
  refine iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [sum_eq_of_matrix_lem_36, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submodule_eq_of_matrix_lem (hBA : B ≤ A) (t : Matrix κ κ M.subalgebraDef_25) (hA : A.matrixDef_198 t ≤ A) (hB : B.matrixDef_198 t ≤ B) :
    ∃ g : (AuxStruct26.aux_sym_273 A B hBA).subalgebraDef_25, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixLinearMapSumDef_5 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  let g : Module.End R (AuxStruct26.aux_sym_273 A B hBA).W :=
    Submodule.mapQ _ _ ((matrixLinearMapSumDef_5 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩
  obtain ⟨X, hX⟩ := iff_of_matrix_lem_32 t B
  have aux_sym_6674 : B.aux_sym_6674 (Unit ⊕ Unit) ≤ X := fun x hx =>
    (hX x).2 (B.1.sub_mem (Sub.aux_iff_lem_1206.1 hx _) (hB ⟨_, Sub.aux_iff_lem_1206.1 hx _, rfl⟩))
  have lift : auxDef_1217 (auxDef_9107 hBA X) = X ⊓ A.aux_sym_6674 _ := by
    rw [aux_eq_lem_13440, sup_eq_left.2 (le_inf aux_sym_6674 (AuxNs1697.aux_le_lem_9686 hBA))]
  refine ⟨⟨g, _, (auxDef_9107 hBA X).2, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := AuxNs1952.aux_lem_93 (hBA := hBA) y
  refine (AuxNs1952.submodule_iff_lem (hBA := hBA) x).trans ?_
  rw [lift]
  refine (and_iff_left (Sub.aux_iff_lem_1206.2 fun i => (x i).2)).trans ((hX _).trans ?_)
  exact (Submodule.Quotient.eq (B.1.comap A.1.subtype) (x := x (.inr ()))
    (y := ⟨matrixLinearMapSumDef_5 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩)).symm
end System

variable {M : aux_sym_3844.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev aux_sym_205 (x : a.1) : (M.auxDef_626 b a h).toAuxStruct26.W := Submodule.Quotient.mk x

theorem aux_iff_lem_1485 {x : a.1} : aux_sym_205 h x = 0 ↔ x.1 ∈ b.1 := Submodule.Quotient.mk_eq_zero _

theorem aux_iff_lem_726 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.auxDef_626 b a h).toAuxStruct26.W} :
    y ∈ (auxDef_14174 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => aux_sym_205 h x := by
  have key : ∀ x : a.1, (fun _ => aux_sym_205 h x) ∈ (auxDef_14174 h Unit S).1 ↔ x.1 ∈ (S ⊔ b).1 := fun x => by
    refine (AuxNs1952.submodule_iff_lem (hBA := h) (S := auxDef_14174 h Unit S) fun _ => x).trans
      ((AuxNs1697.aux_iff_lem_1343 (T := auxDef_14174 h Unit S) (x := x.1)).symm.trans ?_)
    rw [AuxNs1697.aux_eq_lem_10935, Sub.aux_eq_lem_16223, Sub.aux_eq_lem_16223, inf_eq_left.2 hS]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => aux_sym_205 h x := funext fun _ => hx.symm
    obtain ⟨s, hs, z, hz, e⟩ := Submodule.mem_sup.1 ((key x).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    change x.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def AuxNs3675 (f : M.toAuxStruct26.subalgebraDef_25) (g : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (aux_sym_205 h x) = aux_sym_205 h y

theorem aux_exists_lem_374 (f : M.toAuxStruct26.subalgebraDef_25) (ha : a.linearMapDef_4 f ≤ a) (hb : b.linearMapDef_4 f ≤ b) : ∃ g, AuxNs3675 h f g := by
  have act : ∀ x : Unit → M.toAuxStruct26.W, matrixLinearMapSumDef_5 (Matrix.of fun _ _ : Unit => f) x = fun k => f.1 (x k) := fun x => by
    funext k
    simp [sum_eq_of_matrix_lem_36]
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem h (Matrix.of fun _ _ : Unit => f)
    (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ ha ⟨x, hx, rfl⟩) (by rintro _ ⟨x, hx, rfl⟩; exact act x ▸ hb ⟨x, hx, rfl⟩)
  exact ⟨g, fun x y e => (hg x).trans (congrArg (aux_sym_205 h) (Subtype.ext ((act x.1).trans e)))⟩

theorem aux_eq_lem_11289 {g g' : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25} (e : ∀ x, g.1 (aux_sym_205 h x) = g'.1 (aux_sym_205 h x)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact e x)

theorem alg_hom_lem_86 (r : R) : AuxNs3675 h (algebraMap R _ r) (algebraMap R _ r) := fun x y e => by
  obtain rfl : r • x = y := Subtype.ext e
  rfl

namespace AuxNs3675
variable {h} {f f' : M.toAuxStruct26.subalgebraDef_25} {g g' : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25}

theorem apply (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) (x : a.1) :
    g.1 (aux_sym_205 h x) = aux_sym_205 h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ := hg _ _ rfl

theorem aux_lem_392 (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f g') (ha : a.linearMapDef_4 f ≤ a) : g = g' :=
  aux_eq_lem_11289 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f' g') (ha' : a.linearMapDef_4 f' ≤ a) : AuxNs3675 h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f' g') (ha : a.linearMapDef_4 f ≤ a) (ha' : a.linearMapDef_4 f' ≤ a) :
    AuxNs3675 h (f + f') (g + g') := fun x y e => by
  obtain rfl : (⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ : a.1) + ⟨fun k => f'.1 (x.1 k), ha' ⟨x.1, x.2, rfl⟩⟩ = y :=
    Subtype.ext e
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem aux_eq_lem_11850 (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (auxDef_14174 h Unit S).linearMapDef_4 g = auxDef_14174 h Unit (S.linearMapDef_4 f) := by
  have aux_sym_3593 : S.linearMapDef_4 f ≤ a := ((Sub.aux_lem_23800 f).monotone_l hS).trans ha
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_726 h hS).1 hz
    exact (aux_iff_lem_726 h aux_sym_3593).2 ⟨_, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨z, ⟨x, hx, e⟩, rfl⟩ := (aux_iff_lem_726 h aux_sym_3593).1 hy
    exact ⟨_, (aux_iff_lem_726 h hS).2 ⟨⟨x, hS hx⟩, hx, rfl⟩, funext fun _ => hg ⟨x, hS hx⟩ z e⟩

theorem aux_iff_lem_18 (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) : g = 0 ↔ a.linearMapDef_4 f ≤ b := by
  constructor
  · rintro rfl _ ⟨x, hx, rfl⟩
    exact (aux_iff_lem_1485 h).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun l => aux_eq_lem_11289 h fun x => (hg.apply ha x).trans ((aux_iff_lem_1485 h).2 (l ⟨x.1, x.2, rfl⟩))
end AuxNs3675

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
