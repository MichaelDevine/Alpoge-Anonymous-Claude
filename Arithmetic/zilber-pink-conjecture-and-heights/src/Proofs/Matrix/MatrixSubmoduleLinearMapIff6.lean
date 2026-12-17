module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixEnnrealNnreal15
import Proofs.Measure.MeasureSubmoduleFilterIff2
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
open aux_sym_3844 AuxStruct26

variable {R : Type} [CommRing R]

section System
variable {M : AuxStruct26.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem iff_of_matrix_lem_32 (t : Matrix κ κ M.subalgebraDef_25) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - matrixLinearMapSumDef_5 t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.matrixComapDef (Matrix.fromCols (-t) 1)).aux_sym_254
    (aux_sym_10991 R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.aux_iff_lem_777.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [sum_eq_of_matrix_lem_36, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submodule_eq_of_matrix_lem (hBA : B ≤ A) (t : Matrix κ κ M.subalgebraDef_25) (hA : A.matrixDef_198 t ≤ A)
    (hB : B.matrixDef_198 t ≤ B) :
    ∃ g : (AuxStruct26.aux_sym_273 A B hBA).subalgebraDef_25, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixLinearMapSumDef_5 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := iff_of_matrix_lem_32 t B
  have hBX : B.aux_sym_6674 _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.aux_iff_lem_1206.1 hz _) (hB ⟨_, Sub.aux_iff_lem_1206.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((matrixLinearMapSumDef_5 t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (auxDef_9107 hBA X).1, (auxDef_9107 hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := AuxNs1952.aux_lem_93 y
  refine (AuxNs1952.submodule_iff_lem (S := auxDef_9107 hBA X) x).trans ?_
  rw [aux_eq_lem_13440, sup_eq_left.2 (le_inf hBX (AuxNs1697.aux_le_lem_9686 hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.aux_iff_lem_1206.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨matrixLinearMapSumDef_5 t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : aux_sym_3844.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev aux_sym_205 (x : a.1) : (M.auxDef_626 b a h).toAuxStruct26.W := Submodule.Quotient.mk x

theorem aux_iff_lem_726 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.auxDef_626 b a h).toAuxStruct26.W} :
    y ∈ (auxDef_14174 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => aux_sym_205 h x := by
  have key : ∀ v : a.1, (fun _ => aux_sym_205 h v) ∈ (auxDef_14174 h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (AuxNs1952.submodule_iff_lem (S := auxDef_14174 h Unit S) fun _ => v).trans
      (AuxNs1697.aux_iff_lem_1343 (T := auxDef_14174 h Unit S) (x := v.1)).symm
    rwa [AuxNs1697.aux_eq_lem_10935, Sub.aux_eq_lem_16223, Sub.aux_eq_lem_16223, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => aux_sym_205 h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def AuxNs3675 (f : M.toAuxStruct26.subalgebraDef_25) (g : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (aux_sym_205 h x) = aux_sym_205 h y

theorem aux_exists_lem_374 (f : M.toAuxStruct26.subalgebraDef_25) (ha : a.linearMapDef_4 f ≤ a) (hb : b.linearMapDef_4 f ≤ b) :
    ∃ g, AuxNs3675 h f g := by
  have e : ∀ y, matrixLinearMapSumDef_5 (fun _ _ => f : Matrix Unit Unit M.toAuxStruct26.subalgebraDef_25) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (sum_eq_of_matrix_lem_36 _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := submodule_eq_of_matrix_lem h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem aux_eq_lem_11289 {g g' : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25} (e : ∀ x, g.1 (aux_sym_205 h x) = g'.1 (aux_sym_205 h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem alg_hom_lem_86 (r : R) : AuxNs3675 h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.auxDef_626 b a h).W r _

namespace AuxNs3675
variable {h} {f f' : M.toAuxStruct26.subalgebraDef_25} {g g' : (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25}

theorem apply (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) (x : a.1) :
    g.1 (aux_sym_205 h x) = aux_sym_205 h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem aux_lem_392 (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f g') (ha : a.linearMapDef_4 f ≤ a) : g = g' :=
  aux_eq_lem_11289 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f' g') (ha' : a.linearMapDef_4 f' ≤ a) :
    AuxNs3675 h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : AuxNs3675 h f g) (hg' : AuxNs3675 h f' g') (ha : a.linearMapDef_4 f ≤ a)
    (ha' : a.linearMapDef_4 f' ≤ a) :
    AuxNs3675 h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem aux_eq_lem_11850 (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (auxDef_14174 h Unit S).linearMapDef_4 g = auxDef_14174 h Unit (S.linearMapDef_4 f) := by
  have aux_sym_3593 : S.linearMapDef_4 f ≤ a := ((Sub.aux_lem_23800 f).monotone_l hS).trans ha
  refine AuxStruct26.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_726 h hS).1 hz
    exact (aux_iff_lem_726 h aux_sym_3593).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (aux_iff_lem_726 h aux_sym_3593).1 hy
    exact ⟨_, (aux_iff_lem_726 h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem aux_iff_lem_18 (hg : AuxNs3675 h f g) (ha : a.linearMapDef_4 f ≤ a) : g = 0 ↔ a.linearMapDef_4 f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => aux_eq_lem_11289 h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end AuxNs3675

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs6515
