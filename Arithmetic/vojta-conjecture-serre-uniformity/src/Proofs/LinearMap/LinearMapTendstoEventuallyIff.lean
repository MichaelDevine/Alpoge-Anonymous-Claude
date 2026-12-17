module

public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem aux_iff_lem_1027 {f : M.subalgebraDef_25} {A B : M.Sub ι} :
    A.linearMapDef_4 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem aux_eq_lem_12968 (f : M.subalgebraDef_25) (A B : M.Sub ι) : (A ⊔ B).linearMapDef_4 f = A.linearMapDef_4 f ⊔ B.linearMapDef_4 f :=
  (aux_lem_23800 f).l_sup

theorem aux_eq_lem_4588 (f : M.subalgebraDef_25) : (⊥ : M.Sub ι).linearMapDef_4 f = ⊥ := (aux_lem_23800 f).l_bot

theorem aux_le_lem_2718 (c : R) (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (c • f) ≤ A.linearMapDef_4 f :=
  aux_iff_lem_1027.2 fun x hx => (A.linearMapDef_4 f).1.smul_mem c ⟨x, hx, rfl⟩

theorem aux_eq_lem_11453 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (-f) = A.linearMapDef_4 f := by
  have le : ∀ g : M.subalgebraDef_25, A.linearMapDef_4 (-g) ≤ A.linearMapDef_4 g := fun g => by simpa using aux_le_lem_2718 (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem aux_le_lem_7720 (f g : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (f - g) ≤ A.linearMapDef_4 f ⊔ A.linearMapDef_4 g := by
  rw [sub_eq_add_neg, ← aux_eq_lem_11453 g]
  exact aux_le_lem_6401 f (-g) A

theorem sum_le_of_finset_lem_125 {J : Type*} {s : Finset J} {f : J → M.subalgebraDef_25} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.linearMapDef_4 (f j) ≤ B) : A.linearMapDef_4 (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.linearMapDef_4 g ≤ B) (fun g g' hg hg' => (aux_le_lem_6401 g g' A).trans (sup_le hg hg'))
    ((aux_sym_7480 A).trans_le bot_le) h

theorem aux_le_lem_6203 (f g : M.subalgebraDef_25) : (⊤ : M.Sub ι).linearMapDef_4 (f * g) ≤ (⊤ : M.Sub ι).linearMapDef_4 f := by
  rw [aux_eq_lem_2636]
  exact aux_le_lem_3456 f le_top

theorem aux_iff_lem_1954 {f : M.subalgebraDef_25} : (⊤ : M.Sub Unit).linearMapDef_4 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ aux_sym_7480 ⊤⟩
  exact congrFun (aux_sym_334.1 (aux_iff_lem_1027.1 h.le (fun _ => w) trivial)) ()

theorem aux_eq_lem_8641 (u : M.subalgebraDef_25ˣ) (A : M.Sub ι) : (A.linearMapDef_4 u.1).linearMapDef_4 u⁻¹.1 = A := by
  rw [← aux_eq_lem_2636, Units.inv_mul, aux_eq_lem_13938]

theorem aux_eq_lem_7052 (u : M.subalgebraDef_25ˣ) (A : M.Sub ι) : (A.linearMapDef_4 u⁻¹.1).linearMapDef_4 u.1 = A := by
  rw [← aux_eq_lem_2636, Units.mul_inv, aux_eq_lem_13938]

theorem aux_iff_lem_651 {e : M.subalgebraDef_25} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem aux_iff_lem_1750 {e f : M.subalgebraDef_25} (he : e * e = e) :
    (⊤ : M.Sub Unit).linearMapDef_4 f ≤ (⊤ : M.Sub Unit).linearMapDef_4 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ aux_le_lem_6203 e f⟩
  exact (aux_iff_lem_651 he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem aux_eq_lem_2237 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).linearMapDef_4 e ⊓ (⊤ : M.Sub ι).linearMapDef_4 e' = (⊤ : M.Sub ι).linearMapDef_4 (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (aux_le_lem_6203 e e') (h ▸ aux_le_lem_6203 e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(aux_iff_lem_651 aux_sym_7719).1 hx.2, (aux_iff_lem_651 he).1 hx.1]

theorem aux_lem_18872 {e : M.subalgebraDef_25} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).linearMapDef_4 e) ((⊤ : M.Sub ι).linearMapDef_4 (1 - e)) := by
  have aux_sym_7719 : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [aux_eq_lem_2237 he aux_sym_7719.one_sub (by noncomm_ring), aux_sym_7719.mul_one_sub_self, aux_sym_7480]
  · simpa only [add_sub_cancel, aux_eq_lem_13938] using aux_le_lem_6401 e (1 - e) (⊤ : M.Sub ι)

end Sub
end AuxStruct26

namespace aux_sym_3844
open AuxStruct26
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_635 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) : aux_sym_6360 (M := M) (S.linearMapDef_4 f) ≤ aux_sym_6360 S := by
  linarith [aux_eq_lem_3533 f S, aux_le_lem_9167 (M := M) (S ⊓ Sub.linearMapComapDef_2 f ⊥)]

theorem aux_le_lem_4961 (f : M.toAuxStruct26.subalgebraDef_25) {S T : M.Sub ι} (h : T ≤ S) :
    aux_sym_6360 (M := M) (S.linearMapDef_4 f) - aux_sym_6360 (M := M) (T.linearMapDef_4 f) ≤ aux_sym_6360 S - aux_sym_6360 T := by
  linarith [aux_eq_lem_3533 f S, aux_eq_lem_3533 f T, aux_le_lem_1915 (M := M) (inf_le_inf_right (Sub.linearMapComapDef_2 f ⊥) h)]

theorem i_sup_eq_lem_75 {J : Sort*} (f : M.toAuxStruct26.subalgebraDef_25) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).linearMapDef_4 f = ⨆ j, (A j).linearMapDef_4 f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.aux_lem_23800 f)

theorem aux_le_lem_6733 (A B : M.Sub ι) : aux_sym_6360 (A ⊔ B) ≤ aux_sym_6360 A + aux_sym_6360 B := by
  linarith [aux_eq_lem_14465 A B, aux_le_lem_9167 (A ⊓ B)]

theorem aux_eq_lem_8074 {A B : M.Sub Unit} (h : IsCompl A B) : aux_sym_6360 A + aux_sym_6360 B = M.aux_sym_127 := by
  rw [← aux_eq_lem_14465, h.sup_eq_top, h.inf_eq_bot, aux_eq_zero_lem_1398, add_zero, aux_sym_127]

theorem le_of_tendsto_eventually_lem_6 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => aux_sym_6360 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (aux_eq_lem_8229 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (aux_sym_6360 B)) (h.mono fun n hn => ?_)
  exact (aux_le_lem_1915 (sup_le hn le_sup_left)).trans (aux_le_lem_6733 B (T n))
end aux_sym_3844

end aux_sym_4249
