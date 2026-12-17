module

public import Proofs.Measure.MeasureMatrixSubmoduleLe3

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
    A.linearMapDef_4 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.aux_iff_lem_16]
  refine ⟨fun h x hx => h (Sub.aux_iff_lem_152.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.aux_iff_lem_152.1 hy
  exact h x hx

theorem aux_eq_lem_12968 (f : M.subalgebraDef_25) (A B : M.Sub ι) : (A ⊔ B).linearMapDef_4 f = A.linearMapDef_4 f ⊔ B.linearMapDef_4 f :=
  (Sub.aux_lem_23800 f).l_sup

theorem aux_eq_lem_4588 (f : M.subalgebraDef_25) : (⊥ : M.Sub ι).linearMapDef_4 f = ⊥ :=
  (Sub.aux_lem_23800 f).l_bot

theorem aux_le_lem_2718 (c : R) (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (c • f) ≤ A.linearMapDef_4 f :=
  aux_iff_lem_1027.2 fun x hx => (A.linearMapDef_4 f).1.smul_mem c (Sub.aux_iff_lem_152.2 ⟨x, hx, rfl⟩)

theorem aux_eq_lem_11453 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (-f) = A.linearMapDef_4 f := by
  refine le_antisymm ?_ (by simpa using aux_le_lem_2718 (-1) (-f) A)
  simpa using aux_le_lem_2718 (-1) f A

theorem aux_le_lem_7720 (f g : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapDef_4 (f - g) ≤ A.linearMapDef_4 f ⊔ A.linearMapDef_4 g := by
  simpa only [sub_eq_add_neg, aux_eq_lem_11453] using Sub.aux_le_lem_6401 f (-g) A

theorem sum_le_of_finset_lem_125 {J : Type*} {s : Finset J} {f : J → M.subalgebraDef_25} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.linearMapDef_4 (f j) ≤ B) : A.linearMapDef_4 (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.linearMapDef_4 g ≤ B)
    (fun a b ha hb => (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.aux_sym_7480]

theorem aux_le_lem_6203 (f g : M.subalgebraDef_25) :
    (⊤ : M.Sub ι).linearMapDef_4 (f * g) ≤ (⊤ : M.Sub ι).linearMapDef_4 f := by
  rw [Sub.aux_eq_lem_2636]
  exact Sub.aux_le_lem_3456 f le_top

theorem aux_iff_lem_1954 {f : M.subalgebraDef_25} : (⊤ : M.Sub Unit).linearMapDef_4 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.aux_sym_7480 _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).linearMapDef_4 f).1 :=
    Sub.aux_iff_lem_152.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.aux_eq_lem_65, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem aux_eq_lem_8641 (u : M.subalgebraDef_25ˣ) (A : M.Sub ι) : (A.linearMapDef_4 u.1).linearMapDef_4 u⁻¹.1 = A := by
  rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]

theorem aux_eq_lem_7052 (u : M.subalgebraDef_25ˣ) (A : M.Sub ι) : (A.linearMapDef_4 u⁻¹.1).linearMapDef_4 u.1 = A := by
  rw [← Sub.aux_eq_lem_2636, Units.mul_inv, Sub.aux_eq_lem_13938]

theorem aux_iff_lem_651 {e : M.subalgebraDef_25} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).linearMapDef_4 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.aux_iff_lem_152.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.aux_iff_lem_152.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem aux_iff_lem_1750 {e f : M.subalgebraDef_25} (he : e * e = e) :
    (⊤ : M.Sub Unit).linearMapDef_4 f ≤ (⊤ : M.Sub Unit).linearMapDef_4 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ aux_le_lem_6203 e f⟩
  have hw := h (Sub.aux_iff_lem_152.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (aux_iff_lem_651 he).1 hw ()

theorem aux_eq_lem_2237 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).linearMapDef_4 e ⊓ (⊤ : M.Sub ι).linearMapDef_4 e' = (⊤ : M.Sub ι).linearMapDef_4 (e * e') := by
  refine le_antisymm (Sub.aux_iff_lem_16.2 fun x hx => ?_)
    (le_inf (aux_le_lem_6203 e e') (by rw [h]; exact aux_le_lem_6203 e' e))
  rw [Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_651 he, aux_iff_lem_651 aux_sym_7719] at hx
  exact Sub.aux_iff_lem_152.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem aux_lem_18872 {e : M.subalgebraDef_25} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).linearMapDef_4 e) ((⊤ : M.Sub ι).linearMapDef_4 (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.aux_iff_lem_16.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.aux_iff_lem_16.2 fun x _ => ?_)⟩
  · rw [Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_651 he,
      aux_iff_lem_651 (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.aux_eq_lem_65, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.aux_eq_lem_241]
    exact Submodule.mem_sup.2 ⟨_, Sub.aux_iff_lem_152.2 ⟨x, by simp, rfl⟩,
      _, Sub.aux_iff_lem_152.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end AuxStruct26

namespace aux_sym_3844
open AuxStruct26
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι : Type} [Fintype ι]

theorem aux_le_lem_635 (f : M.toAuxStruct26.subalgebraDef_25) (S : M.Sub ι) : aux_sym_6360 (M := M) (S.linearMapDef_4 f) ≤ aux_sym_6360 S := by
  linarith [aux_eq_lem_3533 f S, aux_le_lem_9167 (S ⊓ AuxStruct26.Sub.linearMapComapDef_2 f ⊥)]

theorem aux_le_lem_4961 (f : M.toAuxStruct26.subalgebraDef_25) {S T : M.Sub ι} (h : T ≤ S) :
    aux_sym_6360 (M := M) (S.linearMapDef_4 f) - aux_sym_6360 (M := M) (T.linearMapDef_4 f) ≤ aux_sym_6360 S - aux_sym_6360 T := by
  linarith [aux_eq_lem_3533 f S, aux_eq_lem_3533 f T,
    aux_sym_4351.monotone (inf_le_inf_right (AuxStruct26.Sub.linearMapComapDef_2 f ⊥) h)]

theorem i_sup_eq_lem_75 {J : Sort*} (f : M.toAuxStruct26.subalgebraDef_25) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).linearMapDef_4 f = ⨆ j, (A j).linearMapDef_4 f :=
  (AuxStruct26.Sub.aux_lem_23800 f).l_iSup

theorem aux_le_lem_6733 (A B : M.Sub ι) : aux_sym_6360 (A ⊔ B) ≤ aux_sym_6360 A + aux_sym_6360 B := by
  linarith [aux_eq_lem_14465 A B, aux_le_lem_9167 (A ⊓ B)]

theorem aux_eq_lem_8074 {A B : M.Sub Unit} (h : IsCompl A B) : aux_sym_6360 A + aux_sym_6360 B = M.aux_sym_127 := by
  have := aux_eq_lem_14465 A B
  rw [h.sup_eq_top, h.inf_eq_bot, aux_eq_zero_lem_1398, add_zero] at this
  exact this.symm

theorem le_of_tendsto_eventually_lem_6 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => aux_sym_6360 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : aux_sym_6360 (A ⊔ B) ≤ aux_sym_6360 B := ge_of_tendsto (by simpa using hT.const_add (aux_sym_6360 B)) (h.mono
    fun n hn => (aux_sym_4351.monotone (sup_le hn le_sup_left)).trans (aux_le_lem_6733 B (T n)))
  exact sup_eq_right.1
    (by_contra fun aux_sym_8036 => not_le.2 (aux_sym_4351 (le_sup_right.lt_of_ne' aux_sym_8036)) hle)
end aux_sym_3844

end aux_sym_4249
