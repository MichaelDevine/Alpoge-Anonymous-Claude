module

public import Proofs.Measure.MeasureMatrixFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem aux_eq_lem_8780 (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => aux_lem_614.trans ⟨fun h => h (), fun h _ => h⟩

def aux_sym_7739 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.aux_decl_151 T).aux_sym_254 (aux_sym_10991 R fun p : ι × J => (p.1, (), p.2))

theorem aux_iff_lem_1243 {T : J → M.Sub ι} {x} : x ∈ (aux_sym_7739 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  aux_iff_lem_777.trans aux_sym_46

theorem aux_eq_lem_5223 (S T : J → M.Sub ι) : aux_sym_7739 S ⊓ aux_sym_7739 T = aux_sym_7739 fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1243, forall_and]

theorem aux_le_lem_9841 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : aux_sym_7739 S ≤ aux_sym_7739 T := aux_lem_427 _ (aux_le_lem_84 h)

theorem aux_eq_lem_7472 (S T : J → M.Sub ι) : aux_sym_7739 S ⊔ aux_sym_7739 T = aux_sym_7739 fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (aux_le_lem_9841 fun _ => le_sup_left) (aux_le_lem_9841 fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aux_iff_lem_1243.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, aux_iff_lem_1243.2 ha, fun p => b p.2.2 p.1, aux_iff_lem_1243.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem aux_eq_lem_14673 (U : J → M.Sub Unit) : (Sub.aux_decl_151 U).aux_sym_6674 ι = aux_sym_7739 fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [aux_iff_lem_1206, aux_sym_46, aux_iff_lem_1243, aux_lem_614]
    exact forall_comm

theorem _root_.aux_sym_4249.AuxStruct26.Hom.aux_eq_lem_2969 {N : AuxStruct26.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (aux_sym_7739 T) = aux_sym_7739 fun j => φ.app ι (T j) := by
  rw [aux_sym_7739, φ.matrix_fld_24, φ.aux_eq_lem_11568, aux_sym_7739]
end AuxStruct26.Sub

namespace AuxStruct328
variable {R : Type} [CommRing R] {M : AuxStruct328.{u} R} {κ : Type} [Fintype κ] {A B : M.toAuxStruct26.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem aux_iff_lem_923 (U : (M.aux_sym_273 A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.aux_sym_273 A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, AuxStruct26.Sub.aux_lem_614.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), AuxStruct26.Sub.aux_lem_614.2 fun i => (hx i).2⟩⟩
end AuxStruct328

namespace aux_sym_3844.AuxNs3039
variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) {ι : Type} [Fintype ι]
open AuxStruct26.Sub aux_sym_10020

def aux_sym_325 (S : C.aux_sym_8744.Sub ι) : M.Sub (ι × Unit × Fin C.n) := AuxStruct328.lift S
theorem aux_lem_1127 {S T : C.aux_sym_8744.Sub ι} : C.aux_sym_325 S ≤ C.aux_sym_325 T ↔ S ≤ T := AuxStruct328.aux_lem_239
theorem aux_injective_lem_12 : Function.Injective (C.aux_sym_325 (ι := ι)) := AuxStruct328.aux_injective_lem_7
theorem aux_eq_lem_12681 (S T : C.aux_sym_8744.Sub ι) : C.aux_sym_325 (S ⊓ T) = C.aux_sym_325 S ⊓ C.aux_sym_325 T := AuxStruct328.aux_lem_275 S T
theorem aux_eq_lem_13751 (S T : C.aux_sym_8744.Sub ι) : C.aux_sym_325 (S ⊔ T) = C.aux_sym_325 S ⊔ C.aux_sym_325 T := AuxStruct328.aux_eq_lem_137 S T

theorem aux_eq_lem_11185 (S : M.Sub ι) :
    C.aux_sym_325 (C.auxDef_13070 ι S) = aux_sym_7739 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  AuxStruct26.Sub.ext fun x => (C.aux_iff_lem_1035 S x).trans aux_iff_lem_1243.symm

theorem aux_sym_9949 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := aux_lem_22845 (C.aux_lem_13978 j)

theorem aux_eq_lem_2838 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.auxDef_13070 ι (S ⊓ T) = C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T := by
  refine C.aux_injective_lem_12 ?_
  rw [aux_eq_lem_12681, aux_eq_lem_11185, aux_eq_lem_11185, aux_eq_lem_11185, aux_eq_lem_5223]
  refine congrArg aux_sym_7739 (funext fun j => ?_)
  have l := C.aux_sym_9949 (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem aux_eq_lem_12514 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    aux_sym_6440.aux_decl_825 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6440.aux_decl_825 x y :=
  aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [aux_sym_6440.aux_eq_lem_1601]
    exact (C.aux_sym_10573.aux_sym_6370 Unit _).symm.trans
      (congrArg aux_sym_6360 (C.aux_eq_lem_2838 fun j => by rw [aux_eq_lem_8780]; exact h j b))

theorem aux_eq_lem_8745 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6129 x y := by rw [aux_sym_6440.aux_sym_4277, aux_sym_6440.aux_sym_4277, C.aux_eq_lem_12514 x h]

open Classical in
def aux_decl_665 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem aux_le_lem_5902 (p) (j : Fin C.n) : C.c j.succ ≤ C.aux_decl_665 p j := by
  rw [aux_decl_665]; split_ifs; exacts [C.aux_lem_13978 j, le_rfl]
theorem aux_le_lem_7460 (p) (j : Fin C.n) : C.aux_decl_665 p j ≤ C.c j.castSucc := by
  rw [aux_decl_665]; split_ifs; exacts [le_rfl, C.aux_lem_13978 j]
theorem aux_sym_10580 {p} {j : Fin C.n} (h : p j) : C.aux_decl_665 p j = C.c j.castSucc := ite_eq_left h
theorem aux_eq_lem_12948 {p} {j : Fin C.n} (h : ¬p j) : C.aux_decl_665 p j = C.c j.succ := ite_eq_right h

def aux_decl_365 (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.aux_sym_8744.Sub ι :=
  AuxStruct328.aux_sym_81 C.aux_le_lem_2759 (aux_ne_lem_71 _ _) (aux_sym_7739 fun j => (C.aux_decl_665 p j).pow ι)

theorem aux_eq_lem_7394 : C.aux_sym_325 (⊤ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j => (C.c j.castSucc).pow ι :=
  AuxStruct328.aux_lem_232.trans (aux_eq_lem_14673 _)
theorem aux_eq_lem_9106 : C.aux_sym_325 (⊥ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j => (C.c j.succ).pow ι :=
  AuxStruct328.aux_eq_lem_192.trans (aux_eq_lem_14673 _)

theorem aux_eq_lem_14289 (p : Fin C.n → Prop) : C.aux_sym_325 (C.aux_decl_365 ι p) = aux_sym_7739 fun j => (C.aux_decl_665 p j).pow ι := by
  refine (AuxStruct328.aux_eq_lem_4415 _).trans ?_
  rw [aux_eq_lem_14673, aux_eq_lem_14673, inf_eq_left.2 (aux_le_lem_9841 fun j => aux_lem_22845 (C.aux_le_lem_7460 p j)),
    sup_eq_left.2 (aux_le_lem_9841 fun j => aux_lem_22845 (C.aux_le_lem_5902 p j))]

theorem aux_eq_lem_16665 (p : Fin C.n → Prop) : (C.aux_decl_365 Unit p).pow ι = C.aux_decl_365 ι p := by
  refine C.aux_injective_lem_12 (AuxStruct26.Sub.ext fun x => (AuxStruct328.aux_iff_lem_923 _ x).trans ?_)
  change (∀ i, _ ∈ (C.aux_sym_325 (C.aux_decl_365 Unit p)).1) ↔ _
  simp only [aux_eq_lem_14289, aux_iff_lem_1243, aux_lem_614, forall_const]
  exact forall_comm

theorem aux_eq_lem_15607 (p q : Fin C.n → Prop) : C.aux_decl_365 ι p ⊔ C.aux_decl_365 ι q = C.aux_decl_365 ι fun j => p j ∨ q j := by
  refine C.aux_injective_lem_12 ?_
  rw [aux_eq_lem_13751, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_7472]
  refine congrArg aux_sym_7739 (funext fun j => ?_)
  rw [← aux_eq_lem_14886]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [aux_decl_665, hp, hq, C.aux_lem_13978 j]

theorem aux_eq_lem_7658 (p q : Fin C.n → Prop) : C.aux_decl_365 ι p ⊓ C.aux_decl_365 ι q = C.aux_decl_365 ι fun j => p j ∧ q j := by
  refine C.aux_injective_lem_12 ?_
  rw [aux_eq_lem_12681, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_5223]
  refine congrArg aux_sym_7739 (funext fun j => ?_)
  rw [← aux_eq_lem_10547]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [aux_decl_665, hp, hq, C.aux_lem_13978 j]

theorem aux_eq_lem_8428 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.aux_decl_365 ι p = ⊤ :=
  C.aux_injective_lem_12 (by simp only [aux_eq_lem_14289, aux_eq_lem_7394, C.aux_sym_10580 (h _)])
theorem aux_eq_lem_15774 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.aux_decl_365 ι p = ⊥ :=
  C.aux_injective_lem_12 (by simp only [aux_eq_lem_14289, aux_eq_lem_9106, C.aux_eq_lem_12948 (h _)])

theorem i_sup_eq_of_finset_lem (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.aux_decl_365 ι (· = j) = C.aux_decl_365 ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.aux_eq_lem_15774]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, aux_eq_lem_15607]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem aux_eq_lem_1777 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.auxDef_13070 ι S = C.auxDef_13070 ι S ⊓ C.aux_decl_365 ι p ⊔ C.auxDef_13070 ι S ⊓ C.aux_decl_365 ι q := by
  refine le_antisymm (C.aux_lem_1127.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [aux_eq_lem_13751, aux_eq_lem_12681, aux_eq_lem_12681, aux_eq_lem_11185, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_5223, aux_eq_lem_5223, aux_eq_lem_7472]
  refine aux_le_lem_9841 fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.aux_sym_9949 j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.aux_sym_10580 e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.aux_sym_10580 e]))

def finsetDef_116 (v : Fin C.n → ℝ) : C.aux_sym_8744.F := aux_sym_6440.aux_decl_351 Finset.univ (fun j => C.aux_decl_365 Unit (· = j)) v (by
  simpa [C.aux_eq_lem_8428] using C.i_sup_eq_of_finset_lem (ι := Unit) Finset.univ fun _ => True)

theorem aux_le_lem_10227 (v : Fin C.n → ℝ) (a : ℝ) : (C.finsetDef_116 v).step a = C.aux_decl_365 Unit fun j => a ≤ v j := by
  rw [finsetDef_116, aux_sym_6440.i_sup_le_of_finset_lem, i_sup_eq_of_finset_lem]; simp

theorem aux_le_lem_1462 (v : Fin C.n → ℝ) (a : ℝ) : (auxDef_12351 ι (C.finsetDef_116 v)).step a = C.aux_decl_365 ι fun j => a ≤ v j := by
  rw [aux_eq_lem_8829, aux_le_lem_10227, aux_eq_lem_16665]

theorem aux_le_lem_6582 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.aux_decl_365 ι fun j => a ≤ v j) (C.aux_decl_365 ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, aux_eq_lem_7658]
    exact C.aux_eq_lem_15774 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, aux_eq_lem_15607]
    exact C.aux_eq_lem_8428 fun j => (le_total a (v j)).imp_right neg_le_neg

theorem aux_lem_7923 (v : Fin C.n → ℝ) : aux_sym_6440.aux_sym_9799 (C.finsetDef_116 v) (C.finsetDef_116 fun j => -v j) :=
  aux_sym_6440.aux_lem_25392 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [aux_le_lem_10227, aux_le_lem_10227]; exact C.aux_le_lem_6582 ha

theorem aux_lem_26494 (v : Fin C.n → ℝ) : aux_sym_6440.aux_sym_9799 (auxDef_12351 ι (C.finsetDef_116 v)) (auxDef_12351 ι (C.finsetDef_116 fun j => -v j)) :=
  aux_sym_6440.aux_lem_25392 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [aux_le_lem_1462, aux_le_lem_1462]; exact C.aux_le_lem_6582 ha

theorem aux_lem_15398 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    aux_sym_6440.AuxNs6352 (auxDef_12351 ι (C.finsetDef_116 v)) (auxDef_12351 ι (C.finsetDef_116 fun j => -v j)) (C.auxDef_13070 ι S) :=
  ((C.aux_lem_26494 v).aux_iff_lem_110 _).2 fun a _ => by
    rw [aux_le_lem_1462, aux_le_lem_1462]
    exact C.aux_eq_lem_1777 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem aux_lem_6707 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    aux_sym_6440.AuxNs6352 (C.finsetDef_116 v) (C.finsetDef_116 fun j => -v j) (C.auxDef_13070 Unit S) :=
  ((C.aux_lem_7923 v).aux_iff_lem_110 _).2 fun a _ => by
    rw [aux_le_lem_10227, aux_le_lem_10227]
    exact C.aux_eq_lem_1777 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem aux_eq_lem_15703 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.aux_decl_612 V = C.finsetDef_116 v := by
  refine aux_sym_6440.ext (funext fun a => C.aux_injective_lem_12 ?_)
  rw [aux_le_lem_10227, aux_eq_lem_14289]
  refine (C.aux_eq_lem_11185 _).trans (congrArg aux_sym_7739 (funext fun j => ?_))
  simp only [aux_eq_lem_8780]
  rcases le_or_gt a (v j) with e | e
  · rw [C.aux_sym_10580 e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.aux_lem_13978 j)]
  · rw [C.aux_eq_lem_12948 e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem aux_eq_lem_16090 {G : Type} [Group G] {a : AuxStruct247 G M} {b : AuxStruct247 G C.aux_sym_8744}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, AuxStruct328.lift ((b.hom g).app ι S) = (a.hom g).app _ (AuxStruct328.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.aux_sym_4638 g (C.finsetDef_116 v) = C.finsetDef_116 v := by
  refine aux_sym_6440.ext (funext fun t => C.aux_injective_lem_12 ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.aux_sym_325 _) = C.aux_sym_325 _
  rw [aux_le_lem_10227, aux_eq_lem_14289, AuxStruct26.Hom.aux_eq_lem_2969]
  refine congrArg aux_sym_7739 (funext fun j => ?_)
  rw [AuxStruct26.Hom.aux_eq_lem_1114, aux_decl_665, apply_ite ((a.hom g).app Unit), ha, ha]
end aux_sym_3844.AuxNs3039

end aux_sym_4249
