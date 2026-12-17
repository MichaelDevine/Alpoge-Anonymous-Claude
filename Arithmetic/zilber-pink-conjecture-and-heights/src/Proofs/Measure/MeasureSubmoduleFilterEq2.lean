module

public import Proofs.Measure.MeasureMatrixFilterEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

private theorem aux_eq_lem_10439 {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem aux_eq_lem_8780 (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.aux_lem_614.1 h (), fun h => Sub.aux_lem_614.2 fun _ => h⟩

def aux_sym_7739 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.aux_decl_151 T).aux_sym_254 (aux_sym_10991 R fun p : ι × J => (p.1, (), p.2))

private theorem aux_eq_lem_7082 (T : J → M.Sub ι) :
    aux_sym_7739 T = (Sub.aux_decl_151 T).map (aux_sym_10991 R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.eq_of_matrix_lem_882 (by rw [aux_eq_lem_16193]; exact aux_eq_lem_6557) (by rw [aux_eq_lem_16193]; exact aux_eq_lem_6557)
    _).symm

theorem aux_iff_lem_1243 {T : J → M.Sub ι} {x} : x ∈ (aux_sym_7739 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [aux_sym_7739, Sub.aux_iff_lem_777, Sub.aux_sym_46]
  rfl

theorem aux_eq_lem_5223 (S T : J → M.Sub ι) : aux_sym_7739 S ⊓ aux_sym_7739 T = aux_sym_7739 fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_1243, forall_and]

theorem aux_le_lem_9841 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : aux_sym_7739 S ≤ aux_sym_7739 T :=
  Sub.aux_iff_lem_16.2 fun _ hx => aux_iff_lem_1243.2 fun j => Sub.aux_iff_lem_16.1 (h j) (aux_iff_lem_1243.1 hx j)

theorem aux_eq_lem_7472 (S T : J → M.Sub ι) : aux_sym_7739 S ⊔ aux_sym_7739 T = aux_sym_7739 fun j => S j ⊔ T j := by
  rw [aux_eq_lem_7082, aux_eq_lem_7082, aux_eq_lem_7082, ← Sub.of_matrix_lem_4, Sub.aux_eq_lem_14642]

theorem aux_eq_lem_14673 (U : J → M.Sub Unit) : (Sub.aux_decl_151 U).aux_sym_6674 ι = aux_sym_7739 fun j => (U j).pow ι := by
  ext x
  simp only [Sub.aux_iff_lem_1206, Sub.aux_sym_46, aux_iff_lem_1243, Sub.aux_lem_614]
  exact forall_comm

theorem _root_.aux_sym_4249.AuxStruct26.Hom.aux_eq_lem_2969 {N : AuxStruct26.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (aux_sym_7739 T) = aux_sym_7739 fun j => φ.app ι (T j) := by
  rw [aux_eq_lem_7082, aux_eq_lem_7082, φ.aux_sym_2216, φ.aux_eq_lem_11568]
end AuxStruct26.Sub

namespace AuxStruct328
variable {R : Type} [CommRing R] {M : AuxStruct328.{u} R} {κ : Type} [Fintype κ] {A B : M.toAuxStruct26.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem aux_iff_lem_923 (U : (M.aux_sym_273 A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.aux_sym_273 A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, AuxStruct26.Sub.aux_lem_614.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), AuxStruct26.Sub.aux_lem_614.2 fun i => (H i).2⟩⟩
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
    C.aux_sym_325 (C.auxDef_13070 ι S) = aux_sym_7739 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.aux_iff_lem_1035 S x).trans aux_iff_lem_1243.symm

theorem aux_sym_9949 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  aux_lem_22845 (C.aux_lem_13978 j)

theorem aux_eq_lem_2838 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.auxDef_13070 ι (S ⊓ T) = C.auxDef_13070 ι S ⊓ C.auxDef_13070 ι T := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_12681, aux_eq_lem_11185, aux_eq_lem_11185, aux_eq_lem_11185, aux_eq_lem_5223]
  congr 1
  funext j
  exact aux_eq_lem_10439 (C.aux_sym_9949 j) (h j.castSucc) (h j.succ)

theorem aux_eq_lem_12514 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    aux_sym_6440.aux_decl_825 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6440.aux_decl_825 x y := by
  refine (aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_).symm
  rw [aux_sym_6440.aux_eq_lem_1601]
  show val (C.auxDef_13070 Unit (x.step a) ⊓ C.auxDef_13070 Unit (y.step b)) = _
  rw [← C.aux_eq_lem_2838 fun j => by rw [aux_eq_lem_8780]; exact h j b]
  exact (C.aux_iff_lem_1051 Unit).choose_spec.1 _

theorem aux_eq_lem_8745 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6129 x y := by
  rw [aux_sym_6440.aux_sym_4277, aux_sym_6440.aux_sym_4277, C.aux_eq_lem_12514 x h]

open Classical in
def aux_decl_665 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem aux_le_lem_5902 (p) (j : Fin C.n) : C.c j.succ ≤ C.aux_decl_665 p j := by
  unfold aux_decl_665; split_ifs <;> simp [C.aux_lem_13978 j]
theorem aux_le_lem_7460 (p) (j : Fin C.n) : C.aux_decl_665 p j ≤ C.c j.castSucc := by
  unfold aux_decl_665; split_ifs <;> simp [C.aux_lem_13978 j]
theorem aux_sym_10580 {p} {j : Fin C.n} (h : p j) : C.aux_decl_665 p j = C.c j.castSucc := by
  simp [aux_decl_665, h]
theorem aux_eq_lem_12948 {p} {j : Fin C.n} (h : ¬p j) : C.aux_decl_665 p j = C.c j.succ := by
  simp [aux_decl_665, h]

def aux_decl_365 (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.aux_sym_8744.Sub ι :=
  AuxStruct328.aux_sym_81 C.aux_le_lem_2759 (aux_ne_lem_71 _ _) (aux_sym_7739 fun j => (C.aux_decl_665 p j).pow ι)

private theorem aux_eq_lem_4601 {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.aux_decl_365 ι p = C.aux_decl_365 ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem aux_eq_lem_7394 : C.aux_sym_325 (⊤ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j => (C.c j.castSucc).pow ι :=
  AuxStruct328.aux_lem_232.trans (aux_eq_lem_14673 _)
theorem aux_eq_lem_9106 : C.aux_sym_325 (⊥ : C.aux_sym_8744.Sub ι) = aux_sym_7739 fun j => (C.c j.succ).pow ι :=
  AuxStruct328.aux_eq_lem_192.trans (aux_eq_lem_14673 _)

theorem aux_eq_lem_14289 (p : Fin C.n → Prop) :
    C.aux_sym_325 (C.aux_decl_365 ι p) = aux_sym_7739 fun j => (C.aux_decl_665 p j).pow ι := by
  rw [aux_sym_325, aux_decl_365, AuxStruct328.aux_eq_lem_4415, aux_eq_lem_14673, aux_eq_lem_14673, aux_eq_lem_5223, aux_eq_lem_7472]
  congr 1
  funext j
  rw [inf_eq_left.2 (aux_lem_22845 (C.aux_le_lem_7460 p j)), sup_eq_left.2 (aux_lem_22845 (C.aux_le_lem_5902 p j))]

theorem aux_eq_lem_16665 (p : Fin C.n → Prop) : (C.aux_decl_365 Unit p).pow ι = C.aux_decl_365 ι p := by
  apply C.aux_injective_lem_12
  ext x
  rw [C.aux_eq_lem_14289, aux_iff_lem_1243]
  refine (AuxStruct328.aux_iff_lem_923 (C.aux_decl_365 Unit p) x).trans ?_
  simp only [show AuxStruct328.lift (C.aux_decl_365 Unit p) = _ from C.aux_eq_lem_14289 p, aux_iff_lem_1243, aux_eq_lem_8780, aux_lem_614]
  exact forall_comm

theorem aux_eq_lem_15607 (p q : Fin C.n → Prop) :
    C.aux_decl_365 ι p ⊔ C.aux_decl_365 ι q = C.aux_decl_365 ι fun j => p j ∨ q j := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_13751, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_7472]
  congr 1
  funext j
  rw [← aux_eq_lem_14886]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [aux_decl_665, hp, hq, C.aux_lem_13978 j]

theorem aux_eq_lem_7658 (p q : Fin C.n → Prop) :
    C.aux_decl_365 ι p ⊓ C.aux_decl_365 ι q = C.aux_decl_365 ι fun j => p j ∧ q j := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_12681, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_5223]
  congr 1
  funext j
  rw [← aux_eq_lem_10547]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [aux_decl_665, hp, hq, C.aux_lem_13978 j]

theorem aux_eq_lem_8428 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.aux_decl_365 ι p = ⊤ := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_14289, aux_eq_lem_7394]
  simp [aux_decl_665, h]
theorem aux_eq_lem_15774 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.aux_decl_365 ι p = ⊥ := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_14289, aux_eq_lem_9106]
  simp [aux_decl_665, h]

theorem i_sup_eq_of_finset_lem (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.aux_decl_365 ι (· = j) = C.aux_decl_365 ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.aux_eq_lem_15774 fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, aux_eq_lem_15607, bot_sup_eq] <;>
      exact C.aux_eq_lem_4601 fun j => by aesop

theorem aux_eq_lem_1777 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.auxDef_13070 ι S = C.auxDef_13070 ι S ⊓ C.aux_decl_365 ι p ⊔ C.auxDef_13070 ι S ⊓ C.aux_decl_365 ι q := by
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_13751, aux_eq_lem_12681, aux_eq_lem_12681, aux_eq_lem_11185, aux_eq_lem_14289, aux_eq_lem_14289, aux_eq_lem_5223, aux_eq_lem_5223,
    aux_eq_lem_7472]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.aux_sym_10580 h, C.aux_sym_9949 j]

def finsetDef_116 (v : Fin C.n → ℝ) : C.aux_sym_8744.F := aux_sym_6440.aux_decl_351 Finset.univ (fun j => C.aux_decl_365 Unit (· = j)) v (by
  simpa using (C.i_sup_eq_of_finset_lem (ι := Unit) Finset.univ fun _ => True).trans
    (C.aux_eq_lem_8428 fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem aux_le_lem_10227 (v : Fin C.n → ℝ) (a : ℝ) :
    (C.finsetDef_116 v).step a = C.aux_decl_365 Unit fun j => a ≤ v j := by
  rw [finsetDef_116, aux_sym_6440.i_sup_le_of_finset_lem, i_sup_eq_of_finset_lem]
  exact C.aux_eq_lem_4601 fun j => by simp

theorem aux_le_lem_1462 (v : Fin C.n → ℝ) (a : ℝ) :
    (auxDef_12351 ι (C.finsetDef_116 v)).step a = C.aux_decl_365 ι fun j => a ≤ v j := by
  rw [aux_eq_lem_8829, aux_le_lem_10227, aux_eq_lem_16665]

theorem aux_le_lem_6582 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.aux_decl_365 ι fun j => a ≤ v j) (C.aux_decl_365 ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [aux_eq_lem_7658]
    exact C.aux_eq_lem_15774 fun j h => (e j).1 h.2 h.1
  · rw [aux_eq_lem_15607]
    exact C.aux_eq_lem_8428 fun j => (em _).imp id fun h => (e j).2 h

theorem aux_lem_7923 (v : Fin C.n → ℝ) : aux_sym_6440.aux_sym_9799 (C.finsetDef_116 v) (C.finsetDef_116 fun j => -v j) :=
  aux_sym_6440.aux_lem_25392 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [aux_le_lem_10227, aux_le_lem_10227]
    exact C.aux_le_lem_6582 ha

theorem aux_lem_26494 (v : Fin C.n → ℝ) :
    aux_sym_6440.aux_sym_9799 (auxDef_12351 ι (C.finsetDef_116 v)) (auxDef_12351 ι (C.finsetDef_116 fun j => -v j)) :=
  aux_sym_6440.aux_lem_25392 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [aux_le_lem_1462, aux_le_lem_1462]
    exact C.aux_le_lem_6582 ha

theorem aux_lem_15398 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    aux_sym_6440.AuxNs6352 (auxDef_12351 ι (C.finsetDef_116 v)) (auxDef_12351 ι (C.finsetDef_116 fun j => -v j)) (C.auxDef_13070 ι S) := by
  rw [aux_sym_6440.aux_sym_9799.aux_iff_lem_110 (C.aux_lem_26494 v)]
  intro a _
  rw [aux_le_lem_1462, aux_le_lem_1462]
  exact C.aux_eq_lem_1777 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem aux_lem_6707 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    aux_sym_6440.AuxNs6352 (C.finsetDef_116 v) (C.finsetDef_116 fun j => -v j) (C.auxDef_13070 Unit S) := by
  rw [aux_sym_6440.aux_sym_9799.aux_iff_lem_110 (C.aux_lem_7923 v)]
  intro a _
  rw [aux_le_lem_10227, aux_le_lem_10227]
  exact C.aux_eq_lem_1777 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem aux_eq_lem_15703 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.aux_decl_612 V = C.finsetDef_116 v := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_le_lem_10227]
  show C.auxDef_13070 Unit (V.step a) = _
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_11185, aux_eq_lem_14289]
  congr 1
  funext j
  simp only [aux_eq_lem_8780]
  by_cases hj : a ≤ v j
  · simp [aux_decl_665, hj, (h₁ j).trans (V.anti hj), C.aux_lem_13978 j]
  · simpa [aux_decl_665, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem aux_eq_lem_16090 {G : Type} [Group G] {a : AuxStruct247 G M} {b : AuxStruct247 G C.aux_sym_8744}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, AuxStruct328.lift ((b.hom g).app ι S) = (a.hom g).app _ (AuxStruct328.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.aux_sym_4638 g (C.finsetDef_116 v) = C.finsetDef_116 v := by
  refine aux_sym_6440.ext (funext fun c => ?_)
  rw [AuxStruct247.aux_sym_1662, aux_le_lem_10227]
  apply C.aux_injective_lem_12
  rw [aux_eq_lem_14289, aux_sym_325, hb, show AuxStruct328.lift (C.aux_decl_365 Unit _) = _ from C.aux_eq_lem_14289 _, AuxStruct26.Hom.aux_eq_lem_2969]
  congr 1
  funext j
  rw [AuxStruct26.Hom.aux_eq_lem_1114]
  congr 1
  unfold aux_decl_665
  split_ifs <;> exact ha g _
end aux_sym_3844.AuxNs3039

end aux_sym_4249
