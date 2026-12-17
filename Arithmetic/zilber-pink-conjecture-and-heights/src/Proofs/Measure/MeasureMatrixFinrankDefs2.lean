module

public import Proofs.General.AuxModule46
import Proofs.Matrix.MatrixFinrankSubmoduleDefs5
import Proofs.Matrix.MatrixSubmoduleLinearMapIff6

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

structure AuxNs3239 (M : aux_sym_3844.{0} K) (ι : Type) where
  π : ι →₀ M.toAuxStruct26.subalgebraDef_25
  idem : ∀ i, π i * π i = π i
  aux_sym_8686 : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace AuxNs3239
variable {ι : Type} (G : AuxNs3239 M ι)
open Classical in
def aux_sym_297 (s : Set ι) : M.toAuxStruct26.subalgebraDef_25 := G.π.sum fun i f => if i ∈ s then f else 0
def aux_sym_60 (s : Set ι) : M.Sub Unit := Sub.linearMapDef_4 (G.aux_sym_297 s) ⊤
def AuxNs427 (S : M.Sub Unit) : Prop := ∀ i, S.linearMapDef_4 (G.π i) ≤ S

open Classical in
private theorem aux_lem_780 (s : Set ι) : G.aux_sym_297 s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem aux_eq_lem_15655 (s : Set ι) (i : ι) : G.aux_sym_297 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [aux_lem_780, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.aux_sym_8686 j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem aux_eq_lem_14439 (i : ι) : G.aux_sym_297 {i} = G.π i := by
  classical
  simp [AuxNs3239.aux_sym_297, Finsupp.sum, eq_comm]
theorem aux_eq_lem_1168 (s s' : Set ι) : G.aux_sym_297 s * G.aux_sym_297 s' = G.aux_sym_297 (s ∩ s') := by
  classical
  rw [aux_lem_780 G s', Finset.mul_sum, aux_lem_780 G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, aux_eq_lem_15655]
  split_ifs <;> simp_all
theorem aux_eq_lem_8234 : G.aux_sym_297 Set.univ = 1 := by
  simpa [aux_sym_297] using G.total
theorem aux_eq_lem_8747 {s s' : Set ι} (h : Disjoint s s') : G.aux_sym_297 (s ∪ s') = G.aux_sym_297 s + G.aux_sym_297 s' := by
  classical
  simp only [aux_lem_780, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem aux_eq_lem_7069 (s s' : Set ι) (w : M.toAuxStruct26.W) :
    (G.aux_sym_297 s).1 ((G.aux_sym_297 s').1 w) = (G.aux_sym_297 (s ∩ s')).1 w := by
  rw [← G.aux_eq_lem_1168]; rfl
private theorem aux_lem_378 {s : Set ι} {x : Unit → M.toAuxStruct26.W} :
    x ∈ (G.aux_sym_60 s).1 ↔ (G.aux_sym_297 s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.aux_eq_lem_7069 s s _).trans (by rw [Set.inter_self]; rfl)
private theorem aux_le_lem_10303 {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.linearMapDef_4 (G.π i) ≤ S) :
    A.linearMapDef_4 (G.aux_sym_297 s) ≤ S := by
  classical
  rw [aux_lem_780]
  refine Finset.sum_induction _ (fun f => A.linearMapDef_4 f ≤ S)
    (fun f g hf hg => (Sub.aux_le_lem_6401 f g A).trans (sup_le hf hg))
    (by simp [Sub.aux_sym_7480]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.aux_sym_7480]
private theorem aux_eq_lem_122 (i : ι) : G.aux_sym_60 {i} = Sub.linearMapDef_4 (G.π i) ⊤ := by
  rw [aux_sym_60, G.aux_eq_lem_14439]
private theorem aux_le_lem_10638 (s : Set ι) (f : M.toAuxStruct26.subalgebraDef_25) (A : M.Sub Unit) :
    A.linearMapDef_4 (G.aux_sym_297 s * f) ≤ G.aux_sym_60 s := by
  exact (Sub.aux_eq_lem_2636 _ _ _).trans_le ((Sub.aux_lem_23800 _).monotone_l le_top)
theorem aux_le_lem_365 {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.aux_sym_60 s ≤ G.aux_sym_60 s' := by
  refine G.aux_le_lem_10303 fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.aux_sym_7480]
  · simpa [G.aux_eq_lem_15655, h i hi h0] using G.aux_le_lem_10638 s' (G.π i) ⊤
theorem aux_eq_lem_9629 : G.aux_sym_60 Set.univ = ⊤ := by
  rw [aux_sym_60, aux_eq_lem_8234, Sub.aux_eq_lem_13938]
theorem aux_eq_lem_150 : G.aux_sym_60 ∅ = ⊥ := by
  simp [aux_sym_60, aux_sym_297, Finsupp.sum, Sub.aux_sym_7480]
theorem aux_eq_lem_242 (s s' : Set ι) : G.aux_sym_60 (s ∩ s') = G.aux_sym_60 s ⊓ G.aux_sym_60 s' := by
  refine le_antisymm (le_inf (G.aux_le_lem_365 fun i hi _ => hi.1) (G.aux_le_lem_365 fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.aux_lem_378.2 ?_
  rw [← G.aux_eq_lem_7069, G.aux_lem_378.1 h₂, G.aux_lem_378.1 h₁]
theorem aux_lem_490 {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.aux_sym_60 {i} ≤ S) : G.aux_sym_60 s ≤ S := by
  exact G.aux_le_lem_10303 fun i hi => (G.aux_eq_lem_122 i).symm.trans_le (h i hi)
theorem aux_le_lem_7720 {s : Set ι} {S : M.Sub Unit} {f : M.toAuxStruct26.subalgebraDef_25}
    (h : ∀ i ∈ s, (G.aux_sym_60 {i}).linearMapDef_4 f ≤ S) :
    (G.aux_sym_60 s).linearMapDef_4 f ≤ S := by
  exact (Sub.aux_lem_23800 f).l_le (G.aux_lem_490 fun i hi => (Sub.aux_lem_23800 f).le_u (h i hi))
theorem aux_le_lem_7076 {f : M.toAuxStruct26.subalgebraDef_25} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.aux_sym_60 s).linearMapDef_4 f ≤ G.aux_sym_60 (φ '' s) := by
  refine G.aux_le_lem_7720 fun i hi => ?_
  rw [G.aux_eq_lem_122, ← Sub.aux_eq_lem_2636, h, ← G.aux_eq_lem_14439 (φ i), mul_assoc]
  exact (G.aux_le_lem_10638 _ _ _).trans (G.aux_le_lem_365 fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem aux_lem_20659 {f : M.toAuxStruct26.subalgebraDef_25} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.AuxNs427 (Sub.linearMapComapDef_2 f ⊥) := by
  refine fun i => (Sub.aux_lem_23800 f).le_u ?_
  rw [← Sub.aux_eq_lem_2636, h, Sub.aux_eq_lem_2636, le_bot_iff.1 ((Sub.aux_lem_23800 f).l_u_le ⊥)]
  exact (Sub.aux_lem_23800 _).l_bot.le
private theorem AuxNs427.aux_eq_lem_7675 {G : AuxNs3239 M ι} {S : M.Sub Unit} (h : G.AuxNs427 S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.aux_sym_60 (s ∪ s') = S ⊓ G.aux_sym_60 s ⊔ S ⊓ G.aux_sym_60 s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.aux_le_lem_365 fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.aux_le_lem_365 fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.aux_sym_297 t).1 (x ())) ∈ (S ⊓ G.aux_sym_60 t).1 :=
    ⟨G.aux_le_lem_10303 (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.aux_lem_23800 _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.aux_lem_378.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.aux_eq_lem_8747 hs))
private theorem AuxNs427.aux_eq_lem_12210 {G : AuxNs3239 M ι} {S : M.Sub Unit} (h : G.AuxNs427 S) {s s' : Set ι}
    (hs : Disjoint s s') : aux_sym_6360 (S ⊓ G.aux_sym_60 (s ∪ s')) = aux_sym_6360 (S ⊓ G.aux_sym_60 s) + aux_sym_6360 (S ⊓ G.aux_sym_60 s') := by
  have e : G.aux_sym_60 s ⊓ G.aux_sym_60 s' = ⊥ := by rw [← G.aux_eq_lem_242, hs.inter_eq, G.aux_eq_lem_150]
  rw [h.aux_eq_lem_7675 hs, ← aux_eq_lem_14465,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), aux_eq_zero_lem_1398, add_zero]
theorem AuxNs427.i_union_sum_eq_of_finset_lem {G : AuxNs3239 M ι} {S : M.Sub Unit} (h : G.AuxNs427 S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    aux_sym_6360 (S ⊓ G.aux_sym_60 (⋃ k ∈ t, s k)) = ∑ k ∈ t, aux_sym_6360 (S ⊓ G.aux_sym_60 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.aux_eq_lem_150, aux_eq_zero_lem_1398]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.aux_eq_lem_12210, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end AuxNs3239

section h_step_7922
variable {ι : Type} [Fintype ι]
theorem aux_eq_lem_6824 (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.toAuxStruct26.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := AuxNs6515.aux_exists_lem_370 b
  exact ⟨_, h.aux_eq_lem_4996 U⟩
def aux_decl_828 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (aux_eq_lem_6824 b U).choose
private theorem eq_of_submodule_lem_28 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (aux_decl_828 b U).1 = AuxNs6515.submoduleDef_15 b U := by
  exact (aux_eq_lem_6824 b U).choose_spec
theorem aux_lem_20460 {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    aux_decl_828 b U ≤ S ↔ ∀ v ∈ b, U.aux_sym_139 v ≤ S := by
  show (aux_decl_828 b U).1 ≤ S.1 ↔ _
  rw [eq_of_submodule_lem_28, Submodule.span_le]
  constructor
  · intro hS v aux_sym_6589 x hx
    obtain ⟨w, hw, rfl⟩ := Sub.aux_iff_lem_2056.1 hx
    exact hS ⟨v, aux_sym_6589, w, hw, rfl⟩
  · rintro hS _ ⟨v, aux_sym_6589, w, hw, rfl⟩
    exact hS v aux_sym_6589 (Sub.aux_iff_lem_2056.2 ⟨w, hw, rfl⟩)
theorem eq_of_submodule_lem_29 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    aux_decl_828 (b ⊔ b') U = aux_decl_828 b U ⊔ aux_decl_828 b' U := by
  refine le_antisymm (aux_lem_20460.2 fun v aux_sym_6589 x hx => ?_)
    (sup_le (aux_lem_20460.2 fun v aux_sym_6589 => aux_lem_20460.1 le_rfl v (Submodule.mem_sup_left aux_sym_6589))
      (aux_lem_20460.2 fun v aux_sym_6589 => aux_lem_20460.1 le_rfl v (Submodule.mem_sup_right aux_sym_6589)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 aux_sym_6589
  obtain ⟨w, hw, rfl⟩ := Sub.aux_iff_lem_2056.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (aux_lem_20460.1 le_rfl c hc (Sub.aux_iff_lem_2056.2 ⟨w, hw, rfl⟩))
    (aux_lem_20460.1 le_rfl c' hc' (Sub.aux_iff_lem_2056.2 ⟨w, hw, rfl⟩))
theorem eq_of_submodule_lem_7 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    aux_decl_828 (b ⊓ b') U = aux_decl_828 b U ⊓ aux_decl_828 b' U := by
  ext x
  simp [eq_of_submodule_lem_28, AuxNs6515.aux_iff_lem_1765, forall_and] <;> tauto
theorem aux_eq_lem_7249 (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    aux_sym_6360 (aux_decl_828 b U) = Module.finrank K b * aux_sym_6360 U := by
  obtain ⟨t, s, h⟩ := AuxNs6515.aux_exists_lem_370 b
  exact (congrArg aux_sym_6360 (Subtype.ext ((eq_of_submodule_lem_28 b U).trans (h.aux_eq_lem_4996 U).symm))).trans
    (h.aux_eq_lem_7132 U)
end h_step_7922

section AuxNs4330
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem submodule_eq_of_matrix_lem (hBA : B ≤ A) (t : Matrix κ κ M.toAuxStruct26.subalgebraDef_25) (hA : A.matrixDef_198 t ≤ A)
    (hB : B.matrixDef_198 t ≤ B) :
    ∃ g : (M.toAuxStruct328.aux_sym_273 A B hBA (aux_ne_lem_71 _ _)).toAuxStruct26.subalgebraDef_25, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨matrixLinearMapSumDef_5 t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact AuxNs6515.submodule_eq_of_matrix_lem hBA t hA hB
def submoduleSubalgebraDef_5 (b a : M.Sub Unit) : Subalgebra K M.toAuxStruct26.subalgebraDef_25 where
  carrier := {f | a.linearMapDef_4 f ≤ a ∧ b.linearMapDef_4 f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.aux_eq_lem_2636 f g a).trans_le (((Sub.aux_lem_23800 f).monotone_l hg.1).trans hf.1),
    (Sub.aux_eq_lem_2636 f g b).trans_le (((Sub.aux_lem_23800 f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.aux_le_lem_6401 f g a).trans (sup_le hf.1 hg.1),
    (Sub.aux_le_lem_6401 f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem alg_hom_iff_lem_26 {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : submoduleSubalgebraDef_5 b a →ₐ[K] (M.auxDef_626 b a h).toAuxStruct26.subalgebraDef_25,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (auxDef_14174 h Unit S).linearMapDef_4 (ψ f) = auxDef_14174 h Unit (S.linearMapDef_4 f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.linearMapDef_4 f.1 ≤ b := by
  have ha (f : submoduleSubalgebraDef_5 b a) : a.linearMapDef_4 f.1 ≤ a := f.2.1
  choose g hg using fun f : submoduleSubalgebraDef_5 b a => AuxNs6515.aux_exists_lem_374 h f.1 f.2.1 f.2.2
  have e := AuxNs6515.alg_hom_lem_86 h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).aux_lem_392 (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).aux_lem_392 ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).aux_lem_392 (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).aux_lem_392 ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).aux_lem_392 (e r) (ha _) },
    fun f S hS => (hg f).aux_eq_lem_11850 f.2.1 hS, fun f => (hg f).aux_iff_lem_18 f.2.1⟩
end AuxNs4330

end aux_sym_4249.AuxNs4096.AuxNs5507
