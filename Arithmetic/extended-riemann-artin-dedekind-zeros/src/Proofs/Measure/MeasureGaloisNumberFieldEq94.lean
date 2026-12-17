module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.ZMod.ZmodPrimeNnreal36
public import Proofs.ZMod.ZmodPrimeNnreal33
public import Proofs.Measure.MeasureGaloisNumberField115
public import Proofs.Measure.MeasureGaloisNumberFieldEq60
public import Proofs.Measure.MeasureSubgroupZmodEq
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Submodule.FinrankSubmoduleLinearMapEq11
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs12
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305
open aux_sym_10207.AuxNs205.ZmodPrimeNs aux_sym_10207.AuxNs205.ZmodPrimeNs7

section aux_sym_10109

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

theorem eq_of_finset_lem_186 {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (h_step_50299 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [h_step_50299, Ne.symm h]

include S in
theorem aux_lem_115 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → aux_sym_1797 → ZMod (p ^ n)} (hE : ∀ τ, AuxNs2909 (E τ)) {X : aux_sym_1797 → κ × T → ZMod (p ^ n)} (hX : AuxNs2909 X)
    (k : κ) (B : Finset κ) (h_step_50299 : k ∉ B) :
    aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 (insert k B)) α.2) X =
      aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 B) α.2) X ⊞₂
        aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, AuxNs5949 n (aux_sym_212 a (C α) α.2) := fun C α => of_nnreal_lem_269 a ha _ _
  have h_step_34781 := eq_of_zmod_nnreal_lem_87 S k hX (A := fun α => aux_sym_212 a {k} α.2) (fun α => of_nnreal_lem_269 a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : AuxNs2909 (aux_sym_288 k X) := h_step_34781.1
  set U := aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 B) α.2) X with aux_sym_6465
  set aux_sym_1701 := aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X) with h_step_12063
  set aux_sym_8984 := aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) X with h_step_4629
  set x := aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ aux_sym_8984 := by
    rw [hxd, aux_sym_6465, h_step_4629, ← aux_sym_9833.Cone.aux_eq_lem_7198 S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(eq_of_finset_lem_186 h_step_50299 α.1).1, eq_of_nnreal_finset_lem_6 a (eq_of_finset_lem_186 h_step_50299 α.1).2]
  have h_step_4905 : aux_sym_6129 U aux_sym_8984 = 0 := by
    rw [aux_sym_6465, h_step_4629, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (eq_of_finset_lem_186 h_step_50299 α.1).2, Finset.sum_empty]
  have hQ : aux_sym_6129 aux_sym_8984 aux_sym_8984 = aux_sym_6129 aux_sym_1701 aux_sym_1701 := by
    rw [h_step_4629, h_step_12063, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hX, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hU]
  have h_step_39315 : aux_sym_6129 U aux_sym_1701 ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact h_step_50299 h'
    have h_step_46993 : aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ aux_sym_9833.Cone.aux_decl_413 S n
          (fun α => aux_sym_212 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [aux_sym_6465, ← aux_sym_9833.Cone.aux_eq_lem_7198 S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← eq_of_nnreal_finset_lem_6 a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have h_step_5453 := (eq_of_zmod_nnreal_lem_87 S k hX
      (A := fun α => aux_sym_212 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => of_nnreal_lem_269 a ha _ _)
      fun i τ m μ _ => le_of_nnreal_finset_lem a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : aux_sym_6129 aux_sym_1701 (aux_sym_9833.Cone.aux_decl_413 S n
        (fun α => aux_sym_212 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (aux_sym_288 k X)) = 0 := by
      rw [h_step_12063, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ aux_sym_6129 aux_sym_1701 (aux_sym_9833.Cone.aux_decl_413 S n
        (fun α => aux_sym_212 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      le_of_zmod_nnreal_lem S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hU hX
    have aux_sym_903 := aux_sym_10020.aux_lem_27896 aux_sym_1701 U (aux_sym_9833.Cone.aux_decl_413 S n
      (fun α => aux_sym_212 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← h_step_46993, ← h_step_5453, h0] at aux_sym_903
    rw [aux_sym_876]
    linarith
  have h_step_23422 : aux_sym_6129 aux_sym_1701 aux_sym_1701 ≤ aux_sym_6129 x aux_sym_1701 := by
    have hsplit : x = aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a {k} α.2) X ⊞₂
        aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← aux_sym_9833.Cone.aux_eq_lem_7198 S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← eq_of_nnreal_finset_lem_6 a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : aux_sym_6129 aux_sym_1701 (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a {k} α.2) (aux_sym_288 k X)) = aux_sym_6129 aux_sym_1701 aux_sym_1701 := by
      rw [h_step_12063, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hU, sum_mem_of_zmod_nnreal_lem_4 S a ha h_step_6597 hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ aux_sym_6129 aux_sym_1701 (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      le_of_zmod_nnreal_lem S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) hU hX
    have aux_sym_903 := aux_sym_10020.aux_lem_27896 aux_sym_1701 (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a {k} α.2) X)
      (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← h_step_34781.2, h1] at aux_sym_903
    rw [aux_sym_876 x aux_sym_1701]
    linarith
  have hnx : aux_sym_2804 x ^ 2 = aux_sym_2804 U ^ 2 + aux_sym_6129 aux_sym_1701 aux_sym_1701 := by
    rw [hx, aux_sym_10020.aux_eq_lem_15214, h_step_4905, ← aux_sym_2604 aux_sym_8984, hQ]
    ring
  have hxU : aux_sym_6129 x U = aux_sym_2804 U ^ 2 := by
    rw [hx, aux_sym_876, Top.aux_eq_lem_6650, h_step_4905, add_zero]
  have hy : aux_sym_2804 (U ⊞₂ aux_sym_1701) ^ 2 = aux_sym_2804 U ^ 2 + aux_sym_6129 aux_sym_1701 aux_sym_1701 + 2 * aux_sym_6129 U aux_sym_1701 := by
    rw [aux_sym_10020.aux_eq_lem_15214, ← aux_sym_2604 aux_sym_1701]
  have hxy := aux_sym_10020.aux_lem_27896 x U aux_sym_1701
  apply Top.aux_eq_lem_12062
  · linarith
  · linarith

include S in
theorem finset_le_of_zmod_nnreal_lem [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i))
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : AuxNs2909 Z) (E' : Unit × T → aux_sym_1797 → ZMod (p ^ n)) (h_step_42058 : AuxNs2909 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (aux_sym_5952 : AuxNs2909 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    aux_sym_6129 (aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (aux_sym_9505 W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [aux_sym_4518]
  set X : aux_sym_1797 → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with h_step_37235
  have h_step_7328 : ∀ τ : T, AuxNs2909 (E' ((), τ)) := fun τ => ((aux_iff_lem_1763 (E := E')).1 h_step_42058).1 ((), τ)
  have h_step_39879 : aux_sym_34 Z (aux_sym_9505 W Z) := aux_sym_9660 aux_sym_5944.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, aux_sym_288 k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [aux_sym_288, if_neg h, h_step_37235]
    ring
  have h_step_29461 : ∀ k (α : κ × T), α.1 ≠ k → auxDef_10189 (fun ω => aux_sym_288 k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have h_step_44694 : ∀ k, AuxNs2909 (aux_sym_288 k X) := fun k =>
    (eq_of_zmod_nnreal_lem_87 S k aux_sym_5952 (A := fun α => aux_sym_212 a {k} α.2) (fun α => of_nnreal_lem_269 a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have aux_sym_6647 : ∀ k (α : κ × T), zmodPrimeNnrealDef_6 S n (aux_sym_212 a ∅ α.2) (fun ω => aux_sym_288 k X ω α) = 0 := by
    intro k α
    rw [show aux_sym_212 a (∅ : Finset κ) α.2 = 0 by simp [aux_sym_212], aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (aux_lem_25377 (h_step_44694 k) α)]
  have hind : ∀ B : Finset κ, aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X)) ≤
        aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, aux_lem_115 S a ha h_step_6597 h_step_7328 aux_sym_5952 k B hk]
      have h1 := aux_sym_10020.aux_lem_27896 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 B) α.2) X)
        (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X))
      linarith
  have aux_sym_8854 : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else aux_sym_9833.Cone.aux_sym_127 p n (a (k, α.2))) ≤
      aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X)) := by
    intro k
    have hb := aux_sym_4249.aux_sym_1256.sum_lem_175 (aux_sym_9505 W Z) (Finset.univ : Finset (κ × T))
      fun α => zmodPrimeNnrealDef_6 S n (aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) fun ω => aux_sym_288 k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, aux_sym_6647, aux_eq_zero_lem_235]
    · rw [if_neg h, if_neg h, show aux_sym_212 a {k} α.2 = a (k, α.2) by simp [aux_sym_212]]
      exact (eq_of_zmod_nnreal_lem_11 S aux_sym_5944 (ha _) (aux_lem_25377 (h_step_44694 k) α) (h_step_29461 k α h)).symm
  have htop : aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_212 a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => aux_sym_212 a (insert α.1 Finset.univ) α.2) = fun α => aux_sym_212 a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (eq_of_zmod_nnreal_lem_87 S k₀ aux_sym_5952 (A := fun α => aux_sym_212 a Finset.univ α.2) (fun α => of_nnreal_lem_269 a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have aux_sym_7858 : (fun α : κ × T => aux_sym_212 a Finset.univ α.2) =
        (fun α => aux_sym_212 a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => aux_sym_212 a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, aux_sym_212]
    rw [e1, ← e2, aux_sym_7858, aux_sym_9833.Cone.aux_eq_lem_7198 S (fun α => of_nnreal_lem_269 a ha _ _) (fun α => of_nnreal_lem_269 a ha _ _) (h_step_44694 k₀)]
    set aux_sym_4833 : aux_sym_1797 → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with h_step_22924
    have h_step_52480 : AuxNs2909 aux_sym_4833 ∧ Indep aux_sym_4833 Z :=
      Indep.aux_sym_4519 h_step_42058 hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        aux_sym_34 aux_sym_4833 (zmodPrimeNnrealDef_6 S n (aux_sym_212 a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => aux_sym_288 k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine aux_sym_34.mono ((aux_sym_9833.Cone.aux_sym_460 S (of_nnreal_lem_269 a ha _ _)).eqv.aux_sym_35 (aux_lem_25377 (h_step_44694 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [h_step_22924] at e'
        simp only [aux_sym_288, if_pos rfl, h_step_37235]
        exact e'
      · rw [if_neg h]
        have hz := aux_sym_6647 k₀ (i, τ)
        rw [hz]
        exact fun g _ => aux_sym_9332 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        aux_sym_34 Z (zmodPrimeNnrealDef_6 S n (aux_sym_212 a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => aux_sym_288 k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, aux_sym_6647]
        exact fun g _ => aux_sym_9332 g
      · rw [if_neg h]
        exact aux_sym_34.mono ((aux_sym_9833.Cone.aux_sym_460 S (of_nnreal_lem_269 a ha _ _)).eqv.aux_sym_35 (aux_lem_25377 (h_step_44694 k₀) α)) (h_step_29461 k₀ α h)
    have hx := aux_sym_9833.Cone.sum_eq_of_list_lem_2 h_step_52480.1 _ _ hfx
    have hy := aux_sym_9833.Cone.sum_eq_of_list_lem_2 aux_sym_5944 _ _ hfy
    have hN := (aux_sym_9833.Cone.aux_lem_11819 S (fun α => of_nnreal_lem_269 a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).aux_sym_3123 _
      (h_step_44694 k₀)
    simp only [aux_sym_9833.Cone.aux_decl_413, aux_sym_4518] at hN ⊢
    rw [aux_sym_876, aux_sym_4366.aux_eq_lem_10659 h_step_52480.2 hN hx.1 hy.1 h_step_39879, aux_sym_876]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, aux_sym_6647, aux_eq_zero_lem_235]
    · rw [if_neg h, if_neg h]
      exact eq_of_zmod_nnreal_lem_11 S aux_sym_5944 (of_nnreal_lem_269 a ha _ _) (aux_lem_25377 (h_step_44694 k₀) α) (h_step_29461 k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, aux_sym_9833.Cone.aux_sym_127 p n (a (l, τ)) with h_step_33150
  have h_step_32622 : aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_212 a Finset.univ τ) = M τ := fun τ => sum_eq_of_zmod_nnreal_lem_6 S a ha (h_step_7328 τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (sum_eq_lem_701 k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, aux_sym_6129 (aux_sym_9505 W Z) (aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (if α.1 = k then ∅ else {k}) α.2) (aux_sym_288 k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else aux_sym_9833.Cone.aux_sym_127 p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ)) - ∑ τ, aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (sum_eq_lem_701 k fun τ => aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ)) - ∑ τ, aux_sym_9833.Cone.aux_sym_127 p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else aux_sym_9833.Cone.aux_sym_127 p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => aux_sym_8854 k
  have h0 := hind Finset.univ
  have hu0 : aux_sym_9833.Cone.aux_decl_413 S n (fun α => aux_sym_212 a (insert α.1 ∅) α.2) X =
      aux_sym_4518 Finset.univ fun i => zmodPrimeNnrealDef_6 S n (a i) fun o => X o i := by
    simp only [aux_sym_9833.Cone.aux_decl_413]
    congr 1
    funext α
    simp [aux_sym_212]
  rw [hu0] at h0
  rw [aux_sym_876]
  linarith

end aux_sym_10109

theorem eq_zero_of_finset_lem_48 {K : Type} [Field K] {W : AuxStruct53 K} {σ : Type} (s : Finset σ) :
    aux_sym_4518 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_10020.aux_sym_4274]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_finset_le_of_zmod_lem (w : AuxNs1686 L) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, AuxNs5949 n (a i)) (aux_sym_4153 : ∀ i j μ, a i j μ ≤ 1) (aux_sym_3145 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_6597 : ∀ k l τ, k ≠ l → aux_sym_9833.Cone.aux_decl_156 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : AuxNs2909 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (h_step_42058 : AuxNs2909 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (aux_sym_5952 : AuxNs2909 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    aux_sym_6129 (aux_sym_4518 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.aux_sym_345.aux_decl_194 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.aux_eq_lem_15641 hP aux_sym_5944.1]
    erw [← (w.aux_sym_345.core P).aux_eq_lem_12468 aux_sym_5944.1]
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos h7]
    rw [← aux_sym_9833.eq_of_finset_lem_235, ((w.aux_sym_345.core P).aux_eq_lem_14581 _ _).1]
    exact finset_le_of_zmod_nnreal_lem (w.aux_sym_345.sys P h7) a ha h_step_6597 aux_sym_5944 E' h_step_42058 hi g aux_sym_5952
  · simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_neg h7, eq_zero_of_finset_lem_48]
    exact le_of_eq (aux_eq_zero_lem_1076 _)

end aux_sym_10207.AuxNs205.MeasureGaloisNs12
