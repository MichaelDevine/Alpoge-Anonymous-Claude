import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem aux_sym_2502 {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.aux_sym_348 n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem aux_lem_4608 {n : ℕ} (i : Fin n) (l : List (Fin n)) : aux_sym_133 (i :: l) = gen i * aux_sym_133 l := by
  simp [aux_sym_133]

private def auxDef_10373 {m n : ℕ} (f : Fin m → Order.aux_sym_348 n) (hf : ∀ i, f i * f i = 1) :
    Order.aux_sym_348 m →* Order.aux_sym_348 n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem aux_eq_lem_9165 {m n : ℕ} (f : Fin m → Order.aux_sym_348 n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : auxDef_10373 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem prod_eq_of_list_lem_3 {m n : ℕ} (φ : Order.aux_sym_348 m →* Order.aux_sym_348 n) (l : List (Fin m)) :
    φ (aux_sym_133 l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons p l ih => rw [aux_lem_4608, map_mul, ih]; simp

private theorem aux_lem_5379 {n : ℕ} (aux_sym_6672 : AuxNs40) (g : Order.aux_sym_348 n) : ∃ l, aux_sym_133 l = g :=
  ((aux_sym_6672 n g).exists).imp fun _ h => h.2

private theorem aux_eq_lem_2717 {e : Sym2 V} (he : e.IsDiag) : AuxNs102.aux_sym_159 e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [AuxNs102.aux_sym_159]

private noncomputable def auxDef_9274 (j : Fin d ↪o Fin D) (p : Fin D) : Order.aux_sym_348 d :=
  ((partialInv j p).map gen).getD 1

private theorem aux_eq_lem_5475 (j : Fin d ↪o Fin D) (p : Fin D) : auxDef_9274 j p * auxDef_9274 j p = 1 := by
  unfold auxDef_9274
  cases partialInv j p <;> simp [aux_sym_2502]

private theorem prod_eq_of_list_lem_9 (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (auxDef_9274 j)).prod = aux_sym_133 (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold auxDef_9274
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, aux_lem_4608]; simp

private theorem of_list_lem_47 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : AuxNs652 j ε ε') (l : List (Fin D)) (v : V) :
    aux_sym_7360 ε v (l.filterMap (partialInv j)) =
      ((aux_sym_7360 ε' v l).1, (aux_sym_7360 ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have h_step_39582 := aux_eq_lem_2717 (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases aux_sym_6589 : v ∈ ε' p <;> simp [aux_sym_7360, aux_sym_6589, h_step_39582, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases aux_sym_6589 : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ aux_sym_6589
        simp [aux_sym_7360, aux_sym_6589, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ aux_sym_6589
        simp [aux_sym_7360, aux_sym_6589, hv', ih]

private theorem eq_of_list_lem_70 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : AuxNs652 j ε ε') (l : List (Fin d)) (v : V) :
    aux_sym_7360 ε' v (l.map j) = ((aux_sym_7360 ε v l).1, (aux_sym_7360 ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases aux_sym_6589 : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ aux_sym_6589
      simp [aux_sym_7360, aux_sym_6589, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ aux_sym_6589
      simp [aux_sym_7360, aux_sym_6589, hv', ih]

private theorem finset_list_mem_lem_4 (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem aux_lem_17831 : auxDef_4123 := by
  intro aux_sym_4681 d D V _ _ j ε ε' h
  let π := auxDef_10373 (auxDef_9274 j) (aux_eq_lem_5475 j)
  let σ := auxDef_10373 (fun i => gen (j i)) fun i => aux_sym_2502 (j i)
  have hπ : ∀ l, π (aux_sym_133 l) = aux_sym_133 (l.filterMap (partialInv j)) := by
    intro l
    rw [prod_eq_of_list_lem_3, ← prod_eq_of_list_lem_9]
    simp only [π, aux_eq_lem_9165]
  have hσ : ∀ l, σ (aux_sym_133 l) = aux_sym_133 (l.map j) := by
    intro l
    rw [prod_eq_of_list_lem_3]
    simp only [σ, aux_eq_lem_9165, aux_sym_133, List.map_map]
    rfl
  have hw := aux_sym_4681.aux_sym_7177 (d := d) V ε
  have hw' := aux_sym_4681.aux_sym_7177 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, aux_eq_lem_9165, auxDef_9274, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, aux_eq_lem_9165]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, aux_eq_lem_9165, auxDef_9274, hn, Option.map_none, Option.getD_none]
  · rw [aux_sym_160, aux_sym_160, hπ, finset_list_mem_lem_4]
  · obtain ⟨l, rfl⟩ := aux_lem_5379 aux_sym_4681.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      of_list_lem_47 j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := aux_lem_5379 aux_sym_4681.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      eq_of_list_lem_70 j ε ε' h]
    exact ⟨rfl, rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
