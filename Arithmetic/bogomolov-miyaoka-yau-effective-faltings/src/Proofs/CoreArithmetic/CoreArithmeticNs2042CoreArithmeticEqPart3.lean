import Proofs.CoreArithmetic.CoreArithmeticNs2042CmfieldProperties

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem core_arithmetic_eq_lem_5416 {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.CoreArithmeticNs212 n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem matrix_linear_prop_lem_332 {n : ℕ} (i : Fin n) (l : List (Fin n)) : abs_sum_exists_of_deg_lem (i :: l) = gen i * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private def coreArithmeticDef_2182 {m n : ℕ} (f : Fin m → Order.CoreArithmeticNs212 n) (hf : ∀ i, f i * f i = 1) :
    Order.CoreArithmeticNs212 m →* Order.CoreArithmeticNs212 n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem core_arithmetic_eq_lem_14230 {m n : ℕ} (f : Fin m → Order.CoreArithmeticNs212 n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : coreArithmeticDef_2182 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem core_arithmetic_eq_lem_5850 {m n : ℕ} (φ : Order.CoreArithmeticNs212 m →* Order.CoreArithmeticNs212 n) (l : List (Fin m)) :
    φ (abs_sum_exists_of_deg_lem l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons p l ih => rw [matrix_linear_prop_lem_332, map_mul, ih]; simp

private theorem core_arithmetic_le_of_prime_lem_10 {n : ℕ} (submodule_le_lem_172 : DyadicSignedPlaquetteExpansion) (g : Order.CoreArithmeticNs212 n) : ∃ l, abs_sum_exists_of_deg_lem l = g :=
  ((submodule_le_lem_172 n g).exists).imp fun _ h => h.2

private theorem abs_eq_lem_262 {e : Sym2 V} (he : e.IsDiag) : CoreArithmeticNs52.matrix_lt_lem e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [CoreArithmeticNs52.matrix_lt_lem]

private noncomputable def coreArithmeticDef_1938 (j : Fin d ↪o Fin D) (p : Fin D) : Order.CoreArithmeticNs212 d :=
  ((partialInv j p).map gen).getD 1

private theorem core_arithmetic_lt_lem_272 (j : Fin d ↪o Fin D) (p : Fin D) : coreArithmeticDef_1938 j p * coreArithmeticDef_1938 j p = 1 := by
  unfold coreArithmeticDef_1938
  cases partialInv j p <;> simp [core_arithmetic_eq_lem_5416]

private theorem core_arithmetic_eq_lem_12496 (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (coreArithmeticDef_1938 j)).prod = abs_sum_exists_of_deg_lem (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold coreArithmeticDef_1938
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, matrix_linear_prop_lem_332]; simp

private theorem core_arithmetic_eq_lem_19652 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : SchemesCurvesNs66 j ε ε') (l : List (Fin D)) (v : V) :
    sum_eq_lem_1714 ε v (l.filterMap (partialInv j)) =
      ((sum_eq_lem_1714 ε' v l).1, (sum_eq_lem_1714 ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have h_eq_hyp_6898 := abs_eq_lem_262 (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases core_arithmetic_eq_lem_15176 : v ∈ ε' p <;> simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, h_eq_hyp_6898, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ core_arithmetic_eq_lem_15176
        simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ core_arithmetic_eq_lem_15176
        simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, hv', ih]

private theorem core_arithmetic_eq_lem_11650 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : SchemesCurvesNs66 j ε ε') (l : List (Fin d)) (v : V) :
    sum_eq_lem_1714 ε' v (l.map j) = ((sum_eq_lem_1714 ε v l).1, (sum_eq_lem_1714 ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [sum_eq_lem_1714]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ core_arithmetic_eq_lem_15176
      simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ core_arithmetic_eq_lem_15176
      simp [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, hv', ih]

private theorem abs_mem_lem_396 (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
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

theorem core_arithmetic_eq_lem_13802 : IsCoreArithmeticEqPred874 := by
  intro IsCombinatoricsGraphIffPred16 d D V _ _ j ε ε' h
  let π := coreArithmeticDef_2182 (coreArithmeticDef_1938 j) (core_arithmetic_lt_lem_272 j)
  let σ := coreArithmeticDef_2182 (fun i => gen (j i)) fun i => core_arithmetic_eq_lem_5416 (j i)
  have hπ : ∀ l, π (abs_sum_exists_of_deg_lem l) = abs_sum_exists_of_deg_lem (l.filterMap (partialInv j)) := by
    intro l
    rw [core_arithmetic_eq_lem_5850, ← core_arithmetic_eq_lem_12496]
    simp only [π, core_arithmetic_eq_lem_14230]
  have hσ : ∀ l, σ (abs_sum_exists_of_deg_lem l) = abs_sum_exists_of_deg_lem (l.map j) := by
    intro l
    rw [core_arithmetic_eq_lem_5850]
    simp only [σ, core_arithmetic_eq_lem_14230, abs_sum_exists_of_deg_lem, List.map_map]
    rfl
  have hw := IsCombinatoricsGraphIffPred16.val_fld_4346 (d := d) V ε
  have hw' := IsCombinatoricsGraphIffPred16.val_fld_4346 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, core_arithmetic_eq_lem_14230, coreArithmeticDef_1938, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, core_arithmetic_eq_lem_14230]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, core_arithmetic_eq_lem_14230, coreArithmeticDef_1938, hn, Option.map_none, Option.getD_none]
  · rw [coreArithmeticDef_36, coreArithmeticDef_36, hπ, abs_mem_lem_396]
  · obtain ⟨l, rfl⟩ := core_arithmetic_le_of_prime_lem_10 IsCombinatoricsGraphIffPred16.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      core_arithmetic_eq_lem_19652 j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := core_arithmetic_le_of_prime_lem_10 IsCombinatoricsGraphIffPred16.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      core_arithmetic_eq_lem_11650 j ε ε' h]
    exact ⟨rfl, rfl⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2042
