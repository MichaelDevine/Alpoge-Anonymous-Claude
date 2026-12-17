import Proofs.NumberField.NumberFieldMatrixFinrank3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs4268
variable {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem aux_sym_441 (C : A.AuxStruct209 k R H N z) (v : Fin k) (a b : A.F) : C.E.aux_sym_378 v (a, b) = a - (N v : A.F) * b := by
  simp [aux_sym_10033.AuxStruct29.aux_sym_378, C.E.cast v, C.aux_sym_9587 v, aux_sym_9362, AuxNs2799.aux_sym_118]
  ring

theorem aux_sym_90 (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.aux_sym_10349 ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [aux_sym_441, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem aux_lem_29698 (C : A.AuxStruct209 k R H N z) {a b : A.F} (hp : C.E.aux_sym_10349 (a, b)) : C.E.aux_sym_10349 (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [aux_sym_441] at h ⊢
    linear_combination -h

theorem aux_eq_lem_12023 (C : A.AuxStruct209 k R H N z) : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]

theorem aux_eq_lem_14338 (s : A.AuxStruct4) (Q e : ℕ) :
    aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) e) = aux_sym_10033.aux_sym_8762 ((s : A.F), (Q : A.F)) e := by
  rw [aux_sym_137, aux_sym_10033.eq_of_ring_hom_lem_368]
  simp

theorem aux_eq_lem_5442 (s : A.AuxStruct4) (Q e : ℕ) :
    aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) e) = aux_sym_10033.auxDef_4167 (Q : A.F) (-(s : A.F)) e := by
  rw [aux_sym_137, aux_sym_10033.eq_of_ring_hom_lem_163]
  simp

theorem fin (C : A.AuxStruct209 k R H N z) {p : A.F × A.F} (hp : C.E.aux_sym_10349 p) : A.AuxNs1526 (C.E.aux_sym_347 p) := by
  rw [← C.E.aux_eq_lem_13012 hp]
  refine ⟨(C.E.aux_lem_23067.image (·.aux_sym_347 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_9634, C.E.aux_eq_lem_8791 _ hp.1]
  exact AuxStruct26.AuxNs457.map _ (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) _ _).1

theorem aux_lem_5670 (C : A.AuxStruct209 k R H N z) {p : A.F × A.F} (hp : C.E.aux_sym_10349 p) : aux_sym_10033.AuxNs2652 (C.E.aux_sym_347 p) (k * R) := by
  rw [← C.E.aux_eq_lem_13012 hp, ← aux_eq_lem_12023 C]
  exact C.E.aux_lem_3719 hp.1

theorem aux_sym_181 (C : A.AuxStruct209 k R H N z) {p : A.F × A.F} (hp : C.E.aux_sym_10349 p) : (C.E.aux_sym_347 p).aux_sym_181 = ∑ v, (z v).aux_sym_181 := by
  rw [← C.E.aux_eq_lem_13012 hp, C.E.sum_eq_lem_765 hp.1]
  simp [C.aux_sym_5829]

theorem aux_lem_578 (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    C.E.aux_decl_973 (j + 1) ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.aux_decl_973 j).map (aux_sym_137 (aux_sym_10033.auxDef_4167 (Q : A.AuxStruct4) (-s) j)) := by
  have hp := aux_sym_90 C hs hQ
  rw [aux_eq_lem_14338, aux_eq_lem_5442, aux_sym_10033.aux_eq_lem_10214 hp.1, ← C.E.aux_eq_lem_15587 (aux_lem_29698 C hp) j, AuxStruct26.Sub.aux_eq_lem_36,
    inf_comm]

theorem aux_lem_24248 (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) (j : ℕ) :
    (C.E.aux_decl_973 (j + 1)).map (aux_sym_137 (aux_sym_10033.aux_sym_8762 (s, (Q : A.AuxStruct4)) (j + 1))) =
      (aux_decl_476 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := aux_sym_90 C hs hQ
  have idx : C.E.aux_sym_204 ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [aux_sym_10033.AuxStruct29.aux_sym_204, aux_eq_lem_12023, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [aux_decl_476, C.E.aux_eq_lem_9223 hp, aux_eq_lem_14338]
  exact congrArg (fun e => (C.E.aux_decl_973 e).map (aux_sym_10033.aux_sym_8762 ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem finset_sum_eq_lem_128 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem finset_sum_mem_lem_55 (C : A.AuxStruct209 k R H N z) {p : A.F × A.F} (hp : C.E.aux_sym_10349 p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (aux_sym_3844.aux_sym_6360 (C.E.aux_decl_973 j) - j * aux_sym_3844.aux_sym_6360 ((C.E.aux_sym_347 p).step ((k * R : ℕ) - (j : ℝ)))) =
      aux_sym_2804 (C.E.aux_sym_347 p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.finset_sum_eq_lem_157 hp.1, C.E.aux_eq_lem_13012 hp, aux_eq_lem_12023 C]
  rw [(aux_lem_5670 C hp).aux_sym_9005, A.aux_sym_127, mul_one, Finset.sum_sub_distrib, finset_sum_eq_lem_128, ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end AuxNs4268

theorem aux_lem_4312 : AuxNs4268 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := AuxNs4268.aux_sym_90 C hs hQ
  ⟨AuxNs4268.fin C hp, AuxNs4268.aux_lem_5670 C hp, AuxNs4268.aux_sym_181 C hp,
    fun j => ⟨AuxNs4268.aux_lem_578 C hs hQ j, AuxNs4268.aux_lem_24248 C hs hQ j⟩, AuxNs4268.finset_sum_mem_lem_55 C hp⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
