module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem eq_of_ring_hom_finset_lem_7 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (polyFinsetDef_3 r T i j l).map f = polyFinsetDef_3 (f ∘ r) T i j l := by
  unfold polyFinsetDef_3
  split_ifs <;> simp

private theorem eval_eq_of_finset_lem_3 {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (polyFinsetDef_3 (auxDef_3910 a) T i j l').eval (auxDef_3910 a (l, i, j, i)) *
      (if l' ∈ T then auxDef_3910 a (j, i, l, l') else auxDef_3910 a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold polyFinsetDef_3
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, auxDef_3910]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, auxDef_3910]
    field_simp
    ring

private theorem alg_hom_aeval_mem_of_finset_lem {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (polyFinsetDef_3 (auxDef_3910 a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold polyFinsetDef_3
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, auxDef_3910, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, auxDef_3910, map_div₀]
    field_simp
    ring

private theorem aux_mem_lem_1735 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AuxNs2057 k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ polySubmoduleCoeffDef F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem mem_of_finset_lem_87 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : AuxNs2057 k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (aux_sym_7472 : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    polyFinsetDef_3 r T i j l ∈ polySubmoduleCoeffDef F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold polyFinsetDef_3
  split_ifs with h
  · convert aux_mem_lem_1735 F (F.mono (by norm_num) (neg_mem (aux_sym_7472 h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert aux_mem_lem_1735 F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem aux_lem_26532 : ringHomAlgHomFinsetDef :=
  fun _ _ _ => ⟨fun _ _ _ _ => eq_of_ring_hom_finset_lem_7, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    eval_eq_of_finset_lem_3 ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    alg_hom_aeval_mem_of_finset_lem t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ aux_sym_7472 hout =>
    mem_of_finset_lem_87 F aux_sym_7472 hout⟩

end aux_sym_5167.aux_sym_3096.AuxNs150
