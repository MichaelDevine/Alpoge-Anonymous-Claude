module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem core_arithmetic_eq_lem_17412 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (wittSubspaceDef_452 r T i j l).map f = wittSubspaceDef_452 (f ∘ r) T i j l := by
  unfold wittSubspaceDef_452
  split_ifs <;> simp

private theorem core_arithmetic_mem_of_inj_lem_2 {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (wittSubspaceDef_452 (wittSubspaceDef_328 a) T i j l').eval (wittSubspaceDef_328 a (l, i, j, i)) *
      (if l' ∈ T then wittSubspaceDef_328 a (j, i, l, l') else wittSubspaceDef_328 a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold wittSubspaceDef_452
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, wittSubspaceDef_328]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, wittSubspaceDef_328]
    field_simp
    ring

private theorem core_arithmetic_mem_of_inj_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (wittSubspaceDef_452 (wittSubspaceDef_328 a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold wittSubspaceDef_452
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, wittSubspaceDef_328, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, wittSubspaceDef_328, map_div₀]
    field_simp
    ring

private theorem core_arithmetic_mem_lem_824 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : CoreArithmeticNs1146 k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ submoduleDef_124 F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem core_arithmetic_mem_lem_1020 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : CoreArithmeticNs1146 k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (core_arithmetic_prop_lem_2620 : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    wittSubspaceDef_452 r T i j l ∈ submoduleDef_124 F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold wittSubspaceDef_452
  split_ifs with h
  · convert core_arithmetic_mem_lem_824 F (F.mono (by norm_num) (neg_mem (core_arithmetic_prop_lem_2620 h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert core_arithmetic_mem_lem_824 F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem core_arithmetic_eq_lem_20448 : InjStruct8 :=
  fun _ _ _ => ⟨fun _ _ _ _ => core_arithmetic_eq_lem_17412, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    core_arithmetic_mem_of_inj_lem_2 ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    core_arithmetic_mem_of_inj_lem_4 t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ core_arithmetic_prop_lem_2620 hout =>
    core_arithmetic_mem_lem_1020 F core_arithmetic_prop_lem_2620 hout⟩

end Arithmetic2.CurveReduction.WittSubspaceNs32
