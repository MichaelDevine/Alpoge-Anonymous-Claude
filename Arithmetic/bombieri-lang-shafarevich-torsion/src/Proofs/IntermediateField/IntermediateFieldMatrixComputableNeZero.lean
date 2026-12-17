import Proofs.Matrix.MatrixRingHomComplexIff
import Proofs.Polynomial.PolyComputableList
import Proofs.Matrix.MatrixSubmoduleLinearMapIff3
import Proofs.IntermediateField.IntermediateFieldMatrixComputableEq2

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783 IntermediateField AuxNs255

variable [Primcodable aux_sym_4014] [ComputableClass] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → aux_sym_4014}
  {C : α → List ℕ} {W V F : α → List (List aux_sym_4014)} {ν O : α → List aux_sym_4014}

attribute [local irreducible] Computable in
private theorem list_ne_zero_lem_4 : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      AuxNs4983 z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (auxDef_12421 l) []).getD (auxDef_12421 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := ring_hom_complex_iff_lem_9
  obtain ⟨e, he⟩ := AuxNs1944.exists_of_computable_lem ComputableClass.add ComputableClass.mul
  let y (x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014)) : List aux_sym_4014 := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (listSumDef (x.1.2.1 * x.1.2.2) x.1.1 (auxDef_10726 x.1.2.2 x.1.1 j) (auxDef_9068 x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y listSumDef auxDef_10726 auxDef_9068
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    aux_lem_30575 (aux_eq_lem_7371 (by fun_prop) (.const 1)) (mem_of_computable_list_lem (aux_lem_13042 (aux_eq_lem_7371 (by fun_prop) (.const 1)) (aux_eq_lem_7371 .snd (.const 0))) (by fun_prop))
  have null := aux_lem_18339 (aux_sym_5196.list_ne_zero_lem_3 he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          listSumDef_13 x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine mem_of_computable_list_lem ?_ (by fun_prop)
    refine mem_of_computable_list_lem ?_ (by fun_prop)
    exact list_lem_15
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 => x.1.1.2.2 := by fun_prop
  refine (aux_lem_30575 (aux_eq_lem_7371 c₂ (.const 0)).not (aux_lem_30575 (aux_lem_25522 (.const 8) c₁) (aux_lem_30575 (aux_lem_25522 c₁ c₂) (aux_lem_30575 root (aux_lem_30575 null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun h_step_21241 => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ h_step_21241 hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := ring_hom_complex_iff_lem.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := ring_hom_complex_iff_lem.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem ne_zero_of_computable_lem_2 (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (aux_sym_2098 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AuxNs3805 (β a) (q a) (d a) := by
  have x := mem_of_computable_lem (aux_lem_13042 (eq_of_computable_lem_8 (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (aux_mem_lem_410 .snd (hC.comp .fst))) (computable_list_lem_3 hg hk)
  refine (aux_lem_30575 (aux_lem_25522 (mul (mul hq hq) (aux_decl_18 hd)) hk) (aux_lem_30575 x (aux_lem_18339 list_ne_zero_lem_4
    (aux_sym_352 (aux_sym_352 (aux_sym_352 hg (aux_sym_352 (mul (const 16) hk) (computable_lem_428 hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← list_iff_lem_7 (auxDef_227 _ _), ← aux_sym_1975]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [aux_sym_608, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [aux_sym_608, auxDef_1742, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end AuxNs4304
