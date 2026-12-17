import Proofs.Polynomial.PolyMatrixRingHom
import Proofs.Computability.ComputableExists
import Proofs.Polynomial.PolyComputableListIff

namespace AuxNs4304

open SchemeGaloisNs Polynomial aux_sym_9224.aux_sym_7783

attribute [local irreducible] Computable

variable [Primcodable aux_sym_4014] [ComputableClass]

theorem list_lem_15 : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014) × ℕ) × ℕ =>
    listSumDef_13 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold listSumDef_13 listSumDef auxDef_10726 auxDef_9068
  exact aux_eq_lem_7371 (by fun_prop) (by fun_prop)

theorem list_ne_zero_lem_2 : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ ringHomComplexDef (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (auxDef_12421 l) []).getD (auxDef_12421 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := computable_iff_lem_3
  obtain ⟨e, he⟩ := AuxNs1944.exists_of_computable_lem ComputableClass.add ComputableClass.mul
  obtain ⟨R, hR, mem⟩ := aux_sym_9224.AuxNs810.computable_list_iff_lem_5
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
  have some {P : ((ℕ × ℕ × ℕ) × List (List aux_sym_4014)) × aux_sym_4014 → Prop} (k : ComputablePred P) := aux_lem_10112 (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List aux_sym_4014) => x.1.2.2 := by fun_prop
  refine (aux_lem_30575 (aux_eq_lem_7371 c₂ (.const 0)).not (aux_lem_30575 (aux_lem_25522 (.const 8) c₁) (aux_lem_30575 (aux_lem_25522 c₁ c₂)
    (some (aux_lem_30575 root (aux_lem_30575 null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun h_step_21241 =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ h_step_21241 hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end AuxNs4304
