import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic2238
import Proofs.CoreArithmetic.CoreArithmeticExistsPart2
import Proofs.LinearRecurrence.LinearRecurrenceNs24ComputableIff14

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 Polynomial LinearRecurrenceNs142.LinearRecurrenceNatNs8

attribute [local irreducible] Computable

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass]

theorem linear_recurrence_eq_of_computable_lem_38 : ComputablePred fun x : ((((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers) × ℕ) × ℕ =>
    IsCoreArithmeticEqPred2860 x.1.1.1.1.1 x.1.1.1.1.2.1 x.1.1.1.1.2.2 x.1.1.2 (fun L B => (x.1.1.1.2.getD L []).getD B 0) x.1.2 x.2 := by
  unfold IsCoreArithmeticEqPred2860 coreArithmeticDef_28 coreArithmeticDef_2238 coreArithmeticDef_1894
  exact computable_eq_lem_590 (by fun_prop) (by fun_prop)

theorem linear_recurrence_ne_zero_of_computable_lem : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧
    x.1.2.1 ∣ x.1.2.2 ∧ IsArtinGaloisExistsPred12 (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (artinGaloisDef_1424 l) []).getD (artinGaloisDef_1424 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := computable_ne_zero_lem_2
  obtain ⟨e, he⟩ := ArtinGaloisNs790.core_arithmetic_exists_of_computable_lem ComputableTypeclass.add ComputableTypeclass.mul
  obtain ⟨R, hR, mem⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.computable_iff_lem_14
  let y (x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) : List AlgebraicNumbers := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (coreArithmeticDef_28 (x.1.2.1 * x.1.2.2) x.1.1 (coreArithmeticDef_2238 x.1.2.2 x.1.1 j) (coreArithmeticDef_1894 x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y coreArithmeticDef_28 coreArithmeticDef_2238 coreArithmeticDef_1894
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    computable_eq_lem_1214 (computable_eq_lem_590 (by fun_prop) (.const 1)) (computable_mem_lem_4 (computable_iff_lem_10 (computable_eq_lem_590 (by fun_prop) (.const 1)) (computable_eq_lem_590 .snd (.const 0))) (by fun_prop))
  have null := computable_eq_lem_722 (LinearRecurrenceNs82.linear_recurrence_ne_zero_of_computable_lem_2 he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          IsCoreArithmeticEqPred2860 x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine computable_mem_lem_4 ?_ (by fun_prop)
    refine computable_mem_lem_4 ?_ (by fun_prop)
    exact linear_recurrence_eq_of_computable_lem_38
  have some {P : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers → Prop} (k : ComputablePred P) := computable_exists_lem_16 (r := fun x ζ => P (x, ζ)) k
    (l := fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => R (2 * x.1.2.2 ^ 2)) (by fun_prop)
  have c₁ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.1 := by fun_prop
  have c₂ : Computable fun x : (ℕ × ℕ × ℕ) × List (List AlgebraicNumbers) => x.1.2.2 := by fun_prop
  refine (computable_eq_lem_1214 (computable_eq_lem_590 c₂ (.const 0)).not (computable_eq_lem_1214 (computable_dvd_lem_2 (.const 8) c₁) (computable_eq_lem_1214 (computable_dvd_lem_2 c₁ c₂)
    (some (computable_eq_lem_1214 root (computable_eq_lem_1214 null rule)))))).of_eq
    fun ⟨⟨g, N, M⟩, w⟩ => and_congr_right fun M₀ => and_congr_right fun h_dvd_hyp_98 =>
        and_congr_right fun hM => ?_
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  refine .trans (exists_congr fun ζ => ?_) (h g N M (fun L B => (w.getD L []).getD B 0)
    (fun j => (y ((g, N, M), w)).getD j 0) M₀ h_dvd_hyp_98 hM fun j l => by simp [y, l]).symm
  simp only [List.mem_range, ← and_assoc]
  refine and_congr_left' (and_congr_left' (and_congr_left' ⟨fun k => .mk_of_lt _ pos k.1.2 fun d a b c =>
    a.ne' (k.2 d b c), fun k => ⟨⟨(mem _ _).2 ⟨X ^ (2 * M ^ 2) - C 1, X_pow_sub_C_ne_zero pos 1,
      natDegree_X_pow_sub_C.le, fun i => ?_, by simp [k.pow_eq_one]⟩, k.pow_eq_one⟩, fun d a b =>
        Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩⟩))
  rw [coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> simp <;> omega

end CoreArithmeticNs2522
