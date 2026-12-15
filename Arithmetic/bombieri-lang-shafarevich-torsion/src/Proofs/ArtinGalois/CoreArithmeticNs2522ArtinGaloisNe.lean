import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableIff24
import Proofs.LinearRecurrence.CoreArithmeticNs2522LinearRecurrenceEq
import Proofs.LinearRecurrence.CoreArithmeticNs2522LinearRecurrenceIff
import Proofs.ArtinGalois.ArtinGaloisNs50ComputableExists36

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField ArtinGaloisNs50

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → AlgebraicNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}

attribute [local irreducible] Computable in
private theorem artin_galois_ne_zero_of_computable_lem_4 : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      CoreArithmeticNs2912 z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (artinGaloisDef_1424 l) []).getD (artinGaloisDef_1424 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := computable_iff_lem_24
  obtain ⟨e, he⟩ := ArtinGaloisNs790.core_arithmetic_exists_of_computable_lem ComputableTypeclass.add ComputableTypeclass.mul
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
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List AlgebraicNumbers)) × AlgebraicNumbers => x.1.1.2.2 := by fun_prop
  refine (computable_eq_lem_1214 (computable_eq_lem_590 c₂ (.const 0)).not (computable_eq_lem_1214 (computable_dvd_lem_2 (.const 8) c₁) (computable_eq_lem_1214 (computable_dvd_lem_2 c₁ c₂) (computable_eq_lem_1214 root (computable_eq_lem_1214 null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun h_dvd_hyp_98 => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ h_dvd_hyp_98 hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := core_arithmetic_eq_lem_68.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := core_arithmetic_eq_lem_68.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem computable_ne_zero_lem_4 (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (matrixLinearDef_288 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).ConvexMeasureNs1206 (β a) (q a) (d a) := by
  have x := computable_mem_lem_2 (computable_iff_lem_10 (computable_exists_lem_36 (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (computable_mem_lem .snd (hC.comp .fst))) (computable_eq_lem_194 hg hk)
  refine (computable_eq_lem_1214 (computable_dvd_lem_2 (mul (mul hq hq) (factorial_2 hd)) hk) (computable_eq_lem_1214 x (computable_eq_lem_722 artin_galois_ne_zero_of_computable_lem_4
    (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 hg (mvpoly_poly_eq_lem_28 (mul (const 16) hk) (computable_eq_lem_666 hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [artinGaloisDef_112, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [artinGaloisDef_112, wittSubspaceDef_174, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end CoreArithmeticNs2522
