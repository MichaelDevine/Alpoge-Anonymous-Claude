import Proofs.ArtinGalois.CoreArithmeticNs2522AbsMem298
import Proofs.ArtinGalois.ArtinGaloisNs50SearchProcedure

namespace CoreArithmeticNs2522.ArtinGaloisNs50

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

variable {α : Type} [Primcodable α] [Primcodable AlgebraicNumbers] [ComputableTypeclass] {g k m r s : α → ℕ} {β δ : α → AlgebraicNumbers}
  {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] IsPrimeNormEqPred IsPrimeNormExistsPred2

theorem abs_exists_of_computable_lem_2 (hν : Computable ν) : ComputablePred fun a => ∀ x y : MatrixLinearNs1568 (Fin (g a)) 8,
    IsPrimeNormExistsPred2 (δ a) (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) 8) (ν a) x)
      (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) 8) (ν a) '' {b' | ∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up y + 2 • t}) := by
  classical
  have c := computable_eq_lem_194 hg (const 8)
  have p := computable_exists_lem_14 (hg.comp (computable_eq_lem_10 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_eq_lem_996 (computable_eq_lem_272 (c.comp .fst) p) (computable_eq_lem_20 (hν.comp (computable_eq_lem_10 .fst)) .snd (const 0))
  have q := computable_eq_lem_722 abs_mem_of_computable_lem_6
    (mvpoly_poly_eq_lem_28 (hδ.comp (computable_eq_lem_10 .fst)) (mvpoly_poly_eq_lem_28 (computable_eq_lem_20 (hν.comp (computable_eq_lem_10 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computable_mem_lem_2 (computable_mem_lem_2 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_8 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem artin_galois_prop_of_computable_lem (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (linearRecurrenceDef_2 (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), PolynomialRingsNs1402.up l = r a • (PolynomialRingsNs1402.up z + k a • t) →
        ∀ i j : Fin (m a), IsPrimeNormEqPred ℚ⟮β a⟯ (δ a)
          (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD i []) l / core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_eq_lem_10 .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computable_eq_lem_942 (computable_eq_lem_20 (computable_eq_lem_20 (hV.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (snd .fst) (const [])) (snd (computable_eq_lem_10 .fst)) (const 0))
      (computable_eq_lem_20 (computable_eq_lem_20 (hV.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) .snd (const [])) (snd (computable_eq_lem_10 .fst)) (const 0))
  have u := computable_eq_lem_722 (artin_galois_eq_of_computable_lem_8 ⟨ComputableTypeclass.add, ComputableTypeclass.mul⟩)
    (mvpoly_poly_eq_lem_28 (hβ.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (mvpoly_poly_eq_lem_28 (hδ.comp (computable_eq_lem_10 (computable_eq_lem_10 .fst))) e))
  have q := computable_mem_lem_2 (computable_mem_lem_2 u (computable_eq_lem_14 (hm.comp π))) (computable_eq_lem_14 (hm.comp .fst))
  refine (computable_mem_lem_2 (computable_mem_lem_2 (computable_iff_lem_10 (computable_mem_lem .snd (hC.comp π)) (computable_iff_lem_10
    (computable_exists_lem_14 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computable_eq_lem_722 q .fst))) ((computable_eq_lem_194 hg hk).comp .fst)) (computable_eq_lem_194 hg hs)).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_36 (Equiv.refl (Fin (m a))), ← linear_recurrence_eq_lem_154,
    core_arithmetic_eq_lem_110, Equiv.refl_apply, forall_exists_index]

theorem computable_eq_lem_200 (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (matrixLinearDef_288 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AbsStruct18 ℚ⟮β a⟯ (δ a) :=
  (computable_eq_lem_1214 (abs_exists_of_computable_lem_2 hg hδ hν) (artin_galois_prop_of_computable_lem hg hδ hk hm
    (mul (const 4) (computable_eq_lem_666 hg hk)) (mul (mul (const 16) hk) (computable_eq_lem_666 hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.core_arithmetic_eq_of_log_prime_lem, h.fixed⟩⟩

end ArtinGaloisNs50

open ArtinGaloisNs50 SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

theorem artin_galois_eq_lem_7060 (h : ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 → ComputableStruct4) : IsComputableExistsPred82 := by
  intro _ c
  classical
  have : ComputableTypeclass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.computable_iff_lem_14
  have π : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computable_eq_lem_10 (snd .fst)
  have T := pow (mul (mul (const 16) (computable_eq_lem_10 .snd)) (computable_eq_lem_666 π (computable_eq_lem_10 .snd))) π
  have H := computable_eq_lem_14 (add (snd (Computable.snd (α := (AlgebraicNumbers × AlgebraicNumbers) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_eq_lem_644 (computable_eq_lem_1038 H (computable_eq_lem_1038 H H)) (computable_eq_lem_96 π
    (computable_eq_lem_10 .snd) (computable_eq_lem_10 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_eq_lem_946 π (computable_eq_lem_10 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).CoreArithmeticModelNs ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computable_eq_lem_408 (h c) (computable_eq_lem_10 (snd .fst)) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .fst)) (computable_eq_lem_10 (computable_eq_lem_10 x))
      (computable_eq_lem_10 (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd x)) (snd (snd (snd x))) (snd (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd (snd x)))
        (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst)))
  have w : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).AbsStruct18 ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    computable_eq_lem_200 (computable_eq_lem_10 (snd .fst)) (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd))
      (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 x)) (computable_eq_lem_10 (snd x)) (snd (snd (computable_eq_lem_10 x)))
  refine ⟨_, computable_eq_lem_996 (computable_eq_lem_272 L (computable_eq_lem_1214 (computable_eq_lem_1214 v w) (computable_eq_lem_590 (computable_eq_lem_26 (computable_eq_lem_10 (snd (snd x)))) (snd (computable_eq_lem_10 .snd)))))
    (mvpoly_poly_eq_lem_28 (computable_eq_lem_10 (snd (snd x))) (computable_eq_lem_1338 (computable_eq_lem_946 (computable_eq_lem_10 (snd .fst))
      (computable_eq_lem_10 (computable_eq_lem_10 .snd))) (snd (computable_eq_lem_10 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, polynomialRingsDef_824 l v⟩
  · obtain ⟨y, p, rfl⟩ := core_arithmetic_iff_lem_4 v fun z q => (s H z).2 (o.2 z q)
    have l := (LinearRecurrenceNs142.ArtinGaloisNs1542.linear_recurrence_iff_lem_106.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      polynomialRingsDef_824 l v⟩

end CoreArithmeticNs2522
