import Proofs.ArtinGalois.ArtinGaloisNs50AbsExistsComputable
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticModel

namespace CoreArithmeticNs2522.ArtinGaloisNs50

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem computable_exists_lem_36 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (computable_exists_lem_14 hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass] {β δ : α → AlgebraicNumbers} {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] IsPrimeNormEqPred IsPrimeNormExistsPred2

theorem abs_exists_of_computable_lem (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : MatrixLinearNs1568 (Fin (g a)) (r a), (∃ t, PolynomialRingsNs1402.up x = c a • t) → (∃ t, PolynomialRingsNs1402.up y = c a • t) →
      IsPrimeNormExistsPred2 (δ a) (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (r a)) (ν a) x)
        (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (r a)) (ν a) '' {b' | ∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up y + q a • t}) := by
  classical
  have n := computable_eq_lem_194 hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_eq_lem_10 .fst
  have p := computable_exists_lem_14 (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := computable_eq_lem_996 (computable_eq_lem_272 (n.comp .fst) p) (computable_eq_lem_20 (hν.comp π) .snd (const 0))
  have d := computable_eq_lem_722 abs_mem_of_computable_lem_6 (mvpoly_poly_eq_lem_28 (hδ.comp π) (mvpoly_poly_eq_lem_28 (computable_eq_lem_20 (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (computable_mem_lem_2 (computable_mem_lem_2 (computable_iff_lem_10 (computable_exists_lem_36 (hg.comp π) (hr.comp π) .snd (hc.comp π)) (computable_iff_lem_10
    (computable_exists_lem_36 (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_8 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computable_eq_lem_1314 (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (matrixLinearDef_288 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).AbsStruct46 ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_eq_lem_666 hg hk)
  refine (computable_eq_lem_1214 (computable_mem_lem_2 (computable_iff_lem_10 (computable_eq_zero_lem_10 (hg.comp .fst) (T.comp .fst) .snd)
    (abs_exists_of_computable_lem (hg.comp .fst) (hδ.comp .fst) (computable_eq_lem_20 (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((core_arithmetic_eq_lem_300 N (const 9)).comp .fst) ((core_arithmetic_eq_lem_300 N (const 3)).comp .fst))) (computable_eq_lem_194 hg T))
        (artin_galois_prop_of_computable_lem hg hδ hk hm (core_arithmetic_eq_lem_300 (mul (const 16) (computable_eq_lem_666 hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.core_arithmetic_eq_of_log_prime_lem, h.fixed⟩⟩

end ArtinGaloisNs50

open ArtinGaloisNs50 SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

theorem artin_galois_eq_lem_6634 (h : ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 → ComputableStruct4) : IsComputableExistsPred62 := by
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
      (artinGaloisDef_20 x.1.2.1 x.2).AbsStruct18 ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computable_eq_lem_200 (computable_eq_lem_10 (snd .fst)) (witt_subspace_eq_lem_1118 (const 2) (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst)))) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd))
      (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 x)) (computable_eq_lem_10 (snd x)) (snd (snd (computable_eq_lem_10 x)))
  have u : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).AbsStruct46 ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computable_eq_lem_1314 (computable_eq_lem_10 (snd .fst)) (witt_subspace_eq_lem_1118 (const 3) (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst)))) (computable_eq_lem_10 (snd (computable_eq_lem_10 x)))
      (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd)) (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 x)) (computable_eq_lem_10 (snd x))
  refine ⟨_, computable_eq_lem_996 (computable_eq_lem_272 L (computable_eq_lem_1214 (computable_eq_lem_1214 (computable_dvd_lem_2 (const 9) (computable_eq_lem_10 (computable_eq_lem_10 .snd))) (computable_eq_lem_1214 v (computable_eq_lem_1214 w u)))
    (computable_eq_lem_590 (computable_eq_lem_26 (computable_eq_lem_10 (snd (snd x)))) (snd (computable_eq_lem_10 .snd)))))
    (mvpoly_poly_eq_lem_28 (computable_eq_lem_10 (snd (snd x))) (computable_eq_lem_1338 (computable_eq_lem_946 (computable_eq_lem_10 (snd .fst))
      (computable_eq_lem_10 (computable_eq_lem_10 .snd))) (snd (computable_eq_lem_10 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, polynomialRingsDef_824 l v⟩
  · obtain ⟨y, p, rfl⟩ := core_arithmetic_iff_lem_4 v fun z q => (s H z).2 (o.2 z q)
    have l := (LinearRecurrenceNs142.ArtinGaloisNs1542.linear_recurrence_iff_lem_106.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, polynomialRingsDef_824 l v⟩

end CoreArithmeticNs2522
