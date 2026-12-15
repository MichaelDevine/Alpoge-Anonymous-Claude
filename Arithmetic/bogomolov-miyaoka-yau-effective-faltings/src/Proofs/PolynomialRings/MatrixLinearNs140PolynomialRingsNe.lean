import Proofs.ArtinGalois.MatrixLinearNs140MvpolyPolyNe
import Proofs.MatrixLinear.MatrixLinearNs140SumMem1738

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140

open Arithmetic2.CoreArithmeticNs3662

theorem polynomial_rings_ne_lem_22 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (P : Place k F) {t : F} (ht : P.nat_deg_exists_lem t < 0) (c : k) : t ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.artin_galois_eq_zero_lem_4] at ht
    exact lt_irrefl _ ht
  · rw [hL.val_fld_270 k F P c hc] at ht
    exact lt_irrefl _ ht

theorem polynomial_rings_not_lem_14 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (P : Place k F) {t : F} (ht : P.nat_deg_exists_lem t < 0) : ¬ P.suppSumProdDef 0 t := by
  rintro (h | h)
  · rw [h, P.artin_galois_eq_zero_lem_4] at ht
    exact lt_irrefl _ ht
  · exact absurd h (not_le.mpr ht)

theorem polynomial_rings_prop_of_coprime_lem_2 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : ArtinGaloisNs2148.MatrixLinearNs1476 F a b c x y P)
    (p : Fin 2 → k) (hp : ArtinGaloisNs2148.IsMvpolyPolyDerivEqZeroPred2 (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) p) :
    (∃ Q : Place k F, ∀ i, Q.suppSumProdDef 1 (![x, y] i - algebraMap k F (p i))) ∧
    ∀ Q : Place k F, (∀ i, Q.suppSumProdDef 1 (![x, y] i - algebraMap k F (p i))) →
      (∀ Q' : Place k F, (∀ i, Q'.suppSumProdDef 1 (![x, y] i - algebraMap k F (p i))) → Q' = Q) →
      ∀ i, Q.suppSumProdDef 2 (![x, y] i - algebraMap k F (p i)) := by
  have hxa : P.nat_deg_exists_lem x < 0 := by rw [hIs.pole.1]; omega
  have hyb : P.nat_deg_exists_lem y < 0 := by rw [hIs.pole.2]; omega
  have hxy : ∀ Q : Place k F, Q.suppSumProdDef 0 x → Q.suppSumProdDef 0 y := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (polynomial_rings_not_lem_14 Q hxa)
    · exact (hIs.reg Q hQP).2
  have hyx : ∀ Q : Place k F, Q.suppSumProdDef 0 y → Q.suppSumProdDef 0 x := fun Q hQ => by
    by_cases hQP : Q = P
    · subst hQP; exact absurd hQ (polynomial_rings_not_lem_14 Q hyb)
    · exact (hIs.reg Q hQP).1
  have hc := matrix_linear_ne_zero_of_coprime_lem_6 hL ha hb hab hIs
  obtain ⟨hm1, core_arithmetic_eq_lem_3242⟩ := nat_deg_eq_lem_140 (a := a) (b := b) c
  obtain ⟨hm0, core_arithmetic_exists_lem_828⟩ := mvpoly_poly_nat_deg_eq_lem_32 (a := a) c (by omega) (by omega) hc
  have hpx := sum_mem_lem_1738 hL P x a (by omega) hIs.pole.1 fun Q hQ => (hIs.reg Q hQ).1
  have hpy := sum_mem_lem_1738 hL P y b (by omega) hIs.pole.2 fun Q hQ => (hIs.reg Q hQ).2
  have heq : MvPolynomial.aeval ![x, y] (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) = 0 := hIs.eq
  have hX := artin_galois_prop_of_mvpoly_poly_lem_130 hL 0 1 (by decide) ![x, y] (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) heq hm1
    (by rw [core_arithmetic_eq_lem_3242]; simpa using hpx.symm) (by simpa using hIs.gen) (by simpa using hxy)
    (by simpa using polynomial_rings_ne_lem_22 hL P hxa) p hp.1
  have hY := artin_galois_prop_of_mvpoly_poly_lem_130 hL 1 0 (by decide) ![x, y]
    (MvPolynomial.C (c (b, 0))⁻¹ * ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) (by rw [map_mul, heq, mul_zero]) hm0
    (by rw [core_arithmetic_exists_lem_828]; simpa using hpy.symm) (by rw [Set.pair_comm]; simpa using hIs.gen)
    (by simpa using hyx) (by simpa using polynomial_rings_ne_lem_22 hL P hyb) p
    (by rw [map_mul, hp.1, mul_zero])
  refine ⟨hX.1, fun Q hQ hu i => ?_⟩
  fin_cases i
  · exact hX.2 Q hQ hu (hp.2 1)
  · refine hY.2 Q hQ hu ?_
    rw [MvPolynomial.pderiv_C_mul, map_mul, hp.2 0, mul_zero]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140
