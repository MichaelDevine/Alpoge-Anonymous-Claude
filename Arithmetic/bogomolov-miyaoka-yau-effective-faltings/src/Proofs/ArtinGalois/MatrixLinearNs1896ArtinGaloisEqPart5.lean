import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs1546

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem artin_galois_eq_lem_6732 (a : ℤ) (D : ArtinGaloisNs28 K) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 ((a : ℚ) • D) V = matrix_linear_le_lem_4 D V ^ a := by
  cases a with
  | ofNat m => simpa using abs_sum_prod_mem_lem_12 m D V
  | negSucc m =>
    have h := abs_sum_prod_mem_lem_12 (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, artin_galois_eq_lem_1982, zpow_negSucc, h]

theorem abs_eq_lem_706 {N : ArtinGaloisNs28 K} (h : PolynomialRingsNs30 L Ω K N) (a : ℤ) : PolynomialRingsNs30 L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.polynomial_rings_eq_zero_lem_4 m
  | negSucc m =>
    have h' := (h.polynomial_rings_eq_zero_lem_4 (m + 1)).mvpoly_poly_eq_lem_14
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem InjMvpolyPolyStruct (S : WittSubspaceNs1120 K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, ArtinGaloisMemNs R ∧
    ∀ V : ValuationSubring K, matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : ArtinGaloisMemNs (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := val_exists_lem_178 (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := val_le_lem_96 (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem artin_galois_eq_lem_8954 (S : WittSubspaceNs1120 K) (q : ℚ) : PolynomialRingsNs30 L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := InjMvpolyPolyStruct S q.den_nz
  refine (abs_eq_lem_706 (artin_galois_eq_lem_7160 (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply artin_galois_iff_lem_14 q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← abs_sum_prod_mem_lem_12, h1, artin_galois_eq_lem_6732, val_eq_lem_14, artin_galois_eq_lem_6732, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end ArtinGaloisNs1546

theorem ArtinGaloisNs1546 : IsWittSubspaceEqPred1406 := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D artin_galois_eq_lem_1876 fun S q D _ _ ih => (ArtinGaloisNs1546.artin_galois_eq_lem_8954 S q).add ih

end Arithmetic2.Parshin.MatrixLinearNs1896
