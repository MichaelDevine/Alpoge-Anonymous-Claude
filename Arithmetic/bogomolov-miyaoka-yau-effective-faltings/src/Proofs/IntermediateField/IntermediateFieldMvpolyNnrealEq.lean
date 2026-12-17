import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs3475

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [IsAlgClosed K]

theorem aux_eq_lem_10731 (a : ℤ) (D : AuxNs190 K) (V : ValuationSubring K) :
    aux_decl_53 ((a : ℚ) • D) V = aux_decl_53 D V ^ a := by
  cases a with
  | ofNat m => simpa using aux_eq_lem_6359 m D V
  | negSucc m =>
    have h := aux_eq_lem_6359 (m + 1) D V
    rw [Int.cast_negSucc, neg_smul, aux_eq_lem_3284, zpow_negSucc, h]

theorem aux_lem_15104 {N : AuxNs190 K} (h : AuxNs111 L Ω K N) (a : ℤ) : AuxNs111 L Ω K ((a : ℚ) • N) := by
  cases a with
  | ofNat m => simpa using h.aux_lem_143 m
  | negSucc m =>
    have h' := (h.aux_lem_143 (m + 1)).aux_sym_191
    rw [← neg_smul] at h'
    rwa [Int.cast_negSucc]

theorem aux_decl_388 (S : aux_sym_10109 K) {n : ℕ} (hn : n ≠ 0) : ∃ R : Finset K, aux_sym_6166 R ∧
    ∀ V : ValuationSubring K, aux_decl_53 (aux_decl_224 K R) V ^ n = S.1.sup V.valuation := by
  choose r hr using fun s : K => IsAlgClosed.exists_pow_nat_eq s (Nat.pos_of_ne_zero hn)
  obtain ⟨s0, hs0, h0⟩ := S.2
  have hR : aux_sym_6166 (S.1.image r) :=
    ⟨r s0, Finset.mem_image_of_mem r hs0, fun e => h0 (by rw [← hr s0, e, zero_pow hn])⟩
  refine ⟨S.1.image r, hR, fun V => le_antisymm ?_ ?_⟩
  · obtain ⟨ρ, hρ, e⟩ := alg_hom_eq_of_finset_lem_5 (K := K) hR V
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hρ
    rw [← e, Algebra.algebraMap_self_apply, ← map_pow, hr]
    exact Finset.le_sup (f := V.valuation) hs
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S.1 ⟨s0, hs0⟩ V.valuation
    have h := alg_hom_le_of_finset_lem (K := K) hR V (Finset.mem_image_of_mem r hs)
    rw [Algebra.algebraMap_self_apply] at h
    rw [e, ← hr s, map_pow]
    exact pow_le_pow_left' h n

theorem finsupp_lem_61 (S : aux_sym_10109 K) (q : ℚ) : AuxNs111 L Ω K (Finsupp.single S q) := by
  obtain ⟨R, hR, e⟩ := aux_decl_388 S q.den_nz
  refine (aux_lem_15104 (of_finset_lem_265 (L := L) (Ω := Ω) (K := K) hR) q.num).congr fun V _ => ?_
  apply aux_eq_lem_90 q.den_nz
  have h1 : (q.den : ℚ) • Finsupp.single S q =
      (q.num : ℚ) • Finsupp.single S (1 : ℚ) := by
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_comm,
      Rat.mul_den_eq_num]
  rw [← aux_eq_lem_6359, h1, aux_eq_lem_10731, finsupp_eq_lem_6, aux_eq_lem_10731, ← e, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul, mul_comm]

end AuxNs3475

theorem AuxNs3475 : auxDef_12652 := by
  intro L Ω K _ _ _ _ _ t x _ hx D
  have := hx.closed
  exact Finsupp.induction D aux_lem_6018 fun S q D _ _ ih => (AuxNs3475.finsupp_lem_61 S q).add ih

end aux_sym_5167.AuxNs6225.AuxNs4727
