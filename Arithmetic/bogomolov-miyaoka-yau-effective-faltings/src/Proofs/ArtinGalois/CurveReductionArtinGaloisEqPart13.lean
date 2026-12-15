module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic1944
public import Proofs.WittSubspace.WittSubspaceNs32PointsSum32
public import Proofs.ArtinGalois.CurveReductionDeriv126
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart2
import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart6
import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEq

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]

theorem artin_galois_eq_lem_2046 {t : K} (ht : IsDerivCoeffExistsPred2 k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, WittSubspaceNs32.WittSubspaceStruct122 k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), sumDef_82 k t (IsCoreArithmeticEqZeroPred12 t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := artin_galois_prop_lem_1954 (k := k) ht
  have hg := artin_galois_mem_lem_46 (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : CoreArithmeticNs226 k k⟮t⟯, 0 < b.nat_deg_exists_lem (ξ - algebraMap k k⟮t⟯ a) ∧
      b.nat_deg_exists_lem (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (artin_galois_prop_lem_890 ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := combinatoricsGraphDef_30 k ξ (B a)
      map_add' := polynomial_rings_eq_lem_3710 hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, artin_galois_mem_lem_782 hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have coeff_ne_zero_of_val_lem : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).val_lt_lem_2 coeff_ne_zero_of_val_lem).1 (hB a).1
    have h_le_hyp_1146 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (abs_le_lem_1042 _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have h_eq_hyp_8248 := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (artin_galois_exists_lem_860 _ h_le_hyp_1146 _)
      have h_prod_le_hyp_10 : (B a).1 (aeval ξ D) ≤ 1 := artin_galois_exists_lem_860 _ h_le_hyp_1146 _
      have h_le_hyp_6928 : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => h_eq_hyp_8248 ?_
        rw [← (B a).mvpoly_poly_eq_lem_994 hdiff]
        exact ((B a).artin_galois_iff_lem_356 h_prod_le_hyp_10).2 h
      refine artin_galois_eq_zero_lem_690 hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (artin_galois_le_lem_686 (B a) h_le_hyp_1146)
      exact div_le_one_of_le₀ ((artin_galois_exists_lem_860 _ h_le_hyp_1146 _).trans h_le_hyp_6928) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change combinatoricsGraphDef_30 k ξ (B a) _ = 1
      have := artin_galois_eq_lem_10306 hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change combinatoricsGraphDef_30 k ξ (B a) _ = 0
      rw [artin_galois_eq_lem_10306 hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have matrix_linear_exists_lem_1318 : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = combinatoricsGraphDef_30 k ξ (B a) _
    rw [← artin_galois_prop_lem_2100 ht g (B a), sumDef_82]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (artinGaloisDef_588 t).tensor_liouville_le_lem_2 Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (artin_galois_iff_lem_360 ht a Q (B a) (hB a).1).trans (Q.val_lt_lem_2 matrix_linear_exists_lem_1318)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [IsCoreArithmeticEqZeroPred12, h, hiff.2 h, ↓reduceIte]
    · simp only [IsCoreArithmeticEqZeroPred12, h, mt hiff.1 h, ↓reduceIte]
      simpa using artin_galois_mem_lem_782 ht Q 0 0

end Arithmetic2.CurveReduction
