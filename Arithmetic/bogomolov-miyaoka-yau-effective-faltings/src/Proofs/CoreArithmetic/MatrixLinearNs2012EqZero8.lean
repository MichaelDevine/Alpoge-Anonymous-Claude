import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.CoreArithmetic.CoreArithmeticNs50WittSubspaceMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing
open scoped Classical

namespace CoreArithmeticNs3012

theorem val_eq_zero_lem_8 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {W : ValuationSubring K}
    {f z : L} (IsPolyCoeffNatDegLePred6 : ∀ c : MatrixLinearNs1722 W f, c.D.degree = ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (c.E V).degree) (b : MatrixLinearNs118 L W)
    (on : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (only : ∀ b' : MatrixLinearNs118 L W, b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f → b' = b)
    {D : CoreArithmeticNs1746 K L} (hz : z ∈ matrixDef_200 D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f → D P = 0) : b.2.nat_deg_exists_lem (b.1.zmodZmodDef z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : MatrixLinearNs1722 W f :=
    { t := fun O => if O = b.core_arithmetic_eq_lem_236 f then z⁻¹ else 1
      D := (val_iff_lem_160 K z).filter fun P => core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.nat_deg_exists_lem (b.1.zmodZmodDef z)))
      unit := fun b' val_fld_6358 => by
        split_ifs with e
        · rw [only b' val_fld_6358 e, map_inv₀, v1, inv_one]
        · exact map_one _
      generic := fun P => by
        rw [Finsupp.filter_apply, supp_eq_lem_4]
        split_ifs <;> simp [CoreArithmeticNs226.nat_deg_exists_lem]
      closed := fun b' val_fld_6358 => by
        split_ifs with e
        · rw [only b' val_fld_6358 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.core_arithmetic_ne_zero_lem_542 v1]
          simp [CoreArithmeticNs226.nat_deg_exists_lem]
        · rw [Comp2.ideal_iff_lem_106, show b'.2.nat_deg_exists_lem 1 = 0 by simp [CoreArithmeticNs226.nat_deg_exists_lem], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have cont_deriv_norm_eq_lem_4 : ∀ P, c.D P = if core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W P) = b.core_arithmetic_eq_lem_236 f then P.nat_deg_exists_lem z else 0 := fun P => by
    rw [← supp_eq_lem_4]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.nat_deg_exists_lem (b.1.zmodZmodDef z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.nat_deg_exists_lem (b.1.zmodZmodDef z) := by
    rw [IsPolyCoeffNatDegLePred6 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + val_iff_lem_160 K z - c.D := fun P => by
    have := (artin_galois_iff_lem_798 z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, supp_eq_lem_4, cont_deriv_norm_eq_lem_4, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + val_iff_lem_160 K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, deriv_deg_le_of_mvpoly_poly_lem, deg] at nn
  omega

end CoreArithmeticNs3012

theorem abelian_heights_eq_of_computable_lem_6 (h : WittSubspaceStruct12) : MatrixLinearNs2012.Count2 := fun K L _ _ _ _ _ _ W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 i _ _ hz v1 hD =>
  CoreArithmeticNs3012.val_eq_zero_lem_8 (h.exact K L W hW f m Q ν).2.2.1 _ (ν.prop_fld_576 i) (h.val_fld_1552 K L W hW f m Q ν core_arithmetic_prop_of_prime_lem_8 i).2.1 hz v1 hD

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
