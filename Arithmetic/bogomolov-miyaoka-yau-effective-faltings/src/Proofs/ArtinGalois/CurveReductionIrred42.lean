module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsLePart2
public import Proofs.PolynomialRings.CurveReductionCoeffEq322
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k : Type} [Field k]

theorem irred_prop_lem_42 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem IrredStruct {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : CoreArithmeticNs2252 k K) (ξ υ : K), ArtinGaloisNs1122 ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := irred_prop_lem_42 hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have h_mem_hyp_920 : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have mvpoly_poly_log_height_exists_lem_14 : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have log_height_finrank_le_lem_62 : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (mvpoly_poly_log_height_exists_lem_14 _) (mvpoly_poly_log_height_exists_lem_14 _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (log_height_finrank_le_lem_62 a) (pow_mem h_mem_hyp_920 n)
  have hP : ArtinGaloisNs1122 ξ υ G := artin_galois_prop_of_irred_lem_2 hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.matrix_linear_eq_lem_48⟩⟩, ξ, υ, hP⟩

theorem WittSubspaceNs8.Core.irreducible {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → k} (h : WittSubspaceNs8.Core x) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362)
    (c : σ.Γ) : Irreducible (WittSubspaceNs8.mvpolyPolyDef_636 x c) := by
  have hn := polynomial_rings_le_lem_472 σ
  refine irred_prop_of_deriv_coeff_lem (nat_deg_eq_lem_10 x c) (nat_deg_eq_lem_148 x c) (by omega)
    (fun j => ((polynomial_rings_eq_lem_4630 x c).coeff_nat_deg_abs_eq_zero_lem j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY h_det_hyp_82 hdvd
  obtain ⟨a, rfl⟩ := sum_eq_of_coeff_nat_deg_lem hY h_det_hyp_82
  rw [sum_mem_lem_1856] at hdvd
  rw [(h.irred c).core_arithmetic_eq_zero_of_sum_lem (nat_deg_eq_lem_10 x c) hdvd]
  simp

theorem WittSubspaceNs8.Core.log_eventually_lem_42 {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → k} (h : WittSubspaceNs8.Core x) (hk : ArtinGaloisNs1268 k σ.coreArithmeticDef_362) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : CoreArithmeticNs2252 k K) (ξ υ : K),
      ArtinGaloisNs1122 ξ υ (WittSubspaceNs8.mvpolyPolyDef_326 x) :=
  IrredStruct (WittSubspaceNs8.nat_deg_eq_lem_10 x _) (h.irreducible hk _)

end Arithmetic2.CurveReduction
