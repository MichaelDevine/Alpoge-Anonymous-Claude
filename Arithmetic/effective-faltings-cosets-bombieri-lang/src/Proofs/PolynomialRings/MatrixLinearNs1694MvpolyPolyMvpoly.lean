module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyEqPart2
public import Proofs.MatrixLinear.LogCotangentConvexMeasureNs22
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1694
open MvPolynomial TensorProduct PolynomialRingsNs1216

private def mvpolyPolyMvpolyDef_320 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem supp_coeff_mem_of_mvpoly_poly_lem_50 {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (mvpolyPolyMvpolyDef_320 f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [mvpolyPolyMvpolyDef_320, map_sum, aeval_monomial]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1218 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (mvpolyPolyMvpolyDef_320 f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_50]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [mvpoly_poly_tot_deg_le_lem_206, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_204 {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (mvpolyPolyMvpolyDef_320 ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [supp_coeff_mem_of_mvpoly_poly_lem_50] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have val_fld_2864 : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have mvpoly_poly_tot_deg_le_lem_206 := congrArg (Algebra.TensorProduct.productMap i j) val_fld_2864
  rw [map_zero] at mvpoly_poly_tot_deg_le_lem_206
  rw [← mvpoly_poly_tot_deg_le_lem_206]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : MatrixLinearNs708) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1196 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem polynomial_rings_prop_lem_1184 {P : S.G.CoreArithmeticNs62 K} {b : S.G.CoreArithmeticNs62 S.E} (hb : b ∈ S.artinGaloisDef_1462 P) :
    P.Specialises S.E (P + S.const K b) := by
  have h0 : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) P := (S.matrix_linear_iff_lem_322 P P).2 fun q e hq h => h
  have h1 := PolynomialRingsNs1484.polynomial_rings_prop_lem_508 S h0 b
  refine (S.matrix_linear_iff_lem_322 P _).1 fun q e hq h_mem_hyp_1406 => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h_mem_hyp_1406 _ ((S.artin_galois_iff_lem_514 P b).1 hb p hp)

theorem polynomial_rings_prop_lem_1770 (P : S.G.CoreArithmeticNs62 K) (δ : S.G.CoreArithmeticNs62 L)
    (hδ : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.Specialises S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have prop_fld_1140 : S.IsMvpolyPolyEqZeroPred46 (S.artinGaloisDef_1462 P) (-δ) := by
    intro q e hq h_mem_hyp_1406
    have h := MatrixLinearNs286.matrix_linear_prop_lem_2424 S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact h_mem_hyp_1406 _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have h_mem_hyp_1152 : (S.G.map S.homogeneous (i.restrictScalars S.k) P).ConvexMeasureNs74 fun l => i (ξ l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  have h_lt_hyp_1978 : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).ConvexMeasureNs74 fun l => j (y l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ h_mem_hyp_1152 h_lt_hyp_1978
  have h_step_hyp_46074 : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).ConvexMeasureNs74 fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ h_mem_hyp_1152 h_lt_hyp_1978 j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at h_step_hyp_46074
  intro q e hq h_ideal_hyp_104
  refine (PolynomialRingsNs1484.artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) h_step_hyp_46074 hq).2 ?_
  set G := pull S q ξ j₀
  have h_mem_hyp_1724 : ∀ p ∈ S.artinGaloisDef_1462 P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).ConvexMeasureNs74 fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have zmodDef_48 := polynomial_rings_eq_of_mvpoly_poly_lem_1196 S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at zmodDef_48
    rw [zmodDef_48]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) hw j₀ l hl
      have mvpoly_poly_submodule_exists_lem_6 : P.Specialises S.E (P - S.const K p) := by
        have := polynomial_rings_prop_lem_1184 S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (PolynomialRingsNs1484.artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hs hq).1 (mvpoly_poly_submodule_exists_lem_6 q e hq h_ideal_hyp_104)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq (0 : K) ξ
      rwa [zero_smul, h_ideal_hyp_104, mul_zero] at h0
  have hcomp : ∀ β, aeval y (mvpolyPolyMvpolyDef_320 ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (mvpolyPolyMvpolyDef_320 _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => prop_fld_1140 _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine PolynomialRingsNs1484.mvpoly_poly_eq_zero_lem _ _ (fun t ht => ?_) d
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1218, h_mem_hyp_1724 p hp t ht, map_zero]
  have hfin := polynomial_rings_eq_zero_of_mvpoly_poly_lem_204 i j G y hcomp
  have zmodDef_48 := polynomial_rings_eq_of_mvpoly_poly_lem_1196 S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at zmodDef_48
  rw [← zmodDef_48]
  exact hfin

end Corollaries.LogCotangent.MatrixLinearNs1694
