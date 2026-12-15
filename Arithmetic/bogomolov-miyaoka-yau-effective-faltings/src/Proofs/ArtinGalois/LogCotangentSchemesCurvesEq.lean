module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2596ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2596MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2596ArtinGaloisEqPart2
public import Proofs.MatrixLinear.ArtinGaloisNs2596MatrixLinearEq
public import Proofs.ArtinGalois.ArtinGaloisNs2596RegularArtinGaloisRegular

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ArtinGaloisNs2596

theorem schemes_curves_eq_of_mvpoly_poly_lem {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

variable (S : MatrixLinearNs708)

theorem artin_galois_nonempty_lem_24 (hC : ArtinGaloisNs1264) (h_coeff_nat_deg_eq_hyp : MatrixLinearNs1694) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.IsMvpolyPolyEqZeroPred o ξ) :
    Nonempty (S.ω.SchemesCurvesNs168 o ξ) := by
  classical
  obtain ⟨core_arithmetic_prop_lem_2620, hadj, core_arithmetic_eq_lem_7230⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have h_eq_hyp_4992 : S.ω.IsAbelianHeightsEqZeroPred8 o fun l => ι (ξ l) :=
    ⟨core_arithmetic_prop_lem_2620.1, show ι (ξ o) = 1 by rw [core_arithmetic_prop_lem_2620.2.1, map_one], fun i => by rw [schemes_curves_eq_of_mvpoly_poly_lem, core_arithmetic_prop_lem_2620.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.CoreArithmeticNs62 K₁, P.ConvexMeasureNs74 fun l => ι (ξ l) :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_eq_hyp_4992.2.2 ⟨o, core_arithmetic_prop_lem_2620.1, by rw [h_eq_hyp_4992.2.1]; exact one_ne_zero⟩
  have h_step_hyp_38814 : S.CoreArithmeticNs18 P := by
    refine ⟨o, _, h_eq_hyp_4992, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.CoreArithmeticNs62 S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hP (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
    rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), schemes_curves_eq_of_mvpoly_poly_lem,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact core_arithmetic_eq_lem_7230 S.E p q m hq h0
  obtain ⟨H, hH, h_eq_hyp_8870⟩ := artin_galois_mem_of_mvpoly_poly_lem_40 S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.abelianHeightsDef_224 P, S.arithmeticAction τ p ∈ S.abelianHeightsDef_224 P := by
    rw [hH]
    exact h_eq_hyp_8870
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => artin_galois_mem_of_ideal_lem_2 S hstab ι core_arithmetic_prop_lem_2620 hadj hP hc
  have h_step_hyp_43276 : S.CoreArithmeticNs3258 P P := by
    refine h_coeff_nat_deg_eq_hyp S K₁ K₁ P P h_step_hyp_38814 fun q e hq h0 => ?_
    refine (S.matrix_linear_iff_lem_322 P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.artin_galois_iff_lem_514]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, zmodDef_48, schemes_curves_eq_lem_3492⟩ := lin_indep_exists_lem_4 S h_step_hyp_43276 ι core_arithmetic_prop_lem_2620 hadj hP halg
  refine ⟨⟨core_arithmetic_prop_lem_2620, hadj, n, D, e, he, zmodDef_48, ?_⟩⟩
  intro b hb i l
  by_cases h_mem_hyp_2296 : ξ b = 0
  · rw [h_mem_hyp_2296, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := schemes_curves_eq_lem_3492 i
  have h_step_hyp_54974 : S.artinGaloisDef_1510 D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (zmodDef_48 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.sum_eq_lem_32 S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [PolynomialRingsNs1216.PolynomialRingsNs1508.zmod_eq_lem_400 S.G S.homogeneous a _ hP h_eq_hyp_4992]
    simp only [PolynomialRingsNs1216.value_2, map_sum, map_mul, schemes_curves_eq_of_mvpoly_poly_lem, Derivation.coe_restrictScalars, hD']
  have h_ne_zero_hyp_914 : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 h_mem_hyp_2296
  have hreg := artin_galois_mem_lem_1072 S h_step_hyp_38814 H hH D' _ h_step_hyp_54974 hP hb h_ne_zero_hyp_914 l
  simp only [← map_div₀, hD'] at hreg
  exact artin_galois_mem_lem_478 ι halg (fun j => ξ j / ξ b) hreg

end ArtinGaloisNs2596

theorem artin_galois_eq_lem_8312 : ArtinGaloisNs2596 := by
  intro hC h_coeff_nat_deg_eq_hyp k _ _ r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K _ _ o ξ hgen
  exact ArtinGaloisNs2596.artin_galois_nonempty_lem_24
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := mvpoly_poly_submodule_exists_lem_6, closed := polynomial_rings_eq_lem_148,
      E := AlgebraicClosure k } hC h_coeff_nat_deg_eq_hyp hgen

end Corollaries.LogCotangent
