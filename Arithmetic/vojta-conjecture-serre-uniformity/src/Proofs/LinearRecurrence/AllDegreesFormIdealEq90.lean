import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial
open scoped TensorProduct

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma ideal_eq_lem_90 {I : Ideal ℤ} {X : Type*} [Ring X] [Algebra (ℤ ⧸ I) X] (n : ℤ) :
    algebraMap (ℤ ⧸ I) X (Ideal.Quotient.mk I n) = n := by
  rw [← RingHom.comp_apply,
    RingHom.ext_int ((algebraMap (ℤ ⧸ I) X).comp (Ideal.Quotient.mk I)) (Int.castRingHom X)]
  rfl

private lemma ideal_eq_lem_306 (I : Ideal ℤ) (S : Type*) [CommRing S] [Module.Free ℤ S]
    [Module.Finite ℤ S] [Module.Free (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))]
    [Module.Finite (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S))] (θ : S) :
    (LinearMap.mul ℤ S θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      (LinearMap.mul (ℤ ⧸ I) (S ⧸ I.map (algebraMap ℤ S)) (Ideal.Quotient.mk _ θ)).charpoly := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← algebraMap_int_eq, ← LinearMap.charpoly_baseChange, ← e.symm.toLinearEquiv.charpoly_conj]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : e (Ideal.Quotient.mk _ s) = (1 : ℤ ⧸ I) ⊗ₜ[ℤ] s := rfl
  have h2 : e.symm ((1 : ℤ ⧸ I) ⊗ₜ[ℤ] (θ * s)) = Ideal.Quotient.mk _ (θ * s) := e.symm_apply_eq.mpr rfl
  rw [LinearEquiv.conj_apply_apply]
  erw [h1, LinearMap.baseChange_tmul, LinearMap.mul_apply', h2]
  rw [LinearMap.mul_apply', map_mul]

theorem deriv_ne_zero_of_ideal_prime_lem (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* PrimeZmodPrimeStruct P) (J : Ideal (𝓞 𝔽)) (θ : 𝓞 𝔽)
    (matrix_eq_zero_lem_168 : Ideal.span {((P : ℕ) : 𝓞 𝔽)} = RingHom.ker ψ * J) (h_le_hyp_8178 : ¬ J ≤ RingHom.ker ψ) (hθ : θ ∈ J) (h_ne_zero_hyp_1322 : ψ θ ≠ 0)
    (hgen : ∀ x, ∃ q : ℤ[X], ψ x = ψ (aeval θ q)) :
    ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (PrimeZmodPrimeStruct P))).IsRoot (ψ θ) ∧
      ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (PrimeZmodPrimeStruct P))).derivative.eval (ψ θ) ≠ 0 := by
  classical
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set I : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with hI
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime P
  let : Field (ℤ ⧸ I) := Ideal.Quotient.field I
  have : Finite (ℤ ⧸ I) := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod P).symm.toEquiv
  set 𝔭 := RingHom.ker ψ with h_step_hyp_14842
  have hmem : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 * J := by
    rw [← matrix_eq_zero_lem_168]
    exact Ideal.mem_span_singleton_self _
  have h_step_hyp_26086 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := (Ideal.mul_le_left (I := 𝔭) (J := J)) hmem
  have hP0 : ((P : ℕ) : 𝓞 𝔽) ≠ 0 := fun h => by
    have h' := congrArg (algebraMap (𝓞 𝔽) 𝔽) h
    rw [map_natCast, map_zero] at h'
    exact P.2.ne_zero (Nat.cast_eq_zero.mp h')
  have h_step_hyp_10266 : 𝔭.IsMaximal := by
    refine Ideal.IsPrime.isMaximal (RingHom.ker_isPrime ψ) fun h => hP0 ?_
    rwa [h, Ideal.mem_bot] at h_step_hyp_26086
  have hsup : 𝔭 ⊔ J = ⊤ := by
    by_contra h
    exact h_le_hyp_8178 ((h_step_hyp_10266.eq_of_le h le_sup_left) ▸ le_sup_right)
  have hcop : IsCoprime 𝔭 J := Ideal.isCoprime_iff_sup_eq.mpr hsup
  have hIS : I.map (algebraMap ℤ (𝓞 𝔽)) = 𝔭 ⊓ J := by
    rw [hI, Ideal.map_span, Set.image_singleton, map_natCast, matrix_eq_zero_lem_168, Ideal.mul_eq_inf_of_coprime hsup]
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_left))
  let : Algebra (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap
    (Ideal.map_le_iff_le_comap.mp (hIS ▸ inf_le_right))
  let e : (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) ≃ₐ[ℤ ⧸ I] (𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J) :=
    AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq hIS).trans
      (Ideal.quotientInfEquivQuotientProd 𝔭 J hcop)) fun x => by
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [ideal_eq_lem_90, ideal_eq_lem_90, map_intCast]
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ I.map (algebraMap ℤ (𝓞 𝔽))) :=
    Module.Finite.equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 𝔽) I).symm.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) ((𝓞 𝔽 ⧸ 𝔭) × (𝓞 𝔽 ⧸ J)) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) :=
    Module.Finite.of_surjective (LinearMap.fst (ℤ ⧸ I) _ (𝓞 𝔽 ⧸ J)) Prod.fst_surjective
  have : Module.Finite (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) :=
    Module.Finite.of_surjective (LinearMap.snd (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) _) Prod.snd_surjective
  let : Field (𝓞 𝔽 ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  set t : 𝓞 𝔽 ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 θ with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => h_ne_zero_hyp_1322 <| by
    rwa [ht, Ideal.Quotient.eq_zero_iff_mem, h_step_hyp_14842, RingHom.mem_ker] at h
  have htJ : Ideal.Quotient.mk J θ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hθ
  have hint : IsIntegral (ℤ ⧸ I) t := IsIntegral.of_finite _ t
  have hadj : Algebra.adjoin (ℤ ⧸ I) {t} = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := hgen y
    have hy : Ideal.Quotient.mk 𝔭 y = aeval t q := by
      rw [ht, ← Ideal.Quotient.mkₐ_eq_mk ℤ, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq, RingHom.mem_ker, map_sub, hq, sub_self]
    rw [hy, ← Polynomial.aeval_map_algebraMap (ℤ ⧸ I)]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  have hF : (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).charpoly = minpoly (ℤ ⧸ I) t := by
    have h := charpoly_leftMulMatrix (PowerBasis.ofAdjoinEqTop hint hadj)
    rwa [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix, PowerBasis.ofAdjoinEqTop_gen,
      Algebra.coe_lmul_eq_mul] at h
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (ℤ ⧸ I)) =
      minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J) := by
    rw [ideal_eq_lem_306, ← e.toLinearEquiv.charpoly_conj]
    have hconj : e.toLinearEquiv.conj (LinearMap.mul (ℤ ⧸ I) _ (Ideal.Quotient.mk _ θ)) =
        (LinearMap.mul (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭) t).prodMap 0 := by
      have he : e (Ideal.Quotient.mk _ θ) = (t, 0) := by
        refine Prod.ext ?_ ?_
        · exact Ideal.quotientInfEquivQuotientProd_fst 𝔭 J hcop _
        · exact (Ideal.quotientInfEquivQuotientProd_snd 𝔭 J hcop _).trans htJ
      refine LinearMap.ext fun x => ?_
      rw [LinearEquiv.conj_apply_apply]
      simp only [AlgEquiv.toLinearEquiv_apply, LinearMap.mul_apply']
      rw [map_mul, he]
      erw [AlgEquiv.apply_symm_apply]
      exact Prod.ext rfl (zero_mul _)
    rw [hconj, LinearMap.charpoly_prodMap, hF, LinearMap.charpoly_zero]
  let φ : 𝓞 𝔽 ⧸ 𝔭 →+* PrimeZmodPrimeStruct P := RingHom.kerLift ψ
  have hcast : Int.castRingHom (PrimeZmodPrimeStruct P) =
      (φ.comp (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).comp (Int.castRingHom (ℤ ⧸ I)) := RingHom.ext_int _ _
  have h_step_hyp_2088 : ψ θ = φ t := (RingHom.kerLift_mk ψ θ).symm
  have mvpoly_poly_coeff_eq_lem_106 : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (PrimeZmodPrimeStruct P)) =
      ((minpoly (ℤ ⧸ I) t * X ^ finrank (ℤ ⧸ I) (𝓞 𝔽 ⧸ J)).map
        (algebraMap (ℤ ⧸ I) (𝓞 𝔽 ⧸ 𝔭))).map φ := by
    rw [hcast, ← Polynomial.map_map, ← Polynomial.map_map, hχ]
  have hsep : (minpoly (ℤ ⧸ I) t).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [mvpoly_poly_coeff_eq_lem_106, h_step_hyp_2088]
  constructor
  · refine Polynomial.IsRoot.map ?_
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, minpoly.aeval,
      zero_mul]
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      map_ne_zero_iff _ φ.injective, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, Polynomial.derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_pow, Polynomial.aeval_X]
    exact mul_ne_zero (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)) (pow_ne_zero _ matrix_linear_exists_lem_1318)

end Arithmetic2.AllDegreesForm
