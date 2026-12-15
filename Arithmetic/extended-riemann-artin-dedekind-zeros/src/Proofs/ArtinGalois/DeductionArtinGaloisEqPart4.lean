import Mathlib
import Proofs.ArtinGalois.DeductionLinIndepEq
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart4
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart14

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction.ArtinGaloisNs1706.CoreArithmeticNs1882

private lemma artin_galois_eq_lem_1686 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (u : (F ⊗[K] M)ˣ) : coreArithmeticDef_2570 K M F 1 u = u :=
  Units.ext (by change arithmeticAction K M F 1 (u : F ⊗[K] M) = u; exact core_arithmetic_eq_lem_248 _)

private lemma artin_galois_eq_lem_4110 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (i : ℕ) (x : Additive (F ⊗[K] M)ˣ) :
    ((coreArithmeticDef_884 (coreArithmeticDef_2570 K M F σ)) ^ i) x = Additive.ofMul (coreArithmeticDef_2570 K M F (σ ^ i) x.toMul) := by
  induction i generalizing x with
  | zero => rw [pow_zero, pow_zero, artin_galois_eq_lem_1686]; rfl
  | succ i ih =>
    rw [pow_succ' (coreArithmeticDef_884 (coreArithmeticDef_2570 K M F σ)) i, pow_succ' σ i, core_arithmetic_eq_lem_9748]
    change (coreArithmeticDef_884 (coreArithmeticDef_2570 K M F σ)) (((coreArithmeticDef_884 (coreArithmeticDef_2570 K M F σ)) ^ i) x) = _
    rw [ih]
    rfl

private lemma sum_mem_lem_2096 {A : Type*} [AddCommGroup A] (f : ℕ → AddMonoid.End A) (n : ℕ)
    (x : A) : (∑ i ∈ Finset.range n, f i) x = ∑ i ∈ Finset.range n, f i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

private lemma prod_mem_lem_346 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] (σ : M ≃ₐ[K] M) (n : ℕ) (u : (F ⊗[K] M)ˣ) :
    sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M F σ)) n (Additive.ofMul u) =
      Additive.ofMul (∏ i ∈ Finset.range n, coreArithmeticDef_2570 K M F (σ ^ i) u) := by
  rw [sumDef_608, sum_mem_lem_2096]
  apply Additive.toMul.injective
  rw [toMul_sum]
  simp only [artin_galois_eq_lem_4110]
  rfl

private lemma prod_mem_of_galois_lem {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] [IsGalois K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    ∏ i ∈ Finset.range (orderOf σ), arithmeticAction K M F (σ ^ i) x = norm_integral_eq_of_measurable_lem K M F x := by
  classical
  rw [norm_integral_eq_of_measurable_lem, ← IsCyclic.image_range_orderOf hσ, Finset.prod_image]
  intro i hi j hj hij
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij

private lemma artin_galois_eq_lem_4958 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] : norm_integral_eq_of_measurable_lem K M F 1 = 1 := by
  simp only [norm_integral_eq_of_measurable_lem, map_one, Finset.prod_const_one]

private lemma artin_galois_eq_lem_2174 {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M]
    [Algebra K F] [FiniteDimensional K M] (x y : F ⊗[K] M) :
    norm_integral_eq_of_measurable_lem K M F (x * y) = norm_integral_eq_of_measurable_lem K M F x * norm_integral_eq_of_measurable_lem K M F y := by
  simp [norm_integral_eq_of_measurable_lem, map_mul, Finset.prod_mul_distrib]

private lemma artin_galois_eq_of_prime_spectrum_lem_4 {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ) :
    a ∈ IsAbsExistsPred168 K M v ↔ ∃ u : (v.adicCompletion K ⊗[K] M)ˣ,
      algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) a =
        norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) u := by
  constructor
  · intro ha
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, by rw [Units.val_one, Units.val_one, map_one, artin_galois_eq_lem_4958]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hy
      exact ⟨u * u', by rw [Units.val_mul, Units.val_mul, map_mul, artin_galois_eq_lem_2174, hu, hu']⟩
    | inv x _ hx =>
      obtain ⟨u, hu⟩ := hx
      refine ⟨u⁻¹, ?_⟩
      have h1 : norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
          algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x = 1 := by
        rw [hu, ← artin_galois_eq_lem_2174, Units.inv_mul, artin_galois_eq_lem_4958]
      calc algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _)
          = norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) x *
              algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) ((x⁻¹ : _) : _) := by
            rw [h1, one_mul]
        _ = norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) ((u⁻¹ : (v.adicCompletion K ⊗[K] M)ˣ) : _) := by
            rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  · intro ha
    exact Subgroup.subset_closure ha

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem ideal_finrank_eq_lem (hcyc : IsCyclic Gal(M/K)) :
    (IsAbsExistsPred168 K M v).index = Module.finrank K M / idealCardIdealDef K M v.asIdeal := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : Infinite (v.adicCompletion K) := inferInstance
  have submodule_le_lem_172 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  obtain ⟨-, hH⟩ := ideal_eq_lem_118 (v := v) σ hσ
  have hm1 : Nat.card (CoreArithmeticStruct458 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)) = 1 := by
    change ((1 - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)).range.addSubgroupOf
      (sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)).ker).index = 1
    rw [AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
    intro x hx
    have hx' := hx
    change sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)
      (Additive.ofMul x.toMul) = 0 at hx'
    rw [prod_mem_lem_346] at hx'
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ Finset.range (orderOf σ), arithmeticAction K M (v.adicCompletion K) (σ ^ i)
        (x.toMul : v.adicCompletion K ⊗[K] M) = 1 := by
      have := congrArg Units.val (ofMul_eq_zero.mp hx')
      rw [Units.coe_prod] at this
      exact this
    obtain ⟨t, ht⟩ := artin_galois_eq_of_galois_prod_lem σ hσ x.toMul mvpoly_poly_tot_deg_le_lem_206
    refine ⟨Additive.ofMul t, ?_⟩
    change Additive.ofMul t - Additive.ofMul (coreArithmeticDef_2570 K M (v.adicCompletion K) σ t) = x
    rw [← ofMul_div]
    apply Additive.toMul.injective
    change t / coreArithmeticDef_2570 K M (v.adicCompletion K) σ t = x.toMul
    symm
    rw [eq_div_iff_mul_eq']
    exact Units.ext ht
  have hfix : ∀ c : Additive (v.adicCompletion K)ˣ,
      MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c ∈
        (1 - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)).ker := by
    intro c
    change MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)
        (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] M)).toMonoidHom) c) = 0
    rw [sub_eq_zero]
    apply Additive.toMul.injective
    apply Units.ext
    exact (matrix_linear_eq_of_matrix_lem_798 σ _).symm
  obtain ⟨π, hπ⟩ : ∃ π : Additive (v.adicCompletion K)ˣ →+
      (1 - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)).ker, ∀ c,
      ((π c : Additive (v.adicCompletion K ⊗[K] M)ˣ).toMul : v.adicCompletion K ⊗[K] M) =
        algebraMap (v.adicCompletion K) (v.adicCompletion K ⊗[K] M) (c.toMul : _) :=
    ⟨AddMonoidHom.codRestrict (MonoidHom.toAdditive (Units.map (algebraMap (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] M)).toMonoidHom)) _ hfix, fun c => rfl⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    have hx1 : coreArithmeticDef_2570 K M (v.adicCompletion K) σ x.toMul = x.toMul := by
      have h : x - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ) x = 0 := hx
      rw [sub_eq_zero] at h
      exact congrArg Additive.toMul h.symm
    have hxa : arithmeticAction K M (v.adicCompletion K) σ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul :=
      congrArg Units.val hx1
    have core_arithmetic_eq_lem_7230 : ∀ τ : Gal(M/K),
        arithmeticAction K M (v.adicCompletion K) τ (x.toMul : v.adicCompletion K ⊗[K] M) = x.toMul := by
      intro τ
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        (mem_powers_iff_mem_zpowers.mpr (hσ τ))
      rw [bij_abs_eq_lem]
      exact Function.iterate_fixed hxa k
    obtain ⟨c, hc⟩ := artin_galois_eq_of_galois_lem_24 _ core_arithmetic_eq_lem_7230
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (x.toMul).ne_zero hc
    refine ⟨Additive.ofMul (Units.mk0 c hc0), ?_⟩
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rw [hπ]
    exact hc.symm
  have hcomap : ((sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)).ker).comap π =
        (IsAbsExistsPred168 K M v).toAddSubgroup := by
    ext c
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    change _ ↔ Additive.toMul c ∈ IsAbsExistsPred168 K M v
    rw [artin_galois_eq_of_prime_spectrum_lem_4]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y.toMul, ?_⟩
      have hy' : sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)
          (Additive.ofMul y.toMul) = (π c : Additive (v.adicCompletion K ⊗[K] M)ˣ) := hy
      rw [prod_mem_lem_346] at hy'
      have h2 := congrArg Units.val (congrArg Additive.toMul hy')
      rw [hπ] at h2
      rw [← prod_mem_of_galois_lem σ hσ, ← h2, toMul_ofMul, Units.coe_prod]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨Additive.ofMul u, (prod_mem_lem_346 σ (orderOf σ) u).trans ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      rw [hπ, hu, ← prod_mem_of_galois_lem σ hσ]
      change ((∏ i ∈ Finset.range (orderOf σ), coreArithmeticDef_2570 K M (v.adicCompletion K) (σ ^ i) u :
        (v.adicCompletion K ⊗[K] M)ˣ) : v.adicCompletion K ⊗[K] M) = _
      rw [Units.coe_prod]
      rfl
  have hm0 : Nat.card (CardStruct (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)) =
      (IsAbsExistsPred168 K M v).index := by
    change ((sumDef_608 (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)).range.addSubgroupOf
      (1 - coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)).ker).index = _
    rw [← AddSubgroup.index_comap_of_surjective _ hsurj, hcomap, Subgroup.index_toAddSubgroup]
  rw [cardDef_8, hm1, Nat.cast_one, div_one] at hH
  have h0 : Nat.card (CardStruct (coreArithmeticDef_884 (coreArithmeticDef_2570 K M (v.adicCompletion K) σ)) (orderOf σ)) =
      orderOf σ / idealCardIdealDef K M v.asIdeal := by
    exact_mod_cast hH
  rw [← hm0, h0, submodule_le_lem_172]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
