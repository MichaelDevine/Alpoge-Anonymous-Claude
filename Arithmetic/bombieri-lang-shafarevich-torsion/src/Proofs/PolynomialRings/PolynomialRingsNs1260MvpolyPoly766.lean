import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.CurveReductionOpPolynomialRingsEq
import Proofs.ComplexAnalytic.ComplexAnalyticAnalysisNAnalysisComplexAnalyticEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
open MatrixLinearNs2372.CurveReduction MvPolynomial Filter Topology

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

def mvpolyPolyDef_766 (T : σ → L) : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom

@[simp] theorem polynomial_rings_eq_lem_1112 (i : σ) : mvpolyPolyDef_766 T (X i) = T i := by simp [mvpolyPolyDef_766]

@[simp] theorem mvpoly_poly_mem_lem_316 (q : ℚ) : mvpolyPolyDef_766 T (C q) = q := by simp [mvpolyPolyDef_766]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_4 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h1 : ∀ i, T i ∈ A) (h2 : ∀ q : ℚ, (q : L) ∈ A)
    (f : MvPolynomial σ ℚ) : mvpolyPolyDef_766 T f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C q => rw [mvpoly_poly_mem_lem_316]; exact h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, polynomial_rings_eq_lem_1112]; exact mul_mem hp (h1 i)

theorem mvpoly_poly_iff_lem_10 {a : L} : a ∈ mvpolyPolyDef_588 T ↔ (mvpolyPolyDef_766 T).IsIntegralElem a := by
  rw [artin_galois_mem_lem_256, artin_galois_iff_lem_806]
  exact forall_congr' fun O => ⟨fun h hx => h (fun i => by simpa using hx (X i)) fun q => by simpa using hx (C q),
    fun h h1 h2 => h (polynomial_rings_mem_of_mvpoly_poly_lem_4 O h1 h2)⟩

theorem inj_eq_of_mvpoly_poly_lem {R : Type} [CommRing R] {f g : MvPolynomial σ ℚ →+* R} (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext' (RingHom.ext_rat _ _) h

theorem polynomial_rings_prop_of_inj_lem_30 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} {i : A →+* B}
    (hi : Function.Injective i) {a : A} (h : (i.comp f).IsIntegralElem (i a)) : f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, hi (by rw [Polynomial.hom_eval₂, e, map_zero])⟩

theorem polynomial_rings_prop_lem_774 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {f : R →+* A} (i : A →+* B)
    {a : A} (h : f.IsIntegralElem a) : (i.comp f).IsIntegralElem (i a) := by
  obtain ⟨p, hp, e⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, e, map_zero]⟩

def mvpolyPolyDef_1070 (T : σ → L) : MvPolynomial σ ℚ →+* mvpolyPolyDef_588 T := (mvpolyPolyDef_766 T).codRestrict _ (polynomial_rings_mem_of_mvpoly_poly_lem_4 _ (artin_galois_mem_lem_198 T) (mvpoly_poly_mem_lem_24 T))

theorem polynomial_rings_eq_lem_2538 : (mvpolyPolyDef_1070 T).IsIntegral := fun a =>
  polynomial_rings_prop_of_inj_lem_30 (i := (mvpolyPolyDef_588 T).subtype) Subtype.val_injective (mvpoly_poly_iff_lem_10.1 a.2)

theorem polynomial_rings_eq_lem_2224 {F : Type} [Field F] [CharZero F] (φ : mvpolyPolyDef_588 T →+* F) :
    φ.comp (mvpolyPolyDef_1070 T) = mvpolyPolyDef_766 fun i => val φ (T i) :=
  inj_eq_of_mvpoly_poly_lem fun i => by
    rw [polynomial_rings_eq_lem_1112, artin_galois_eq_lem_2930 φ (artin_galois_mem_lem_198 T i)]
    exact congrArg φ (Subtype.ext (polynomial_rings_eq_lem_1112 i))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_580 {F : Type} [Field F] [CharZero F] (φ : mvpolyPolyDef_588 T →+* F) (f : MvPolynomial σ ℚ) :
    val φ (mvpolyPolyDef_766 T f) = mvpolyPolyDef_766 (fun i => val φ (T i)) f := by
  rw [← polynomial_rings_eq_lem_2224]; exact artin_galois_eq_lem_2930 φ (mvpolyPolyDef_1070 T f).2

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 {F : Type} [Field F] [CharZero F] (φ : mvpolyPolyDef_588 T →+* F) {a : L} (ha : a ∈ mvpolyPolyDef_588 T)
    {p : Polynomial (MvPolynomial σ ℚ)} (h : p.eval₂ (mvpolyPolyDef_766 T) a = 0) :
    p.eval₂ (mvpolyPolyDef_766 fun i => val φ (T i)) (val φ a) = 0 := by
  have : p.eval₂ (mvpolyPolyDef_1070 T) ⟨a, ha⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ p (mvpolyPolyDef_1070 T) (mvpolyPolyDef_588 T).subtype _).trans h)
  rw [← polynomial_rings_eq_lem_2224, artin_galois_eq_lem_2930 φ ha, ← Polynomial.hom_eval₂, this, map_zero]

theorem polynomial_rings_mem_lem_336 {a : L} (h : IsAlgebraic ℚ a) : a ∈ mvpolyPolyDef_588 T := by
  obtain ⟨p, hp, e⟩ := h.isIntegral
  exact artin_galois_mem_of_poly_coeff_lem_12 (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact mvpoly_poly_mem_lem_24 T _)
    (by rwa [Polynomial.eval_map])

theorem inj_prop_lem_204 {R B C : Type} [CommRing R] [Nontrivial R] [CommRing B] [IsDomain B] [CommRing C] {j : R →+* B}
    (hj : j.IsIntegral) (e : B →+* C) (h : Function.Injective (e.comp j)) : Function.Injective e := by
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral R B := ⟨hj⟩
  rw [RingHom.injective_iff_ker_eq_bot] at h ⊢
  exact Ideal.eq_bot_of_comap_eq_bot (R := R) h

theorem polynomial_rings_exists_lem_518 {F : Type} [Field F] [CharZero F] (hT : IsTranscendenceBasis ℚ T) (φ : mvpolyPolyDef_588 T →+* F)
    (hφ : AlgebraicIndependent ℚ fun i => val φ (T i)) : ∃ j : L →+* F, ∀ a ∈ mvpolyPolyDef_588 T, j a = val φ a := by
  have hinj : Function.Injective φ := inj_prop_lem_204 polynomial_rings_eq_lem_2538 φ (by rw [polynomial_rings_eq_lem_2224]; exact hφ)
  have hle : ∀ x : Algebra.adjoin ℚ (Set.range T), (x : L) ∈ mvpolyPolyDef_588 T := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨f, rfl⟩ := hx
    exact (mvpolyPolyDef_1070 T f).2
  haveI : IsFractionRing (mvpolyPolyDef_588 T) L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨y, hy, p, hp, e⟩ := (hT.isAlgebraic.1 z).exists_integral_multiple
    refine ⟨⟨y • z, artin_galois_mem_of_poly_coeff_lem_12 (hp.map (algebraMap _ L)) (fun k => by rw [Polynomial.coeff_map]; exact hle _)
      (by rwa [Polynomial.eval_map])⟩, ⟨y, hle y⟩, ?_⟩
    have hy' : (y : L) ≠ 0 := fun h => hy (Subtype.ext h)
    show z = (y : L) * z / y
    field_simp
  exact ⟨IsFractionRing.lift hinj, fun a ha => by
    rw [artin_galois_eq_lem_2930 φ ha]; exact IsFractionRing.lift_algebraMap hinj ⟨a, ha⟩⟩

theorem polynomial_rings_eq_of_inj_lem_6 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C)
    (hj : Function.Injective j) (e : B →+* C) (h : ∀ b, ∃ a, j a = e b) : ∃ ι : B →+* A, ∀ b, j (ι b) = e b := by
  choose f hf using h
  exact ⟨⟨⟨⟨f, hj (by simp [hf])⟩, fun a b => hj (by simp [hf])⟩, hj (by simp [hf]), fun a b => hj (by simp [hf])⟩, hf⟩

variable [IsAlgClosed L]

theorem polynomial_rings_exists_lem_272 {F : Type} [Field F] (j : L →+* F) {x : F} (h : (j.comp (mvpolyPolyDef_766 T)).IsIntegralElem x) :
    ∃ a ∈ mvpolyPolyDef_588 T, j a = x := by
  obtain ⟨p, hp, e⟩ := id h
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits (p.map (mvpolyPolyDef_766 T))).mem_range_of_isRoot (hp.map _).ne_zero (i := j) (x := x)
    (by rwa [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map])
  exact ⟨a, mvpoly_poly_iff_lem_10.2 (polynomial_rings_prop_of_inj_lem_30 j.injective h), rfl⟩

theorem polynomial_rings_eq_lem_1838 {F : Type} [Field F] (hT : IsTranscendenceBasis ℚ T) (j j' : L →+* F)
    (h : ∀ i, j' (T i) = j (T i)) : ∃ g : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a, j (g a) = j' a := by
  haveI := hT.isAlgebraic_field
  have hK : j'.comp (algebraMap (CoreArithmeticNs98 T) L) = j.comp (algebraMap (CoreArithmeticNs98 T) L) := by
    ext ⟨b, hb⟩
    show j' b = j b
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
    | algebraMap q => exact DFunLike.congr_fun (RingHom.ext_rat (j'.comp (algebraMap ℚ L)) (j.comp (algebraMap ℚ L))) q
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  obtain ⟨ι, hι⟩ := polynomial_rings_eq_of_inj_lem_6 j j.injective j' fun b => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := CoreArithmeticNs98 T) b).isIntegral
    exact (IsAlgClosed.splits (p.map (algebraMap (CoreArithmeticNs98 T) L))).mem_range_of_isRoot (hp.map _).ne_zero
      (by rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hK, ← Polynomial.hom_eval₂, e, map_zero])
  let ι' : L →ₐ[CoreArithmeticNs98 T] L := { ι with commutes' := fun b => j.injective ((hι _).trans (DFunLike.congr_fun hK b)) }
  exact ⟨AlgEquiv.ofBijective ι' (Algebra.IsAlgebraic.algHom_bijective ι'), hι⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1058 (hE : IsMatrixExistsPred210) {𝒜 : Type} [CommRing 𝒜] [IsDomain 𝒜] (hT : AlgebraicIndependent ℚ T)
    (core_arithmetic_eq_lem_13294 : MvPolynomial σ ℚ →+* 𝒜) (e₀ : 𝒜 →+* ℂ) (j : L →+* ℂ) (hj : e₀.comp core_arithmetic_eq_lem_13294 = j.comp (mvpolyPolyDef_766 T)) :
    (∀ b, core_arithmetic_eq_lem_13294.IsIntegralElem b → ∃ a ∈ mvpolyPolyDef_588 T, j a = e₀ b) ∧ ∀ e : 𝒜 →+* ℂ, ∃ ψ : mvpolyPolyDef_588 T →+* ℂ,
      ∀ b, core_arithmetic_eq_lem_13294.IsIntegralElem b → ∀ a, j a = e₀ b → val ψ a = e b := by
  have h1 : ∀ b, core_arithmetic_eq_lem_13294.IsIntegralElem b → ∃ a ∈ mvpolyPolyDef_588 T, j a = e₀ b := fun b hb => polynomial_rings_exists_lem_272 j (hj ▸ polynomial_rings_prop_lem_774 e₀ hb)
  refine ⟨h1, fun e => ?_⟩
  letI := core_arithmetic_eq_lem_13294.toAlgebra
  let B := (integralClosure (MvPolynomial σ ℚ) 𝒜).toSubring
  let h_mvpoly_poly_hyp_78 : MvPolynomial σ ℚ →+* B := core_arithmetic_eq_lem_13294.codRestrict B fun f => core_arithmetic_eq_lem_13294.isIntegralElem_map
  have hB : h_mvpoly_poly_hyp_78.IsIntegral := fun b => polynomial_rings_prop_of_inj_lem_30 (i := B.subtype) Subtype.val_injective b.2
  have hinj : Function.Injective (e₀.comp B.subtype) := inj_prop_lem_204 hB _ (by
    show Function.Injective (e₀.comp core_arithmetic_eq_lem_13294)
    rw [hj]; exact j.injective.comp hT)
  have hji : Function.Injective (j.comp (mvpolyPolyDef_588 T).subtype) := j.injective.comp Subtype.val_injective
  obtain ⟨ι, hι⟩ := polynomial_rings_eq_of_inj_lem_6 _ hji (e₀.comp B.subtype) fun b =>
    let ⟨a, ha, e⟩ := h1 b b.2; ⟨⟨a, ha⟩, e⟩
  have hc : ι.comp h_mvpoly_poly_hyp_78 = mvpolyPolyDef_1070 T := RingHom.ext fun f => hji ((hι _).trans (DFunLike.congr_fun hj f))
  obtain ⟨ψ, hψ⟩ := hE B (mvpolyPolyDef_588 T) ℂ ι (e.comp B.subtype) (RingHom.IsIntegral.tower_top h_mvpoly_poly_hyp_78 ι (hc ▸ polynomial_rings_eq_lem_2538)) fun b hb => by
    have : b = 0 := hinj (by rw [← hι, RingHom.mem_ker.1 hb, map_zero, map_zero])
    rw [this]; exact zero_mem _
  refine ⟨ψ, fun b hb a ha => ?_⟩
  have : a = ι ⟨b, hb⟩ := j.injective (ha.trans (hι ⟨b, hb⟩).symm)
  rw [this, artin_galois_eq_lem_2930 ψ (ι ⟨b, hb⟩).2]
  exact DFunLike.congr_fun hψ ⟨b, hb⟩

theorem polynomial_rings_prop_of_sum_lem_42 {R 𝒜 ι κ : Type} [CommRing R] [CommRing 𝒜] [IsDomain 𝒜] [Fintype κ] (core_arithmetic_eq_lem_13294 : R →+* 𝒜)
    (u : ι → 𝒜) (hf : (Set.range u).Finite)
    (h : ∀ a, ∃ (c : κ → 𝒜) (b : κ → ι), (∀ m, core_arithmetic_eq_lem_13294.IsIntegralElem (c m)) ∧ u a ^ 4 = ∑ m, c m * u (b m)) (a : ι) :
    core_arithmetic_eq_lem_13294.IsIntegralElem (u a) := by
  let i := algebraMap 𝒜 (FractionRing 𝒜)
  refine polynomial_rings_prop_of_inj_lem_30 (i := i) (IsFractionRing.injective _ _) ((artin_galois_iff_lem_806 _).2 fun O hO => ?_)
  obtain ⟨_, ⟨a₀, rfl⟩, hm⟩ := Set.exists_max_image _ (fun x => O.valuation (i x)) hf ⟨_, a, rfl⟩
  refine (O.valuation_le_one_iff _).1 ((hm _ ⟨a, rfl⟩).trans (not_lt.1 fun hlt => ?_))
  obtain ⟨c, b, hc, e⟩ := h a₀
  have h1 : O.valuation (i (u a₀)) ^ 4 ≤ O.valuation (i (u a₀)) ^ 1 := by
    rw [← map_pow, ← map_pow, e, map_sum, pow_one]
    refine O.valuation.map_sum_le fun m _ => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((artin_galois_iff_lem_806 _).1 (polynomial_rings_prop_lem_774 i (hc m)) O hO))).trans
      (hm _ ⟨_, rfl⟩)
  exact absurd h1 (not_le.2 (pow_lt_pow_right₀ hlt (by norm_num)))

end MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1260
