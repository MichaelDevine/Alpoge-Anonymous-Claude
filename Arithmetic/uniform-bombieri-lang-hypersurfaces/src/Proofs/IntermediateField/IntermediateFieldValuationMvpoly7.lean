import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs
noncomputable section

section base
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

variable (k) in
def aux_sym_7717 {ι : Type} [Fintype ι] (a : ι → Ω) (r : ℕ) : Set Ω :=
  {s | ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ aux_sym_9734 O a ^ r}

variable (k) in
def mvpolyIdealAevalDef_9 {σ : Type} (q : σ → Ω) : Ideal (MvPolynomial σ k) :=
  Ideal.span {P | ∃ m : ℕ, P.IsHomogeneous m ∧ aeval q P = 0}

theorem aeval_iff_of_mvpoly_lem_11 {σ : Type} (q : σ → Ω) {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m) :
    P ∈ mvpolyIdealAevalDef_9 k q ↔ aeval q P = 0 := by
  constructor
  · intro h
    have hle : mvpolyIdealAevalDef_9 k q ≤ RingHom.ker (aeval q : MvPolynomial σ k →ₐ[k] Ω) := by
      rw [mvpolyIdealAevalDef_9, Ideal.span_le]
      rintro R ⟨n, -, hR⟩
      exact (RingHom.mem_ker).2 hR
    exact (RingHom.mem_ker).1 (hle h)
  · intro h
    exact Ideal.subset_span ⟨m, hP, h⟩

theorem aux_lem_15707 {σ : Type} (q : σ → Ω) : Hom (mvpolyIdealAevalDef_9 k q) := by
  let := MvPolynomial.gradedAlgebra (σ := σ) (R := k)
  have h : (mvpolyIdealAevalDef_9 k q).IsHomogeneous (homogeneousSubmodule σ k) :=
    Ideal.homogeneous_span _ _ fun P ⟨m, hm, _⟩ => ⟨m, (mem_homogeneousSubmodule m P).2 hm⟩
  intro P hP m
  exact homogeneousComponent_mem_of_mem h hP m

theorem poly_aeval_of_mvpoly_lem_13 {σ : Type} (q : σ → Ω) {m : ℕ}
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous m) :
    aeval (fun i => Polynomial.C (q i) * Polynomial.X) P =
      Polynomial.C (aeval q P) * Polynomial.X ^ m := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921, Polynomial.algebraMap_apply, map_mul, map_prod, map_pow,
    mul_assoc]

theorem poly_coeff_of_mvpoly_lem_10 {σ : Type} (q : σ → Ω) (P : MvPolynomial σ k) (n : ℕ) :
    (aeval (fun i => Polynomial.C (q i) * Polynomial.X) P).coeff n =
      aeval q (homogeneousComponent n P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, poly_aeval_of_mvpoly_lem_13 q (homogeneousComponent_isHomogeneous _ P),
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp at h; omega), map_zero]

theorem aux_lem_12201 {σ : Type} (q : σ → Ω) : (mvpolyIdealAevalDef_9 k q).IsPrime := by
  have h : mvpolyIdealAevalDef_9 k q =
      RingHom.ker (aeval (fun i => Polynomial.C (q i) * Polynomial.X) :
        MvPolynomial σ k →ₐ[k] Polynomial Ω) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro P ⟨m, hm, h0⟩
      rw [SetLike.mem_coe, RingHom.mem_ker,
        poly_aeval_of_mvpoly_lem_13 q hm, h0, map_zero, zero_mul]
    · intro P hP
      rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun n _ => Ideal.subset_span ⟨n, homogeneousComponent_isHomogeneous n P, ?_⟩
      rw [← poly_coeff_of_mvpoly_lem_10, (RingHom.mem_ker).mp hP, Polynomial.coeff_zero]
  rw [h]
  exact RingHom.ker_isPrime _

theorem aeval_eq_of_mvpoly_lem_125 {σ : Type} {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m) (c : Ω) (x : σ → Ω) :
    aeval (fun i => c * x i) P = c ^ m * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : (d.sum fun _ e => e) = m := by
    have := hP (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← hd', Finsupp.prod, Finsupp.prod, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem mem_of_mvpoly_aeval_lem_5 {σ : Type} (q : σ → Ω) (F : σ → MvPolynomial σ k) {d : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (hmaps : ∀ (m : ℕ) (P : MvPolynomial σ k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0) (P : MvPolynomial σ k) (hP : P ∈ mvpolyIdealAevalDef_9 k q) :
    bind₁ F P ∈ mvpolyIdealAevalDef_9 k q := by
  suffices h : mvpolyIdealAevalDef_9 k q ≤ (mvpolyIdealAevalDef_9 k q).comap (bind₁ F : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) from h hP
  refine Ideal.span_le.mpr ?_
  rintro Q ⟨m, hQ, hq⟩
  refine Ideal.subset_span ⟨d * m, ?_, ?_⟩
  · rw [bind₁, aeval_def]
    exact hQ.eval₂ _ _ (fun r => isHomogeneous_C _ r) hF
  · rw [aeval_bind₁]
    exact hmaps m Q hQ hq

section build
variable {n M : ℕ} (q : Fin n ⊕ Fin M → Ω)

theorem eq_zero_of_mvpoly_aeval_lem_9
    (hind : ∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0)
    (P : MvPolynomial (Fin n) k) (hP : rename Sum.inl P ∈ mvpolyIdealAevalDef_9 k q) : P = 0 := by
  rw [← sum_homogeneousComponent P]
  refine Finset.sum_eq_zero fun m _ => hind m _ (homogeneousComponent_isHomogeneous m P) ?_
  have hm := aux_lem_15707 (k := k) q _ hP m
  rw [aeval_iff_of_mvpoly_lem_11 q (homogeneousComponent_isHomogeneous m _), ← rename_homogeneousComponent,
    aeval_rename] at hm
  exact hm

theorem mem_of_ring_hom_comap_lem {K ι : Type} [Field K] [Fintype ι] (f : Ω →+* K)
    (t : ι → Ω) (s : Ω) (y : K) (V : ValuationSubring K)
    (hmax : (V.comap f).valuation s ≤ aux_sym_9734 (V.comap f) t) (ht : ∀ i, f (t i) * y ∈ V) :
    f s * y ∈ V := by
  by_cases hs : s = 0
  · simp [hs]
  have hpos : 0 < (V.comap f).valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs)
  obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (lt_of_le_of_lt bot_le hpos)).1 hmax
  have hti : t i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hi
    exact (not_le.2 hpos) hi
  have hmem : s / t i ∈ V.comap f := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ (lt_of_lt_of_le hpos hi)).2 hi
  have heq : f s * y = f (s / t i) * (f (t i) * y) := by
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ s hti]
  exact heq ▸ V.mul_mem _ _ (ValuationSubring.mem_comap.1 hmem) (ht i)

theorem poly_coeff_of_mvpoly_lem_11 {σ : Type} (q : σ → Ω) (P : MvPolynomial σ k) (m : ℕ) :
    (aeval (fun i => Polynomial.C (q i) * Polynomial.X) P).coeff m =
      aeval q (homogeneousComponent m P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  have aux_sym_8200 : (d.prod fun i e => (Polynomial.C (q i) * Polynomial.X) ^ e) =
      Polynomial.C (d.prod fun i e => q i ^ e) * Polynomial.X ^ d.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree, map_prod, Polynomial.C_pow]
    rfl
  rw [aeval_monomial, aeval_monomial, aux_sym_8200, Polynomial.algebraMap_apply, ← mul_assoc,
    ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d.degree = m
  · simp [h]
  · simp [h, Ne.symm h]

theorem mvpoly_poly_mem_lem_2 (hint : ∀ O : ValuationSubring Ω, Over k O → aux_sym_9734 O (q ∘ Sum.inl) = aux_sym_9734 O q) (j : Fin M) :
    ∃ χ : Polynomial (MvPolynomial (Fin n) k), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
        (X (Sum.inr j)) ∈ mvpolyIdealAevalDef_9 k q := by
  classical
  let φ : MvPolynomial (Fin n ⊕ Fin M) k →ₐ[k] Polynomial Ω :=
    aeval fun i => Polynomial.C (q i) * Polynomial.X
  let e : Polynomial Ω →+* RatFunc Ω := algebraMap _ _
  let g : MvPolynomial (Fin n) k →+* RatFunc Ω :=
    (e.comp φ.toRingHom).comp (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom
  have hx : e (φ (X (Sum.inr j))) ∈ integralClosure (Subring.closure (g.range : Set (RatFunc Ω)))
      (RatFunc Ω) := by
    rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hg : ∀ P, g P ∈ V := fun P => hV ⟨P, rfl⟩
    have aux_sym_3171 : Over k (V.comap (e.comp Polynomial.C)) := fun c => by
      have := hg (C c)
      simpa [g, φ, e, Polynomial.algebraMap_apply] using this
    have hmax : (V.comap (e.comp Polynomial.C)).valuation (q (Sum.inr j)) ≤
        aux_sym_9734 (V.comap (e.comp Polynomial.C)) (q ∘ Sum.inl) := by
      rw [hint _ aux_sym_3171]
      exact Finset.le_sup (f := fun i => (V.comap (e.comp Polynomial.C)).valuation (q i))
        (Finset.mem_univ _)
    have := mem_of_ring_hom_comap_lem (e.comp Polynomial.C) (q ∘ Sum.inl)
      (q (Sum.inr j)) (e Polynomial.X) V hmax fun i => by
        simpa [g, φ, e] using hg (X i)
    simpa [φ, e] using this
  rw [Subring.closure_eq] at hx
  obtain ⟨p, aux_sym_6094, hp⟩ := hx
  obtain ⟨χ, hχ, -, h_step_50931⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts _ |>.2 (Polynomial.map_surjective _ g.rangeRestrict_surjective p)) aux_sym_6094
  refine ⟨χ, h_step_50931, ?_⟩
  set P := χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] _).toRingHom (X (Sum.inr j))
  have hP : φ P = 0 := by
    apply IsFractionRing.injective (Polynomial Ω) (RatFunc Ω)
    rw [map_zero, ← hp, ← hχ, Polynomial.eval₂_map]
    exact Polynomial.hom_eval₂ χ _ (e.comp φ.toRingHom) _
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => Ideal.subset_span ⟨m, homogeneousComponent_isHomogeneous m P, ?_⟩
  rw [← poly_coeff_of_mvpoly_lem_11, hP, Polynomial.coeff_zero]

theorem poly_coeff_of_mvpoly_lem_6 {σ : Type} (x : σ → Ω) (P : MvPolynomial σ k) (m : ℕ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) P).coeff m =
      aeval x (homogeneousComponent m P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl), aeval_monomial]
    have aux_sym_8200 : (u.prod fun i e => (Polynomial.C (x i) * Polynomial.X) ^ e) =
        Polynomial.C (u.prod fun i e => x i ^ e) * Polynomial.X ^ Finsupp.degree u := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        map_prod, map_pow, Finsupp.degree_apply]
    rw [aux_sym_8200, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [aeval_monomial]
    · rfl
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

theorem poly_aeval_iff_of_mvpoly_lem {σ : Type} (x : σ → Ω) (P : MvPolynomial σ k) :
    aeval (fun i => Polynomial.C (x i) * Polynomial.X) P = 0 ↔ P ∈ mvpolyIdealAevalDef_9 k x := by
  classical
  constructor
  · intro h
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun m _ =>
      Ideal.subset_span ⟨m, homogeneousComponent_isHomogeneous m P, ?_⟩
    rw [← poly_coeff_of_mvpoly_lem_6, h, Polynomial.coeff_zero]
  · intro hP
    have hle : mvpolyIdealAevalDef_9 k x ≤
        RingHom.ker (aeval (fun i => Polynomial.C (x i) * Polynomial.X) :
          MvPolynomial σ k →ₐ[k] Polynomial Ω) := by
      refine Ideal.span_le.mpr fun Q ⟨j, hQ, hQx⟩ => ?_
      rw [SetLike.mem_coe, RingHom.mem_ker]
      ext m
      rw [poly_coeff_of_mvpoly_lem_6, homogeneousComponent_of_mem hQ, Polynomial.coeff_zero]
      split_ifs
      · exact hQx
      · exact map_zero _
    exact hle hP

theorem aeval_le_of_mvpoly_lem_10 {σ : Type} [Fintype σ] (x : σ → Ω) (O : ValuationSubring Ω)
    (hO : Over k O) {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m) :
    O.valuation (aeval x P) ≤ aux_sym_9734 O x ^ m := by
  classical
  rw [P.as_sum, map_sum]
  refine Valuation.map_sum_le _ fun u hu => ?_
  rw [aeval_monomial, map_mul, Finsupp.prod, map_prod]
  have aux_sym_8921 : ∑ i ∈ u.support, u i = m := by
    have := hP (mem_support_iff.mp hu)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  calc O.valuation (algebraMap k Ω (P.coeff u)) * ∏ i ∈ u.support, O.valuation (x i ^ u i)
      ≤ 1 * ∏ i ∈ u.support, aux_sym_9734 O x ^ u i := by
        refine mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO _))
          (Finset.prod_le_prod fun i _ => ?_)
        rw [map_pow]
        exact pow_le_pow_left'
          (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)) _
    _ = aux_sym_9734 O x ^ m := by rw [one_mul, Finset.prod_pow_eq_pow_sum, aux_sym_8921]

theorem coeff_le_of_poly_ring_hom_lem {A : Type} [CommRing A] (f : A →+* Polynomial Ω)
    (O : ValuationSubring Ω) {t : Ω} (ht : t ≠ 0)
    (hf : ∀ a m, O.valuation ((f a).coeff m) ≤ O.valuation t ^ m)
    {G : Polynomial Ω} {p : Polynomial A} (hp : p.Monic) (hG : p.eval₂ f G = 0) (j : ℕ) :
    O.valuation (G.coeff j) ≤ O.valuation t ^ j := by
  classical
  let _ : Algebra (Polynomial O) (Polynomial Ω) := Polynomial.algebra O Ω
  have hvt : 0 < O.valuation t := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr ht
  have aux_sym_3318 : ∀ (g : Polynomial Ω) (m : ℕ),
      O.valuation ((g.comp (Polynomial.C t⁻¹ * Polynomial.X)).coeff m) ≤ 1 ↔
        O.valuation (g.coeff m) ≤ O.valuation t ^ m := by
    intro g m
    rw [Polynomial.comp_C_mul_X_coeff, map_mul, map_pow, map_inv₀, inv_pow,
      mul_inv_le_iff₀ (pow_pos hvt m), one_mul]
  let θ : Polynomial Ω →+* Polynomial Ω := Polynomial.compRingHom (Polynomial.C t⁻¹ * Polynomial.X)
  have hθ : ∀ g, θ g = g.comp (Polynomial.C t⁻¹ * Polynomial.X) := fun g => rfl
  have aux_sym_5102 : (p.map (θ.comp f)).eval (θ G) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hG, map_zero]
  have hint : IsIntegral (Polynomial O) (θ G) := by
    refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (hp.map _) ?_
      (by rw [aux_sym_5102]; exact isIntegral_zero) ?_
    · intro h
      have h1 : p.map (θ.comp f) = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hp.map _) h
      rw [h1, Polynomial.eval_one] at aux_sym_5102
      exact one_ne_zero aux_sym_5102
    · intro i
      rw [Polynomial.coeff_map, Polynomial.isIntegral_iff_isIntegral_coeff]
      intro m
      have hmem : ((θ.comp f) (p.coeff i)).coeff m ∈ O := by
        rw [← O.valuation_le_one_iff, RingHom.comp_apply, hθ, aux_sym_3318]
        exact hf _ m
      simpa using isIntegral_algebraMap (R := O) (A := Ω) (x := ⟨_, hmem⟩)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.coeff j)
  rw [← aux_sym_3318, ← hθ, O.valuation_le_one_iff, ← hy]
  exact y.2

theorem mvpoly_of_aeval_lem_2
    (hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ aux_sym_9734 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s) :
    IsIntegrallyClosed (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) := by
  classical
  have := aux_lem_12201 (k := k) q
  let φ : MvPolynomial (Fin n ⊕ Fin M) k →ₐ[k] Polynomial Ω :=
    aeval fun i => Polynomial.C (q i) * Polynomial.X
  have aux_sym_5181 : ∀ P, φ P = 0 ↔ P ∈ mvpolyIdealAevalDef_9 k q := poly_aeval_iff_of_mvpoly_lem q
  by_cases hq : q = 0
  · have hφ : ∀ P, φ P = Polynomial.C (aeval q P) := by
      intro P
      have : φ = (Polynomial.CAlgHom : Ω →ₐ[k] Polynomial Ω).comp (aeval q) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simp [φ, hq]
      rw [this]; rfl
    let ψ : (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) →+* Ω :=
      Ideal.Quotient.lift _ (aeval q).toRingHom fun P hP => by
        have := (aux_sym_5181 P).mpr hP
        rw [hφ, Polynomial.C_eq_zero] at this
        exact this
    have hψ : Function.Injective ψ := by
      refine (injective_iff_map_eq_zero ψ).mpr fun a ha => ?_
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ((aux_sym_5181 P).mp ?_)
      have ha' : aeval q P = 0 := by simpa [ψ] using ha
      rw [hφ, ha', map_zero]
    let _ : Algebra (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) Ω := ψ.toAlgebra
    have : FaithfulSMul (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hψ
    have : IsIntegrallyClosedIn (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) Ω := by
      refine isIntegrallyClosedIn_iff.mpr ⟨hψ, fun {x} hx => ?_⟩
      obtain ⟨p, aux_sym_6094, hp⟩ := hx
      have hx1 : ∀ O : ValuationSubring Ω, Over k O → O.valuation x ≤ aux_sym_9734 O q ^ 0 := by
        intro O hO
        have hC := coeff_le_of_poly_ring_hom_lem ((Polynomial.C : Ω →+* Polynomial Ω).comp ψ) O
          one_ne_zero ?_ aux_sym_6094 (G := Polynomial.C x) ?_ 0
        · simpa using hC
        · intro a m
          obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
          rw [RingHom.comp_apply, Polynomial.coeff_C]
          split_ifs
          · have hP : ψ (Ideal.Quotient.mk _ P) = algebraMap k Ω (constantCoeff P) := by
              simp [ψ, hq, MvPolynomial.aeval_zero]
            rw [hP, map_one, one_pow]
            exact (O.valuation_le_one_iff _).mpr (hO _)
          · simp
        · rw [← Polynomial.hom_eval₂, show p.eval₂ ψ x = 0 from hp, map_zero]
      obtain ⟨P, -, hP⟩ := hnorm 0 x hx1
      exact ⟨Ideal.Quotient.mk _ P, (Ideal.Quotient.lift_mk _ _ _).trans hP⟩
    exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ Ω
  · let ψ : (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) →+* Polynomial Ω :=
      Ideal.Quotient.lift _ φ.toRingHom fun P hP => (aux_sym_5181 P).mpr hP
    have hψ : Function.Injective ψ := by
      refine (injective_iff_map_eq_zero ψ).mpr fun a ha => ?_
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((aux_sym_5181 P).mp ha)
    let _ : Algebra (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) (Polynomial Ω) := ψ.toAlgebra
    have : FaithfulSMul (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) (Polynomial Ω) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hψ
    obtain ⟨i₀, hi₀⟩ : ∃ i, q i ≠ 0 := Function.ne_iff.mp hq
    have : IsIntegrallyClosedIn (MvPolynomial (Fin n ⊕ Fin M) k ⧸ mvpolyIdealAevalDef_9 k q) (Polynomial Ω) := by
      refine isIntegrallyClosedIn_iff.mpr ⟨hψ, fun {G} hG => ?_⟩
      obtain ⟨p, aux_sym_6094, hp⟩ := hG
      have hcoeff : ∀ j, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k,
          P.IsHomogeneous j ∧ aeval q P = G.coeff j := by
        intro j
        refine hnorm j _ fun O hO => ?_
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n ⊕ Fin M))
          ⟨i₀, Finset.mem_univ _⟩ fun i => O.valuation (q i)
        have h_step_45363 : aux_sym_9734 O q = O.valuation (q i) := hi
        have h_step_42409 : q i ≠ 0 := by
          intro h0
          have hle : O.valuation (q i₀) ≤ aux_sym_9734 O q :=
            Finset.le_sup (f := fun i => O.valuation (q i)) (Finset.mem_univ i₀)
          rw [h_step_45363, h0, map_zero, le_zero_iff, Valuation.zero_iff] at hle
          exact hi₀ hle
        rw [h_step_45363]
        refine coeff_le_of_poly_ring_hom_lem ψ O h_step_42409 (fun a m => ?_) aux_sym_6094 hp j
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← h_step_45363, Ideal.Quotient.lift_mk]
        change O.valuation ((φ P).coeff m) ≤ _
        rw [poly_coeff_of_mvpoly_lem_6]
        exact aeval_le_of_mvpoly_lem_10 q O hO (homogeneousComponent_isHomogeneous m P)
      choose P h_step_35345 h_step_8840 using hcoeff
      refine ⟨Ideal.Quotient.mk _ (∑ j ∈ Finset.range (G.natDegree + 1), P j), ?_⟩
      change ψ _ = G
      rw [Ideal.Quotient.lift_mk]
      ext m
      change (φ _).coeff m = _
      have hc : ∀ j, homogeneousComponent m (P j) = if m = j then P j else 0 :=
        fun j => homogeneousComponent_of_mem (h_step_35345 j)
      rw [poly_coeff_of_mvpoly_lem_6, map_sum, map_sum]
      simp only [hc, apply_ite (aeval q), map_zero, Finset.sum_ite_eq, Finset.mem_range, h_step_8840]
      split_ifs with h
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (Polynomial Ω)

end build

theorem le_of_submodule_lem_49 {σ : Type} [Fintype σ] {q : σ → Ω} (O : ValuationSubring Ω)
    (hO : Over k O) {s : Ω} (hs : s ∈ Submodule.span k (Set.range q)) :
    O.valuation s ≤ aux_sym_9734 O q := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Finset.le_sup (f := fun i => O.valuation (q i)) (Finset.mem_univ i)
  | zero => simp
  | add x y _ _ hx hy => exact (O.valuation.map_add x y).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans hx

theorem eq_of_submodule_lem_40 {ι σ : Type} [Fintype ι] [Fintype σ] {a : ι → Ω} {r : ℕ} {q : σ → Ω}
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ aux_sym_7717 k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    aux_sym_9734 O q = aux_sym_9734 O a ^ r := by
  classical
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩) O hO
  · rcases isEmpty_or_nonempty ι with hι | hι
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · have h1 : (1 : Ω) ∈ aux_sym_7717 k a 0 := fun O' _ => by simp
        simpa using le_of_submodule_lem_49                                  O hO ((hq 1).2 h1)
      · have h0 : aux_sym_9734 O a = 0 := by
          simpa [aux_sym_9734, Finset.univ_eq_empty] using (le_antisymm bot_le zero_le : (⊥ : O.ValueGroup) = 0)
        rw [h0, zero_pow hr.ne']
        exact zero_le
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun i => O.valuation (a i)
      have hmem : a i ^ r ∈ aux_sym_7717 k a r := fun O' _ => by
        rw [map_pow]
        exact pow_le_pow_left' (Finset.le_sup (f := fun i => O'.valuation (a i)) (Finset.mem_univ i)) r
      have h := le_of_submodule_lem_49 O hO ((hq _).2 hmem)
      rw [map_pow] at h
      unfold aux_sym_9734
      rw [hi]
      exact h
theorem aux_lem_23552 {X Y : Set Ω} {a : Ω} (ha : IsAlgebraic (adjoin k X) a)
    (hX : ∀ x ∈ X, IsAlgebraic (adjoin k Y) x) : IsAlgebraic (adjoin k Y) a := by
  set K := adjoin k Y
  set E : IntermediateField K Ω := IntermediateField.adjoin K X
  have : Algebra.IsAlgebraic K E := isAlgebraic_adjoin fun x hx => (hX x hx).isIntegral
  have hle : (adjoin k X).toSubalgebra ≤ (E.restrictScalars k).toSubalgebra := by
    show adjoin k X ≤ E.restrictScalars k
    rw [adjoin_le_iff]
    intro x hx
    exact subset_adjoin K X hx
  have hE : IsAlgebraic E a := IsAlgebraic.tower_top_of_subalgebra_le hle ha
  exact hE.restrictScalars K

end base

end
end aux_sym_10583
