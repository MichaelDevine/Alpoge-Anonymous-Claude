module
public import Proofs.MvPolynomial.MvpolyPolyRingHom32
public import Proofs.WittVector.WittMvpolyPoly10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem mvpoly_ne_zero_lem_24 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem witt_mvpoly_lem_2 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem coeff_eq_of_witt_lem_28 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (mvpoly_ne_zero_lem_24 _) witt_mvpoly_lem_2
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem coeff_eq_of_witt_lem_36 {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← coeff_eq_of_witt_lem_28, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have aux_sym_8036 : n.coeff 0 ≠ 0 := hu.ne_zero
  have aux_sym_10642 : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨aux_sym_10642, ?_⟩
  rw [aux_sym_10642] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ aux_sym_8036, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section AuxNs2543

variable {p : ℕ} [Fact p.Prime]

private theorem aux_eq_lem_10054 {S : Type} [CommRing S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 c t) :
    wittDef_32 x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [aux_sym_8554] at h
  · simp only [aux_sym_8554] at h
    subst h
    cases c' <;> simp [wittDef_32, aux_sym_8554, den]
  · simp [aux_sym_8554] at h

private theorem coeff_eq_lem_194 {S : Type} [Field S] [CharP S p] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (wittDef_32 x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (wittDef_32 x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := coeff_eq_of_witt_lem_36 (x (den c)) hu
  rw [aux_eq_lem_10054 x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [coeff_eq_of_witt_lem_28, h0, h1]
  ring

end AuxNs2543

section AuxNs1244

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem coeff_eval_lem_4 (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end AuxNs1244

section MvpolyPolyNs70

variable {p : ℕ} [Fact p.Prime]

private theorem coeff_sum_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem coeff_sum_lt_lem_2 {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_lem]
  split_ifs <;> first | omega | simp

private theorem poly_lem_93 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem eq_of_poly_ring_hom_lem {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem poly_mem_of_ring_hom_lem {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem poly_sum_mem_of_ring_hom_lem {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (aux_sym_6589 : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := aux_sym_6589 k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S]

private def wittRingHomSubringDef (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S) :
    Subring (mvpolyDef_152 𝒞 d₀ d') :=
  RingHom.eqLocus ((algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r).toRingHom.comp
    (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (wittRingHomEvalDef x))

private theorem mem_of_coeff_lem_2 {c : Bool} {x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 c t) :
    X t ∈ wittRingHomSubringDef c x r := by
  change (algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r) (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c (X t)) =
    WittVector.constantCoeff (wittRingHomEvalDef x (X t))
  rw [ringHomEvalDef, eval₂Hom_X', ite_eq_left ht, auxDef_12710, auxDef_2550, auxDef_9712, map_mul, algHomPrimeCoeffDef,
    aeval_X, aeval_X, wittRingHomEvalDef, eval₂Hom_X', WittVector.constantCoeff_apply,
    (coeff_eq_lem_194 x ht hu).1]
  rfl

end MvpolyPolyNs70

section h_step_36296

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S]

omit [CharP S p] in
private theorem witt_eval_of_poly_lem {c : Bool} {x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (mvpolyDef_152 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (wittRingHomSubringDef c x r).subtype)
    (w : mvpolyDef_285 𝒞 d₀ d' (aux_sym_1256.aux_sym_7932 p))
    (s : S) (hw : algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r w = s) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r ((h.map (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c)).eval w) =
      ((h.map (wittRingHomEvalDef x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := eq_of_poly_ring_hom_lem hh
  have h1 : algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r ((h.map (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c)).eval w) =
      ((h.map (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c)).map
        (algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c))
      (algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem poly_sum_mem_of_coeff_lem {c : Bool} {x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → AuxNs1303 𝒞 d₀ d')
    (ht : ∀ k, aux_sym_8554 c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : mvpolyDef_152 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (wittRingHomSubringDef c x r).subtype :=
  poly_sum_mem_of_ring_hom_lem _ _ fun k => ⟨⟨X (t k), mem_of_coeff_lem_2 r hu (ht k)⟩, rfl⟩

end h_step_36296

section h_step_48631

variable {p : ℕ} [Fact p.Prime]

private theorem mvpoly_aeval_eq_of_ring_hom_lem_8 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem poly_sum_lem {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem poly_sum_le_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S]

private theorem coeff_eq_lem_5 {c : Bool} (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 c t) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_12710 (aux_sym_1256.aux_sym_7932 p) t) = (wittDef_32 x t).coeff 0 := by
  rw [(coeff_eq_lem_194 x ht hu).1, auxDef_12710, auxDef_2550, auxDef_9712, map_mul, algHomPrimeCoeffDef, aeval_X, aeval_X]
  rfl

private theorem coeff_eq_lem_118 {c : Bool} (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 c t) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_14072 (aux_sym_1256.aux_sym_7932 p) p c t) = (wittDef_32 x t).coeff 1 := by
  rw [(coeff_eq_lem_194 x ht hu).2, auxDef_14072, auxDef_2550, auxDef_2550, auxDef_2550, auxDef_9712]
  simp only [map_sub, map_mul, map_pow, algHomPrimeCoeffDef, aeval_X]
  rfl

private theorem coeff_lem_16 {c : Bool} (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_2830 (𝒞 := 𝒞) (d' := d') (aux_sym_1256.aux_sym_7932 p) c k) =
      (((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).coeff k).coeff 0 ∧
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_10642 (𝒞 := 𝒞) (d' := d') (aux_sym_1256.aux_sym_7932 p) p c k) =
      (((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, polySumDef_16, coeff_sum_lt_lem_2, auxDef_2830, auxDef_10642]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [wittRingHomEvalDef, eval₂Hom_X']
    exact ⟨coeff_eq_lem_5 x r hu rfl, coeff_eq_lem_118 x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem coeff_lem_18 {c : Bool} (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_1619 (d' := d') (aux_sym_1256.aux_sym_7932 p) c a k) =
      (((polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittRingHomEvalDef x)).coeff k).coeff 0 ∧
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x r (auxDef_8705 (d' := d') (aux_sym_1256.aux_sym_7932 p) p c a k) =
      (((polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittRingHomEvalDef x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, polySumDef_11, coeff_sum_lem, auxDef_1619, auxDef_8705]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [wittRingHomEvalDef, eval₂Hom_X']
    exact ⟨coeff_eq_lem_5 x r hu rfl, coeff_eq_lem_118 x r hu rfl⟩
  · simp [dite_eq_right h]

end h_step_48631

section Homogenize

private theorem aeval_lem_58 {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : AuxStruct4 K dep)
    (hP : ∀ m ∈ P.support, sumDef_105 m ≤ g) (B : S) (z : aux_sym_384 dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (mvpolyCoeffFinsuppDef_13 K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [mvpolyCoeffFinsuppDef_13, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : aux_sym_384 dep ⊕ Unit)) ^ k) = B ^ sumDef_105 m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, sumDef_105, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ sumDef_105 m * B ^ (g - sumDef_105 m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem coeff_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth} (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P)
    {S : Type} [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (aux_sym_8683 : ∀ i, wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ = 0) :
    algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x (ρ.coeff 0) (auxDef_4955 (aux_sym_1256.aux_sym_7932 p) p g a b a₀ c P) =
      auxDef_7641 g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  set φ := algHomPrimeCoeffDef (aux_sym_1256.aux_sym_7932 p) c x (ρ.coeff 0) with hφ
  have aux_sym_5102 : φ (auxDef_12636 (aux_sym_1256.aux_sym_7932 p)) = ρ.coeff 0 := by
    rw [hφ, algHomPrimeCoeffDef, auxDef_12636, aeval_X]
    rfl
  set aux_sym_5344 := ((polyDef_29 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ with h_step_43432
  have hprim : polyDef_29 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (wittRingHomSubringDef c x (ρ.coeff 0)).subtype :=
    poly_sum_mem_of_coeff_lem hu _ fun _ => rfl
  have h_step_38918 : φ (evalDef_24 (aux_sym_1256.aux_sym_7932 p) c) = aux_sym_5344.coeff 0 := by
    rw [evalDef_24, witt_eval_of_poly_lem hprim _ _ aux_sym_5102, coeff_eval_lem_4]
  have h_step_8418 : polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (wittRingHomSubringDef c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (poly_sum_mem_of_coeff_lem hu _ fun _ => rfl)
  have hA : φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) =
      ((Polynomial.derivative ((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x))).eval
        aux_sym_5344).coeff 0 := by
    rw [polyEvalDef_21, witt_eval_of_poly_lem (poly_mem_of_ring_hom_lem _ h_step_8418) _ _ h_step_38918,
      coeff_eval_lem_4 (Polynomial.derivative ((polySumDef_16 c).map (wittRingHomEvalDef x))) aux_sym_5344,
      Polynomial.derivative_map]
  have h_step_28536 : ((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval aux_sym_5344 = 0 := by
    set M := (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x) with hM
    set Q := ((polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (polyDef_29 c)).map (wittRingHomEvalDef x)
      with hQ
    have h_step_24035 : M.Monic := (poly_lem_93 c).map _
    have h_step_33150 : M.natDegree = d' := by
      rw [hM, (poly_lem_93 c).natDegree_map, polySumDef_4, poly_sum_lem]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := aux_sym_8683 (Sum.inl ⟨k, hk⟩)
        rw [aevalSumDef, polyDef_49, polyCoeffDef_13, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (poly_lem_93 c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_step_24035) ?_
        rw [Polynomial.degree_eq_natDegree h_step_24035.ne_zero, h_step_33150]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have h_step_267 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at h_step_267
  have hy : ∀ a, wittEvalDef c x ρ (Sum.inl a) =
      ((polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittRingHomEvalDef x)).eval aux_sym_5344 := by
    intro a
    simp only [wittEvalDef, auxDef_9411, Sum.elim_inl, polySumDef_10, polySumDef_11, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, h_step_43432]
  have h_step_14818 : ∀ a, polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (wittRingHomSubringDef c x (ρ.coeff 0)).subtype :=
    fun a => poly_sum_mem_of_coeff_lem hu _ fun _ => rfl
  have h_step_54573 : ∀ a, φ (evalDef_11 (aux_sym_1256.aux_sym_7932 p) c a) = (wittEvalDef c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [evalDef_11, witt_eval_of_poly_lem (h_step_14818 a) _ _ h_step_38918, hy,
      coeff_eval_lem_4 ((polySumDef_11 c a).map (wittRingHomEvalDef x)) aux_sym_5344]
  have h_step_46416 : ∀ a, φ (polyPrimeEvalDef_16 (aux_sym_1256.aux_sym_7932 p) p c a) =
      φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p * (wittEvalDef c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, aux_sym_1515⟩ := Classical.choose_spec (aux_lem_14088 d₀ p)
    set aux_sym_3954 := (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)
    set hW := (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittRingHomEvalDef x) with h_step_10539
    have hcd : aux_sym_3954.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [polySumDef_16, poly_sum_lem])
    have h_step_3438 : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (poly_sum_le_lem _ _)
    have aux_sym_4538 := aux_sym_1515 S aux_sym_3954 aux_sym_5344 hcd
    have aux_sym_8600 := aux_sym_1515 S hW aux_sym_5344 h_step_3438
    rw [h_step_28536, WittVector.zero_coeff] at aux_sym_4538
    have hD : φ (((Polynomial.derivative (polySumDef_11 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (ringHomEvalDef (aux_sym_1256.aux_sym_7932 p) c)).eval (evalDef_24 (aux_sym_1256.aux_sym_7932 p) c)) =
        ((Polynomial.derivative hW).eval aux_sym_5344).coeff 0 := by
      rw [witt_eval_of_poly_lem (poly_mem_of_ring_hom_lem _ (h_step_14818 a)) _ _ h_step_38918,
        coeff_eval_lem_4 (Polynomial.derivative hW) aux_sym_5344, h_step_10539, Polynomial.derivative_map]
    have h_step_21458 : φ (primeEvalDef_6 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (aux_sym_1256.aux_sym_7932 p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (aux_sym_3954.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (aux_sym_3954.coeff k).coeff 1)) fun _ => aux_sym_5344.coeff 0)
          (Classical.choose (aux_lem_14088 d₀ p)) := by
      rw [primeEvalDef_6, mvpolyPrimeDef_3]
      refine (mvpoly_aeval_eq_of_ring_hom_lem_8 (φ : mvpolyDef_285 𝒞 d₀ d' (aux_sym_1256.aux_sym_7932 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (aux_lem_14088 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (coeff_lem_16 x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (coeff_lem_16 x (ρ.coeff 0) hu k).2
      · simpa using h_step_38918
    have h_step_22564 : φ (primeEvalDef_5 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (aux_sym_1256.aux_sym_7932 p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => aux_sym_5344.coeff 0)
          (Classical.choose (aux_lem_14088 d₀ p)) := by
      rw [primeEvalDef_5, mvpolyPrimeDef_3]
      refine (mvpoly_aeval_eq_of_ring_hom_lem_8 (φ : mvpolyDef_285 𝒞 d₀ d' (aux_sym_1256.aux_sym_7932 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (aux_lem_14088 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (coeff_lem_18 x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (coeff_lem_18 x (ρ.coeff 0) hu a k).2
      · simpa using h_step_38918
    rw [polyPrimeEvalDef_16, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, h_step_21458, h_step_22564, hA, hy a]
    linear_combination (-(((Polynomial.derivative aux_sym_3954).eval aux_sym_5344).coeff 0 ^ p)) * aux_sym_8600 +
      (((Polynomial.derivative hW).eval aux_sym_5344).coeff 0 ^ p) * aux_sym_4538
  have h_step_30432 : ∀ j,
      φ (evalDef_6 (aux_sym_1256.aux_sym_7932 p) c j) = (wittEvalDef c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [evalDef_6, witt_eval_of_poly_lem
      (h := polySumDef_26 fun k => X (auxDef_10725 c j k))
      (poly_sum_mem_of_coeff_lem hu (fun k => auxDef_10725 c j k) fun _ => rfl) _ _ aux_sym_5102,
      ← coeff_eval_lem_4]
    rfl
  have h_step_20222 : ∀ f, φ (evalDef_31 (aux_sym_1256.aux_sym_7932 p) c f) =
      (((polyDef_56 c f).map (wittRingHomEvalDef x)).eval ρ).coeff 0 := by
    intro f
    rw [evalDef_31, witt_eval_of_poly_lem
      (h := polyDef_56 c f)
      (poly_sum_mem_of_coeff_lem hu (fun k => auxDef_10446 c f k) fun _ => rfl) _ _ aux_sym_5102,
      coeff_eval_lem_4]
  have hhom : ∀ f,
      φ (aeval (primeDef_97 (aux_sym_1256.aux_sym_7932 p) p c) (mvpolyCoeffFinsuppDef_13 (aux_sym_1256.aux_sym_7932 p) g (P f))) =
        φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ (p * g) *
          ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (wittEvalDef c x ρ) (P f) := by
    intro f
    have aux_sym_8921 : ∀ m ∈ (P f).support, sumDef_105 m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : aux_sym_384 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : sumDef_105 m = Finsupp.weight (fun v : aux_sym_384 𝒞.depth => v.1.2) m := by
        rw [sumDef_105, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (primeDef_97 (d₀ := d₀) (d' := d') (aux_sym_1256.aux_sym_7932 p) p c i)) =
        Sum.elim (fun v => (φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p) ^ v.1.2 *
          (wittEvalDef c x ρ v.1.1).coeff v.1.2) fun _ => φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then evalDef_11 (aux_sym_1256.aux_sym_7932 p) c a
              else polyPrimeEvalDef_16 (aux_sym_1256.aux_sym_7932 p) p c a) =
            (φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p) ^ 0 * (wittEvalDef c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, h_step_54573, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then evalDef_11 (aux_sym_1256.aux_sym_7932 p) c a
              else polyPrimeEvalDef_16 (aux_sym_1256.aux_sym_7932 p) p c a) =
            (φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p) ^ 1 * (wittEvalDef c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, h_step_46416, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (evalDef_6 (aux_sym_1256.aux_sym_7932 p) c j) =
            (φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p) ^ 0 * (wittEvalDef c x ρ (Sum.inr j)).coeff 0
          rw [h_step_30432, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c ^ p) = φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ p
        rw [map_pow]
    rw [hsub, aeval_lem_58 g (P f) aux_sym_8921, ← pow_mul]
    rfl
  have hA' : φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) =
      (((Polynomial.derivative (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (wittRingHomEvalDef x)).eval
        aux_sym_5344).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [auxDef_4955, map_mul, map_pow, map_pow, map_sum, h_step_54573, auxDef_7641, ← hA']
  simp only [map_mul, map_pow, h_step_20222, hhom,
    mul_left_comm _ (φ (polyEvalDef_21 (aux_sym_1256.aux_sym_7932 p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end aux_sym_5167.aux_sym_6953
