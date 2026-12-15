module
public import Proofs.PolynomialRings.AbelianHeightsUniversalMvpolyPolyStruct352
public import Proofs.WittSubspace.AbelianHeightsSum176

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem witt_mvpoly_poly_ne_zero_lem_4 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem witt_mvpoly_poly_eq_lem :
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

private theorem coeff_eq_of_witt_lem_64 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_4 _) witt_mvpoly_poly_eq_lem
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem coeff_eq_of_witt_lem_84 {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← coeff_eq_of_witt_lem_64, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have coeff_ne_zero_of_val_lem : n.coeff 0 ≠ 0 := hu.ne_zero
  have abs_sum_le_lem_246 : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨abs_sum_le_lem_246, ?_⟩
  rw [abs_sum_le_lem_246] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section RationalValues

variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_eq_lem_2152 {S : Type} [CommRing S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    {c : Bool} {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 c t) :
    wittDef_106 x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [absDef_458] at h
  · simp only [absDef_458] at h
    subst h
    cases c' <;> simp [wittDef_106, absDef_458, den]
  · simp [absDef_458] at h

private theorem coeff_eq_lem_1002 {S : Type} [Field S] [CharP S p] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    {c : Bool} {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (wittDef_106 x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (wittDef_106 x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := coeff_eq_of_witt_lem_84 (x (den c)) hu
  rw [witt_subspace_eq_lem_2152 x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [coeff_eq_of_witt_lem_64, h0, h1]
  ring

end RationalValues

section WittSubspaceNs190

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem witt_coeff_eq_of_poly_lem (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end WittSubspaceNs190

section PolynomialRingsNs1792

variable {p : ℕ} [Fact p.Prime]

private theorem witt_subspace_lt_of_poly_coeff_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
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

private theorem combinatorics_graph_lt_of_poly_coeff_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, witt_subspace_lt_of_poly_coeff_lem]
  split_ifs <;> first | omega | simp

private theorem witt_subspace_prop_lem_532 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem witt_subspace_eq_of_poly_lem {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem poly_deriv_mem_lem {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem poly_mem_of_sum_lem {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (core_arithmetic_eq_lem_15176 : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_15176 k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]

private def wittSubspaceDef_392 (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S) :
    Subring (mvpolyPolyDef_678 𝒞 d₀ d') :=
  RingHom.eqLocus ((primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r).toRingHom.comp
    (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (wittDef_36 x))

private theorem witt_subspace_mem_of_coeff_lem {c : Bool} {x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 c t) :
    X t ∈ wittSubspaceDef_392 c x r := by
  change (primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r) (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c (X t)) =
    WittVector.constantCoeff (wittDef_36 x (X t))
  rw [primeDef_8, eval₂Hom_X', ite_eq_left ht, polynomialRingsDef_1132, polynomialRingsDef_234, polynomialRingsDef_870, map_mul, primeDef_208,
    aeval_X, aeval_X, wittDef_36, eval₂Hom_X', WittVector.constantCoeff_apply,
    (coeff_eq_lem_1002 x ht hu).1]
  rfl

end PolynomialRingsNs1792

section h_step_hyp_41106

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]

omit [CharP S p] in
private theorem witt_eq_of_poly_lem {c : Bool} {x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (wittSubspaceDef_392 c x r).subtype)
    (w : MvpolyPolyStruct352 𝒞 d₀ d' (MatrixLinearNs370.AlgClosureLoc6 p))
    (s : S) (hw : primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r w = s) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r ((h.map (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c)).eval w) =
      ((h.map (wittDef_36 x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := witt_subspace_eq_of_poly_lem hh
  have h1 : primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r ((h.map (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c)).eval w) =
      ((h.map (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c)).map
        (primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c))
      (primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem poly_mem_of_coeff_sum_lem {c : Bool} {x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → SharpForm 𝒞 d₀ d')
    (ht : ∀ k, absDef_458 c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : mvpolyPolyDef_678 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (wittSubspaceDef_392 c x r).subtype :=
  poly_mem_of_sum_lem _ _ fun k => ⟨⟨X (t k), witt_subspace_mem_of_coeff_lem r hu (ht k)⟩, rfl⟩

end h_step_hyp_41106

section h_step_hyp_54924

variable {p : ℕ} [Fact p.Prime]

private theorem mvpoly_poly_eq_lem_1742 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem poly_nat_deg_sum_eq_lem {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem poly_nat_deg_sum_le_lem {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]

private theorem coeff_eq_lem_30 {c : Bool} (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 c t) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (polynomialRingsDef_1132 (MatrixLinearNs370.AlgClosureLoc6 p) t) = (wittDef_106 x t).coeff 0 := by
  rw [(coeff_eq_lem_1002 x ht hu).1, polynomialRingsDef_1132, polynomialRingsDef_234, polynomialRingsDef_870, map_mul, primeDef_208, aeval_X, aeval_X]
  rfl

private theorem coeff_eq_lem_606 {c : Bool} (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 c t) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (polynomialRingsDef_1230 (MatrixLinearNs370.AlgClosureLoc6 p) p c t) = (wittDef_106 x t).coeff 1 := by
  rw [(coeff_eq_lem_1002 x ht hu).2, polynomialRingsDef_1230, polynomialRingsDef_234, polynomialRingsDef_234, polynomialRingsDef_234, polynomialRingsDef_870]
  simp only [map_sub, map_mul, map_pow, primeDef_208, aeval_X]
  rfl

private theorem witt_subspace_prop_of_coeff_lem_2 {c : Bool} (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (IsPolynomialRingsLtPred36 (𝒞 := 𝒞) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) c k) =
      (((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).coeff k).coeff 0 ∧
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (IsPolynomialRingsLtPred124 (𝒞 := 𝒞) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p c k) =
      (((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, polySumDef_8, combinatorics_graph_lt_of_poly_coeff_lem, IsPolynomialRingsLtPred36, IsPolynomialRingsLtPred124]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [wittDef_36, eval₂Hom_X']
    exact ⟨coeff_eq_lem_30 x r hu rfl, coeff_eq_lem_606 x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem witt_subspace_prop_of_coeff_lem_4 {c : Bool} (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (IsPolynomialRingsLtPred20 (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) c a k) =
      (((mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittDef_36 x)).coeff k).coeff 0 ∧
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x r (IsPrimeLtPred6 (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p c a k) =
      (((mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittDef_36 x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, mvpolyPolyPrimeDef_10, witt_subspace_lt_of_poly_coeff_lem, IsPolynomialRingsLtPred20, IsPrimeLtPred6]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [wittDef_36, eval₂Hom_X']
    exact ⟨coeff_eq_lem_30 x r hu rfl, coeff_eq_lem_606 x r hu rfl⟩
  · simp [dite_eq_right h]

end h_step_hyp_54924

section Homogenize

private theorem witt_subspace_eq_of_supp_lem_22 {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : CoreArithmeticNs16 K dep)
    (hP : ∀ m ∈ P.support, mvpolyPolyDef_612 m ≤ g) (B : S) (z : ConvexMeasureNs106 dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (mvpolyPolyDef_1222 K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [mvpolyPolyDef_1222, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : ConvexMeasureNs106 dep ⊕ Unit)) ^ k) = B ^ mvpolyPolyDef_612 m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, mvpolyPolyDef_612, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ mvpolyPolyDef_612 m * B ^ (g - mvpolyPolyDef_612 m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem witt_subspace_prop_of_witt_prime_lem_12 {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth} (hP : 𝒞.IsPrimePropPred4 p g e b P)
    {S : Type} [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (log_height_finrank_le_lem_62 : ∀ i, wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ = 0) :
    primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x (ρ.coeff 0) (mvpolyPolyProdDef_22 (MatrixLinearNs370.AlgClosureLoc6 p) p g a b a₀ c P) =
      coreArithmeticDef_1616 g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  set φ := primeDef_208 (MatrixLinearNs370.AlgClosureLoc6 p) c x (ρ.coeff 0) with hφ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : φ (mvpolyPolyDef_1296 (MatrixLinearNs370.AlgClosureLoc6 p)) = ρ.coeff 0 := by
    rw [hφ, primeDef_208, mvpolyPolyDef_1296, aeval_X]
    rfl
  set mvpolyPolyDef_720 := ((polyDef_12 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ with h_step_hyp_49094
  have hprim : polyDef_12 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (wittSubspaceDef_392 c x (ρ.coeff 0)).subtype :=
    poly_mem_of_coeff_sum_lem hu _ fun _ => rfl
  have h_step_hyp_44052 : φ (polynomialRingsDef_910 (MatrixLinearNs370.AlgClosureLoc6 p) c) = mvpolyPolyDef_720.coeff 0 := by
    rw [polynomialRingsDef_910, witt_eq_of_poly_lem hprim _ _ witt_subspace_prop_of_mvpoly_poly_lem_138, witt_coeff_eq_of_poly_lem]
  have h_step_hyp_9574 : polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (wittSubspaceDef_392 c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (poly_mem_of_coeff_sum_lem hu _ fun _ => rfl)
  have hA : φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) =
      ((Polynomial.derivative ((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x))).eval
        mvpolyPolyDef_720).coeff 0 := by
    rw [polyDerivDef_2, witt_eq_of_poly_lem (poly_deriv_mem_lem _ h_step_hyp_9574) _ _ h_step_hyp_44052,
      witt_coeff_eq_of_poly_lem (Polynomial.derivative ((polySumDef_8 c).map (wittDef_36 x))) mvpolyPolyDef_720,
      Polynomial.derivative_map]
  have h_eq_zero_hyp_84 : ((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval mvpolyPolyDef_720 = 0 := by
    set M := (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x) with hM
    set Q := ((polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (polyDef_12 c)).map (wittDef_36 x)
      with hQ
    have h_step_hyp_27176 : M.Monic := (witt_subspace_prop_lem_532 c).map _
    have h_log_hyp_324 : M.natDegree = d' := by
      rw [hM, (witt_subspace_prop_lem_532 c).natDegree_map, polySumDef, poly_nat_deg_sum_eq_lem]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := log_height_finrank_le_lem_62 (Sum.inl ⟨k, hk⟩)
        rw [absAbsSumDef, polyDef_26, matrixCoeffDef_8, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (witt_subspace_prop_lem_532 c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_step_hyp_27176) ?_
        rw [Polynomial.degree_eq_natDegree h_step_hyp_27176.ne_zero, h_log_hyp_324]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have h_step_hyp_338 : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at h_step_hyp_338
  have hy : ∀ a, wittDef_32 c x ρ (Sum.inl a) =
      ((mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittDef_36 x)).eval mvpolyPolyDef_720 := by
    intro a
    simp only [wittDef_32, mvpolyPolyDef_974, Sum.elim_inl, polySumDef_4, mvpolyPolyPrimeDef_10, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, h_step_hyp_49094]
  have h_step_hyp_16820 : ∀ a, mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (wittSubspaceDef_392 c x (ρ.coeff 0)).subtype :=
    fun a => poly_mem_of_coeff_sum_lem hu _ fun _ => rfl
  have h_step_hyp_61668 : ∀ a, φ (primeDef_98 (MatrixLinearNs370.AlgClosureLoc6 p) c a) = (wittDef_32 c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [primeDef_98, witt_eq_of_poly_lem (h_step_hyp_16820 a) _ _ h_step_hyp_44052, hy,
      witt_coeff_eq_of_poly_lem ((mvpolyPolyPrimeDef_10 c a).map (wittDef_36 x)) mvpolyPolyDef_720]
  have h_step_hyp_52434 : ∀ a, φ (polyDerivPrimeDef (MatrixLinearNs370.AlgClosureLoc6 p) p c a) =
      φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p * (wittDef_32 c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, zmodDef_48⟩ := Classical.choose_spec (witt_subspace_eq_lem_1488 d₀ p)
    set coreArithmeticDef_1054 := (polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)
    set hW := (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (wittDef_36 x) with h_log_height_hyp_20
    have hcd : coreArithmeticDef_1054.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [polySumDef_8, poly_nat_deg_sum_eq_lem])
    have h_nat_deg_le_hyp_12 : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (poly_nat_deg_sum_le_lem _ _)
    have mvpoly_poly_eq_lem_1066 := zmodDef_48 S coreArithmeticDef_1054 mvpolyPolyDef_720 hcd
    have artin_galois_eq_lem_8148 := zmodDef_48 S hW mvpolyPolyDef_720 h_nat_deg_le_hyp_12
    rw [h_eq_zero_hyp_84, WittVector.zero_coeff] at mvpoly_poly_eq_lem_1066
    have hD : φ (((Polynomial.derivative (mvpolyPolyPrimeDef_10 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (primeDef_8 (MatrixLinearNs370.AlgClosureLoc6 p) c)).eval (polynomialRingsDef_910 (MatrixLinearNs370.AlgClosureLoc6 p) c)) =
        ((Polynomial.derivative hW).eval mvpolyPolyDef_720).coeff 0 := by
      rw [witt_eq_of_poly_lem (poly_deriv_mem_lem _ (h_step_hyp_16820 a)) _ _ h_step_hyp_44052,
        witt_coeff_eq_of_poly_lem (Polynomial.derivative hW) mvpolyPolyDef_720, h_log_height_hyp_20, Polynomial.derivative_map]
    have h_mem_hyp_1720 : φ (primePrimeDef_40 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (coreArithmeticDef_1054.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (coreArithmeticDef_1054.coeff k).coeff 1)) fun _ => mvpolyPolyDef_720.coeff 0)
          (Classical.choose (witt_subspace_eq_lem_1488 d₀ p)) := by
      rw [primePrimeDef_40, mvpolyPolyPrimeDef_6]
      refine (mvpoly_poly_eq_lem_1742 (φ : MvpolyPolyStruct352 𝒞 d₀ d' (MatrixLinearNs370.AlgClosureLoc6 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (witt_subspace_eq_lem_1488 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (witt_subspace_prop_of_coeff_lem_2 x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (witt_subspace_prop_of_coeff_lem_2 x (ρ.coeff 0) hu k).2
      · simpa using h_step_hyp_44052
    have h_step_hyp_25520 : φ (primeDef_162 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => mvpolyPolyDef_720.coeff 0)
          (Classical.choose (witt_subspace_eq_lem_1488 d₀ p)) := by
      rw [primeDef_162, mvpolyPolyPrimeDef_6]
      refine (mvpoly_poly_eq_lem_1742 (φ : MvpolyPolyStruct352 𝒞 d₀ d' (MatrixLinearNs370.AlgClosureLoc6 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (witt_subspace_eq_lem_1488 d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (witt_subspace_prop_of_coeff_lem_4 x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (witt_subspace_prop_of_coeff_lem_4 x (ρ.coeff 0) hu a k).2
      · simpa using h_step_hyp_44052
    rw [polyDerivPrimeDef, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, h_mem_hyp_1720, h_step_hyp_25520, hA, hy a]
    linear_combination (-(((Polynomial.derivative coreArithmeticDef_1054).eval mvpolyPolyDef_720).coeff 0 ^ p)) * artin_galois_eq_lem_8148 +
      (((Polynomial.derivative hW).eval mvpolyPolyDef_720).coeff 0 ^ p) * mvpoly_poly_eq_lem_1066
  have h_step_hyp_34514 : ∀ j,
      φ (polynomialRingsDef_240 (MatrixLinearNs370.AlgClosureLoc6 p) c j) = (wittDef_32 c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [polynomialRingsDef_240, witt_eq_of_poly_lem
      (h := polySumDef_16 fun k => X (wittSubspaceDef_802 c j k))
      (poly_mem_of_coeff_sum_lem hu (fun k => wittSubspaceDef_802 c j k) fun _ => rfl) _ _ witt_subspace_prop_of_mvpoly_poly_lem_138,
      ← witt_coeff_eq_of_poly_lem]
    rfl
  have h_step_hyp_22856 : ∀ f, φ (polynomialRingsDef_1088 (MatrixLinearNs370.AlgClosureLoc6 p) c f) =
      (((polyDef_36 c f).map (wittDef_36 x)).eval ρ).coeff 0 := by
    intro f
    rw [polynomialRingsDef_1088, witt_eq_of_poly_lem
      (h := polyDef_36 c f)
      (poly_mem_of_coeff_sum_lem hu (fun k => wittSubspaceDef_792 c f k) fun _ => rfl) _ _ witt_subspace_prop_of_mvpoly_poly_lem_138,
      witt_coeff_eq_of_poly_lem]
  have hhom : ∀ f,
      φ (aeval (primeDef_148 (MatrixLinearNs370.AlgClosureLoc6 p) p c) (mvpolyPolyDef_1222 (MatrixLinearNs370.AlgClosureLoc6 p) g (P f))) =
        φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ (p * g) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (wittDef_32 c x ρ) (P f) := by
    intro f
    have IsPolyCoeffNatDegLePred6 : ∀ m ∈ (P f).support, mvpolyPolyDef_612 m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : ConvexMeasureNs106 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : mvpolyPolyDef_612 m = Finsupp.weight (fun v : ConvexMeasureNs106 𝒞.depth => v.1.2) m := by
        rw [mvpolyPolyDef_612, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (primeDef_148 (d₀ := d₀) (d' := d') (MatrixLinearNs370.AlgClosureLoc6 p) p c i)) =
        Sum.elim (fun v => (φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p) ^ v.1.2 *
          (wittDef_32 c x ρ v.1.1).coeff v.1.2) fun _ => φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then primeDef_98 (MatrixLinearNs370.AlgClosureLoc6 p) c a
              else polyDerivPrimeDef (MatrixLinearNs370.AlgClosureLoc6 p) p c a) =
            (φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p) ^ 0 * (wittDef_32 c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, h_step_hyp_61668, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then primeDef_98 (MatrixLinearNs370.AlgClosureLoc6 p) c a
              else polyDerivPrimeDef (MatrixLinearNs370.AlgClosureLoc6 p) p c a) =
            (φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p) ^ 1 * (wittDef_32 c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, h_step_hyp_52434, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (polynomialRingsDef_240 (MatrixLinearNs370.AlgClosureLoc6 p) c j) =
            (φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p) ^ 0 * (wittDef_32 c x ρ (Sum.inr j)).coeff 0
          rw [h_step_hyp_34514, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c ^ p) = φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ p
        rw [map_pow]
    rw [hsub, witt_subspace_eq_of_supp_lem_22 g (P f) IsPolyCoeffNatDegLePred6, ← pow_mul]
    rfl
  have hA' : φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) =
      (((Polynomial.derivative (polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (wittDef_36 x)).eval
        mvpolyPolyDef_720).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [mvpolyPolyProdDef_22, map_mul, map_pow, map_pow, map_sum, h_step_hyp_61668, coreArithmeticDef_1616, ← hA']
  simp only [map_mul, map_pow, h_step_hyp_22856, hhom,
    mul_left_comm _ (φ (polyDerivDef_2 (MatrixLinearNs370.AlgClosureLoc6 p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end Arithmetic2.AbelianHeights
