module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_step_13839

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem aux_eq_zero_lem_236 (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    sumDef_235 T m = 0 := by
  unfold sumDef_235
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem eq_of_mvpoly_lem_269 (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    mvpoly_aux_3 T n E = E := by
  have hz : ∀ m ∈ E.support, sumDef_235 T m = 0 := fun m hm =>
    aux_eq_zero_lem_236 T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (sumDef_235 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold mvpoly_aux_3
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem aux_sym_1649 (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (mvpoly_aux_3 T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold mvpoly_aux_3 at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem aeval_of_mvpoly_lem_18 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (mvpoly_aux_3 T n E) =
      x n ^ (E.support.sup (sumDef_235 T)) * eval₂ (Int.castRingHom R) y E := by
  unfold mvpoly_aux_3
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumDef_235 T m ≤ E.support.sup (sumDef_235 T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have aux_sym_8200 : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ sumDef_235 T m := by
    rw [Finsupp.prod, sumDef_235, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), aux_sym_8200]
  have aux_sym_5406 : x n ^ (E.support.sup (sumDef_235 T)) = x n ^ sumDef_235 T m *
      x n ^ (E.support.sup (sumDef_235 T) - sumDef_235 T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [aux_sym_5406]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end h_step_13839

section h_step_31043

open Polynomial in
private def mvpolyRingHomDef_15 (c : Bool) :
    MvPolynomial.supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t} →+* mvpolyDef_152 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t}).val.toRingHom

private def polySubringDef_2 (c : Bool) : Subring (Polynomial (mvpolyDef_152 𝒞 d₀ d')) :=
  Polynomial.liftsRing (mvpolyRingHomDef_15 c)

private theorem poly_mem_lem_22 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 c t) :
    Polynomial.C (X t) ∈ polySubringDef_2 c := by
  rw [polySubringDef_2, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (mvpolyRingHomDef_15 c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem poly_mem_lem_8 (c : Bool) :
    (Polynomial.X : Polynomial (mvpolyDef_152 𝒞 d₀ d')) ∈ polySubringDef_2 c := by
  rw [polySubringDef_2, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem aux_mem_lem_820 {c : Bool} {t : Fin d' → AuxNs1303 𝒞 d₀ d'}
    (h : ∀ k, aux_sym_8554 c (t k)) : polySumDef_26 (fun k => X (t k)) ∈ polySubringDef_2 c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (poly_mem_lem_22 (h k)) (Subring.pow_mem _ (poly_mem_lem_8 c) _)

private theorem aux_mem_lem_349 (c : Bool) :
    polyDef_29 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polySubringDef_2 c :=
  aux_mem_lem_820 fun _ => rfl

private theorem aux_mem_lem_1983 {c : Bool} {t : Fin d₀ → AuxNs1303 𝒞 d₀ d'}
    (h : ∀ k, aux_sym_8554 c (t k)) : polySumDef_10 c (fun k => X (t k)) ∈ polySubringDef_2 c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (poly_mem_lem_22 (h k))
    (Subring.pow_mem _ (aux_mem_lem_349 c) _)

private theorem aux_mem_lem_1729 (c : Bool) :
    polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polySubringDef_2 c :=
  Subring.add_mem _ (Subring.pow_mem _ (poly_mem_lem_8 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (poly_mem_lem_22 rfl) (Subring.pow_mem _ (poly_mem_lem_8 c) _))

private theorem aux_mem_lem_394 (c : Bool) :
    polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polySubringDef_2 c :=
  Subring.add_mem _ (Subring.pow_mem _ (poly_mem_lem_8 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (poly_mem_lem_22 rfl) (Subring.pow_mem _ (poly_mem_lem_8 c) _))

private theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem aux_mem_lem_2740 (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    auxDef_9411 (d₀ := d₀) (d' := d') c v ∈ polySubringDef_2 c := by
  rcases v with a | j
  · exact aux_mem_lem_1983 fun _ => rfl
  · exact aux_mem_lem_820 fun _ => rfl

private theorem aeval_mem_of_mvpoly_lem_12 (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (auxDef_9411 (d₀ := d₀) (d' := d') c) G ∈ polySubringDef_2 c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (aux_mem_lem_2740 c)

private theorem mem_of_poly_lem_2 {c : Bool} {q r : Polynomial (mvpolyDef_152 𝒞 d₀ d')}
    (hq : q ∈ polySubringDef_2 c) (hr : r ∈ polySubringDef_2 c) : q.comp r ∈ polySubringDef_2 c := by
  rw [polySubringDef_2, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem mvpoly_mem_of_poly_lem {c : Bool} {h : Polynomial (mvpolyDef_152 𝒞 d₀ d')}
    (hh : h ∈ polySubringDef_2 c) (k : Fin d') :
    polyDef_49 c h k ∈ MvPolynomial.supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t} := by
  have hm := aux_mem_lem_394 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [polySubringDef_2, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, h_step_16576⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (poly_lem_93 c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold polyDef_49 polyCoeffDef_13
  rw [← hq', ← Polynomial.map_modByMonic _ h_step_16576, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem aux_mem_lem_867 (g : ℕ) (c : Bool) (i : auxDef_29 𝒞 d') :
    ∀ t ∈ (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, aux_sym_8554 c t := by
  have key : aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact mvpoly_mem_of_poly_lem (mem_of_poly_lem_2 (aux_mem_lem_1729 c)
        (aux_mem_lem_349 c)) k
    · exact mvpoly_mem_of_poly_lem (aeval_mem_of_mvpoly_lem_12 c _) k
    · refine mvpoly_mem_of_poly_lem (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (aux_mem_lem_820 (t := fun k => auxDef_10446 c f k) fun _ => rfl)
          (Subring.pow_mem _ (aeval_mem_of_mvpoly_lem_12 c _) _))
        (Subring.pow_mem _
          (aux_mem_lem_820 (t := fun k => auxDef_10509 c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem aux_lem_13632 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) : ¬ aux_sym_4458 t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [aux_sym_8554, aux_sym_4458]

private theorem aux_lem_2134 {c c' : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) (hc : c' ≠ c) : ¬ aux_sym_8554 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [aux_sym_8554]; try exact fun h' => hc h'.symm)

private theorem aux_lem_9513 (c c' : Bool) :
    ¬ aux_sym_8554 c' (den c : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_8554, den]

private theorem aux_eq_lem_13088 {c : Bool} (E : mvpolyDef_152 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, aux_sym_8554 c t) :
    auxDef_2382 E = mvpoly_aux_3 (aux_sym_8554 c) (den c) E := by
  unfold auxDef_2382
  rw [eq_of_mvpoly_lem_269 _ _ E fun t ht => aux_lem_13632 (hE t ht)]
  cases c
  · refine eq_of_mvpoly_lem_269 _ _ _ fun t ht => ?_
    rcases aux_sym_1649 _ _ E t ht with h | rfl
    · exact aux_lem_2134 (hE t h) (by decide)
    · exact aux_lem_9513 _ _
  · rw [eq_of_mvpoly_lem_269 (aux_sym_8554 false) _ E fun t ht =>
      aux_lem_2134 (hE t ht) (by decide)]

end h_step_31043

def wittPolyPrimeDef_12 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polySumDef_4 c).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (aux_sym_1256.aux_sym_7932 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, auxDef_7641 g a b a₀ c P x (ρ σ)

section Shape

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

private theorem coeff_lem_2 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (mvpoly_ne_zero_lem_24 _) witt_mvpoly_lem_2
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def wittDef_18 {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) :
    aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S :=
  fun t => if aux_sym_107 c t then WittVector.teichmuller p l * x t else x t

private theorem aux_eq_lem_2088 {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem aux_eq_lem_6904 {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (t : AuxNs1303 𝒞 d₀ d') (ht : t ≠ den c) :
    wittDef_32 (wittDef_18 c l x) t = wittDef_32 x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [wittDef_32, wittDef_18, aux_sym_8554, aux_sym_107, aux_sym_4458]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [wittDef_32, wittDef_18, aux_sym_8554, aux_sym_107, den,
        aux_eq_lem_2088 hT]
    · cases c <;> cases c' <;> simp_all [wittDef_32, wittDef_18, aux_sym_8554, aux_sym_107, den]
  · cases c <;> simp [wittDef_32, wittDef_18, aux_sym_8554, aux_sym_107, aux_sym_4458, auxDef_3142]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : mvpolyDef_152 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem aux_eq_lem_1935 {v : Fin d' → AuxNs1303 𝒞 d₀ d'} (aux_sym_6589 : ∀ k, v k ≠ den c) :
    (polySumDef_26 fun k => X (v k)).map f₁ = (polySumDef_26 fun k => X (v k)).map f₂ := by
  simp only [polySumDef_26, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (aux_sym_6589 _)]

private theorem aux_eq_lem_2809 : (polyDef_29 c).map f₁ = (polyDef_29 c).map f₂ :=
  aux_eq_lem_1935 f₁ f₂ c hX fun k => by simp [auxDef_2507, den]

private theorem aux_eq_lem_1055 {v : Fin d₀ → AuxNs1303 𝒞 d₀ d'} (aux_sym_6589 : ∀ k, v k ≠ den c) :
    (polySumDef_10 c fun k => X (v k)).map f₁ = (polySumDef_10 c fun k => X (v k)).map f₂ := by
  simp only [polySumDef_10, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, aux_eq_lem_2809 f₁ f₂ c hX, hX _ (aux_sym_6589 _)]

private theorem aux_eq_lem_3180 : (polySumDef_16 c).map f₁ = (polySumDef_16 c).map f₂ := by
  simp only [polySumDef_16, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (auxDef_10853 c k) (by simp [auxDef_10853, den])]

private theorem aux_eq_lem_14911 : (polySumDef_4 c).map f₁ = (polySumDef_4 c).map f₂ := by
  simp only [polySumDef_4, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (auxDef_8348 c k) (by simp [auxDef_8348, den])]

private theorem poly_eq_lem_103 :
    (Polynomial.derivative (polySumDef_16 c)).map f₁ = (Polynomial.derivative (polySumDef_16 c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, aux_eq_lem_3180 f₁ f₂ c hX]

private theorem aux_eq_lem_10463 (f : 𝒞.Φ) :
    (polyDef_56 c f).map f₁ = (polyDef_56 c f).map f₂ :=
  aux_eq_lem_1935 f₁ f₂ c hX fun k => by simp [auxDef_10446, den]

private theorem aux_eq_lem_10063 (v : 𝒞.θ ⊕ 𝒞.η) :
    (auxDef_9411 c v).map f₁ = (auxDef_9411 c v).map f₂ := by
  rcases v with a | j
  · exact aux_eq_lem_1055 f₁ f₂ c hX fun k => by simp [auxDef_8474, den]
  · exact aux_eq_lem_1935 f₁ f₂ c hX fun k => by simp [auxDef_10725, den]

end Blocks

section auxDef_515

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aux_eq_lem_3319 (c : Bool) {l : S} (hl : IsUnit l)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (t : AuxNs1303 𝒞 d₀ d') (ht : t ≠ den c) :
    wittRingHomEvalDef (wittDef_18 c l x) (X t) = wittRingHomEvalDef x (X t) := by
  simp only [wittRingHomEvalDef, eval₂Hom_X']
  exact aux_eq_lem_6904 c hl x t ht

private theorem eq_of_witt_lem_10 (c : Bool) {l : S} (hl : IsUnit l)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) :
    wittEvalDef c (wittDef_18 c l x) ρ = wittEvalDef c x ρ := by
  funext v
  simp only [wittEvalDef]
  rw [aux_eq_lem_10063 _ _ c (aux_eq_lem_3319 c hl x)]

private theorem eq_of_witt_lem_22 [Algebra (aux_sym_1256.aux_sym_7932 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) :
    auxDef_7641 g a b a₀ c P (wittDef_18 c l x) ρ = auxDef_7641 g a b a₀ c P x ρ := by
  have hX := aux_eq_lem_3319 c hl x
  simp only [auxDef_7641, eq_of_witt_lem_10 c hl x ρ, poly_eq_lem_103 _ _ c hX,
    aux_eq_lem_2809 _ _ c hX, aux_eq_lem_10463 _ _ c hX]

end auxDef_515

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def auxDef_1566 (𝒞 : Cone) (d₀ d' p : ℕ) : aux_sym_384 (aux_sym_7386 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem aux_ne_lem_42 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [aux_sym_8554, den] at ht

private theorem coeff_eq_lem_14 {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (v : aux_sym_384 (aux_sym_7386 𝒞 d₀ d')) (aux_sym_6589 : aux_sym_107 c v.1.1) :
    (wittDef_18 c l x v.1.1).coeff v.1.2 = l ^ auxDef_1566 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [aux_sym_7386] at hj; omega
  simp only [wittDef_18, aux_sym_6589, ↓reduceIte, auxDef_1566]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [coeff_lem_2, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def polyCoeffFinsuppDef {S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (aux_sym_1256.aux_sym_7932 p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (auxDef_1566 𝒞 d₀ d' p) m

private theorem eval_eq_lem_70 {S : Type} [CommRing S] [CharP S p]
    [Algebra (aux_sym_1256.aux_sym_7932 p) S]
    (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'))
    (aux_sym_6589 : ∀ v ∈ R.vars, aux_sym_107 c v.1.1) (l : S) :
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_18 c l x) R = (polyCoeffFinsuppDef x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [polyCoeffFinsuppDef, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, aux_sym_107 c v.1.1 := fun v hvm =>
    aux_sym_6589 v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ auxDef_1566 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [coeff_eq_lem_14 c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ auxDef_1566 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (auxDef_1566 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem coeff_lem_66 {S : Type} [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S]
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')) (n : ℕ) :
    (polyCoeffFinsuppDef x R).coeff n =
      ev (aux_sym_1256.aux_sym_7932 p) _ x (weightedHomogeneousComponent (auxDef_1566 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, polyCoeffFinsuppDef, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (auxDef_1566 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem finsupp_eq_lem_60 (m : aux_sym_87 (aux_sym_7386 𝒞 d₀ d')) :
    aux_sym_377 p (1 : AuxNs1303 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (auxDef_1566 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, aux_sym_3308, auxDef_1566, aux_sym_7386, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem eq_zero_of_prime_coeff_lem {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (aux_sym_1256.aux_sym_7932 p) S] (g : ℕ) (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have aux_sym_6589 := aux_mem_lem_867 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, aux_sym_8554 c t → x t = wittDef_32 x t * x (den c) := by
    intro t ht
    have aux_sym_1515 : wittDef_32 x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ aux_sym_8554 true t := aux_lem_2134 ht (by decide)
        simp [wittDef_32, h1, ht]
      · simp [wittDef_32, ht]
    rw [aux_sym_1515, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [aux_eq_lem_13088 _ aux_sym_6589, aeval_of_mvpoly_lem_18 _ _ _ x (wittDef_32 x) aux_sym_6589 hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem exists_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth} {R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')}
    (hR : wittPolyPrimeDef_12 p g a b a' a₀ c P R) (aux_sym_6589 : ∀ v ∈ R.vars, aux_sym_107 c v.1.1) :
    ∃ R', wittPolyPrimeDef_19 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (auxDef_1566 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [submoduleDef_45, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (auxDef_1566 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, finsupp_eq_lem_60, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply aux_sym_6589
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ aux_sym_446 hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective
    have aux_sym_8683 := eq_zero_of_prime_coeff_lem g c x aux_sym_446 hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, auxDef_7641 g a b a₀ c P x (ρ σ) with hT
    have aux_sym_1515 : ∀ l : S, l ≠ 0 → (polyCoeffFinsuppDef x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := aux_eq_lem_3319 c hlu x
      have hden : (wittDef_18 c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : aux_sym_107 c (den c : AuxNs1303 𝒞 d₀ d') := by cases c <;> simp [aux_sym_107, den]
        simp [wittDef_18, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← eval_eq_lem_70 c x R aux_sym_6589 l, hR S (wittDef_18 c l x) ρ ?_ ?_ ?_]
      · simp only [eq_of_witt_lem_22 g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← aux_sym_8683 i]
        simp only [wittRingHomEvalDef]
        exact eval₂Hom_congr' rfl (fun t ht _ => aux_eq_lem_6904 c hlu x t
          (aux_ne_lem_42 (aux_mem_lem_867 g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [aux_eq_lem_14911 _ _ c hX, hsplit]
    have hQ : polyCoeffFinsuppDef x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, aux_sym_1515 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← coeff_lem_66, hc]
    simp

end aux_sym_5167.aux_sym_6953
