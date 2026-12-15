module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

section h_step_hyp_15674

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem witt_subspace_eq_zero_of_supp_lem_2 (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    mvpolyPolyDef_1424 T m = 0 := by
  unfold mvpolyPolyDef_1424
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_456 (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E = E := by
  have hz : ∀ m ∈ E.support, mvpolyPolyDef_1424 T m = 0 := fun m hm =>
    witt_subspace_eq_zero_of_supp_lem_2 T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (mvpolyPolyDef_1424 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem witt_subspace_mem_of_mvpoly_poly_lem_14 (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94 at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem supp_eq_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) =
      x n ^ (E.support.sup (mvpolyPolyDef_1424 T)) * eval₂ (Int.castRingHom R) y E := by
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : mvpolyPolyDef_1424 T m ≤ E.support.sup (mvpolyPolyDef_1424 T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have mvpoly_poly_tot_deg_le_lem_206 : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ mvpolyPolyDef_1424 T m := by
    rw [Finsupp.prod, mvpolyPolyDef_1424, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), mvpoly_poly_tot_deg_le_lem_206]
  have deriv_coeff_nat_deg_le_lem_6 : x n ^ (E.support.sup (mvpolyPolyDef_1424 T)) = x n ^ mvpolyPolyDef_1424 T m *
      x n ^ (E.support.sup (mvpolyPolyDef_1424 T) - mvpolyPolyDef_1424 T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [deriv_coeff_nat_deg_le_lem_6]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end h_step_hyp_15674

section h_step_hyp_35204

open Polynomial in
private def mvpolyPolySuppDef_84 (c : Bool) :
    MvPolynomial.supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t} →+* mvpolyPolyDef_678 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t}).val.toRingHom

private def polyDef_134 (c : Bool) : Subring (Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) :=
  Polynomial.liftsRing (mvpolyPolySuppDef_84 c)

private theorem poly_mem_lem_42 {c : Bool} {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 c t) :
    Polynomial.C (X t) ∈ polyDef_134 c := by
  rw [polyDef_134, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (mvpolyPolySuppDef_84 c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem poly_mem_lem_24 (c : Bool) :
    (Polynomial.X : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) ∈ polyDef_134 c := by
  rw [polyDef_134, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem witt_subspace_mem_lem_178 {c : Bool} {t : Fin d' → SharpForm 𝒞 d₀ d'}
    (h : ∀ k, absDef_458 c (t k)) : polySumDef_16 (fun k => X (t k)) ∈ polyDef_134 c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (poly_mem_lem_42 (h k)) (Subring.pow_mem _ (poly_mem_lem_24 c) _)

private theorem witt_subspace_prop_lem_126 (c : Bool) :
    polyDef_12 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polyDef_134 c :=
  witt_subspace_mem_lem_178 fun _ => rfl

private theorem witt_subspace_mem_lem_474 {c : Bool} {t : Fin d₀ → SharpForm 𝒞 d₀ d'}
    (h : ∀ k, absDef_458 c (t k)) : polySumDef_4 c (fun k => X (t k)) ∈ polyDef_134 c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (poly_mem_lem_42 (h k))
    (Subring.pow_mem _ (witt_subspace_prop_lem_126 c) _)

private theorem witt_subspace_prop_lem_642 (c : Bool) :
    polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polyDef_134 c :=
  Subring.add_mem _ (Subring.pow_mem _ (poly_mem_lem_24 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (poly_mem_lem_42 rfl) (Subring.pow_mem _ (poly_mem_lem_24 c) _))

private theorem witt_subspace_prop_lem_146 (c : Bool) :
    polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ polyDef_134 c :=
  Subring.add_mem _ (Subring.pow_mem _ (poly_mem_lem_24 c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (poly_mem_lem_42 rfl) (Subring.pow_mem _ (poly_mem_lem_24 c) _))

private theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem witt_subspace_prop_lem_1014 (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    mvpolyPolyDef_974 (d₀ := d₀) (d' := d') c v ∈ polyDef_134 c := by
  rcases v with a | j
  · exact witt_subspace_mem_lem_474 fun _ => rfl
  · exact witt_subspace_mem_lem_178 fun _ => rfl

private theorem witt_subspace_prop_of_mvpoly_poly_lem_50 (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (mvpolyPolyDef_974 (d₀ := d₀) (d' := d') c) G ∈ polyDef_134 c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (witt_subspace_prop_lem_1014 c)

private theorem witt_subspace_mem_of_poly_lem {c : Bool} {q r : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')}
    (hq : q ∈ polyDef_134 c) (hr : r ∈ polyDef_134 c) : q.comp r ∈ polyDef_134 c := by
  rw [polyDef_134, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem mvpoly_poly_supp_mem_lem_80 {c : Bool} {h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')}
    (hh : h ∈ polyDef_134 c) (k : Fin d') :
    polyDef_26 c h k ∈ MvPolynomial.supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t} := by
  have hm := witt_subspace_prop_lem_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [polyDef_134, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, h_step_hyp_18768⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (witt_subspace_prop_lem_532 c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold polyDef_26 matrixCoeffDef_8
  rw [← hq', ← Polynomial.map_modByMonic _ h_step_hyp_18768, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem witt_subspace_mem_lem_196 (g : ℕ) (c : Bool) (i : wittSubspaceDef_6 𝒞 d') :
    ∀ t ∈ (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, absDef_458 c t := by
  have key : absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact mvpoly_poly_supp_mem_lem_80 (witt_subspace_mem_of_poly_lem (witt_subspace_prop_lem_642 c)
        (witt_subspace_prop_lem_126 c)) k
    · exact mvpoly_poly_supp_mem_lem_80 (witt_subspace_prop_of_mvpoly_poly_lem_50 c _) k
    · refine mvpoly_poly_supp_mem_lem_80 (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (witt_subspace_mem_lem_178 (t := fun k => wittSubspaceDef_792 c f k) fun _ => rfl)
          (Subring.pow_mem _ (witt_subspace_prop_of_mvpoly_poly_lem_50 c _) _))
        (Subring.pow_mem _
          (witt_subspace_mem_lem_178 (t := fun k => wittSubspaceDef_796 c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem witt_subspace_not_lem_12 {c : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) : ¬ absDef_244 t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [absDef_458, absDef_244]

private theorem combinatorics_graph_not_lem_4 {c c' : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) (hc : c' ≠ c) : ¬ absDef_458 c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [absDef_458]; try exact fun h' => hc h'.symm)

private theorem witt_subspace_not_lem_4 (c c' : Bool) :
    ¬ absDef_458 c' (den c : SharpForm 𝒞 d₀ d') := by
  simp [absDef_458, den]

private theorem witt_subspace_eq_lem_2794 {c : Bool} (E : mvpolyPolyDef_678 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, absDef_458 c t) :
    wittSubspaceDef_208 E = combinatorics_graph_prop_of_mvpoly_poly_lem_94 (absDef_458 c) (den c) E := by
  unfold wittSubspaceDef_208
  rw [witt_subspace_eq_of_mvpoly_poly_lem_456 _ _ E fun t ht => witt_subspace_not_lem_12 (hE t ht)]
  cases c
  · refine witt_subspace_eq_of_mvpoly_poly_lem_456 _ _ _ fun t ht => ?_
    rcases witt_subspace_mem_of_mvpoly_poly_lem_14 _ _ E t ht with h | rfl
    · exact combinatorics_graph_not_lem_4 (hE t h) (by decide)
    · exact witt_subspace_not_lem_4 _ _
  · rw [witt_subspace_eq_of_mvpoly_poly_lem_456 (absDef_458 false) _ E fun t ht =>
      combinatorics_graph_not_lem_4 (hE t ht) (by decide)]

end h_step_hyp_35204

def IsPrimePropPred24 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polySumDef c).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, coreArithmeticDef_1616 g a b a₀ c P x (ρ σ)

section Shape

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

private theorem coeff_eq_lem_14 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (witt_mvpoly_poly_ne_zero_lem_4 _) witt_mvpoly_poly_eq_lem
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def wittSubspaceDef_708 {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) :
    ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S :=
  fun t => if absDef_4 c t then WittVector.teichmuller p l * x t else x t

private theorem witt_subspace_eq_lem_388 {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem witt_subspace_eq_lem_1470 {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (t : SharpForm 𝒞 d₀ d') (ht : t ≠ den c) :
    wittDef_106 (wittSubspaceDef_708 c l x) t = wittDef_106 x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [wittDef_106, wittSubspaceDef_708, absDef_458, absDef_4, absDef_244]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [wittDef_106, wittSubspaceDef_708, absDef_458, absDef_4, den,
        witt_subspace_eq_lem_388 hT]
    · cases c <;> cases c' <;> simp_all [wittDef_106, wittSubspaceDef_708, absDef_458, absDef_4, den]
  · cases c <;> simp [wittDef_106, wittSubspaceDef_708, absDef_458, absDef_4, absDef_244, wittSubspaceDef_268]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : mvpolyPolyDef_678 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem witt_subspace_eq_lem_362 {v : Fin d' → SharpForm 𝒞 d₀ d'} (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ den c) :
    (polySumDef_16 fun k => X (v k)).map f₁ = (polySumDef_16 fun k => X (v k)).map f₂ := by
  simp only [polySumDef_16, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (core_arithmetic_eq_lem_15176 _)]

private theorem witt_subspace_ne_lem_4 : (polyDef_12 c).map f₁ = (polyDef_12 c).map f₂ :=
  witt_subspace_eq_lem_362 f₁ f₂ c hX fun k => by simp [wittSubspaceDef_216, den]

private theorem witt_subspace_eq_lem_190 {v : Fin d₀ → SharpForm 𝒞 d₀ d'} (core_arithmetic_eq_lem_15176 : ∀ k, v k ≠ den c) :
    (polySumDef_4 c fun k => X (v k)).map f₁ = (polySumDef_4 c fun k => X (v k)).map f₂ := by
  simp only [polySumDef_4, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, witt_subspace_ne_lem_4 f₁ f₂ c hX, hX _ (core_arithmetic_eq_lem_15176 _)]

private theorem poly_eq_lem_62 : (polySumDef_8 c).map f₁ = (polySumDef_8 c).map f₂ := by
  simp only [polySumDef_8, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (coeffFinrankDef c k) (by simp [coeffFinrankDef, den])]

private theorem poly_deriv_eq_lem_114 : (polySumDef c).map f₁ = (polySumDef c).map f₂ := by
  simp only [polySumDef, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (wittSubspaceDef_634 c k) (by simp [wittSubspaceDef_634, den])]

private theorem poly_deriv_eq_lem_56 :
    (Polynomial.derivative (polySumDef_8 c)).map f₁ = (Polynomial.derivative (polySumDef_8 c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, poly_eq_lem_62 f₁ f₂ c hX]

private theorem witt_subspace_eq_lem_2246 (f : 𝒞.Φ) :
    (polyDef_36 c f).map f₁ = (polyDef_36 c f).map f₂ :=
  witt_subspace_eq_lem_362 f₁ f₂ c hX fun k => by simp [wittSubspaceDef_792, den]

private theorem witt_subspace_eq_lem_2156 (v : 𝒞.θ ⊕ 𝒞.η) :
    (mvpolyPolyDef_974 c v).map f₁ = (mvpolyPolyDef_974 c v).map f₂ := by
  rcases v with a | j
  · exact witt_subspace_eq_lem_190 f₁ f₂ c hX fun k => by simp [wittSubspaceDef_644, den]
  · exact witt_subspace_eq_lem_362 f₁ f₂ c hX fun k => by simp [wittSubspaceDef_802, den]

end Blocks

section convexMeasureDef_66

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_eq_lem_666 (c : Bool) {l : S} (hl : IsUnit l)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (t : SharpForm 𝒞 d₀ d') (ht : t ≠ den c) :
    wittDef_36 (wittSubspaceDef_708 c l x) (X t) = wittDef_36 x (X t) := by
  simp only [wittDef_36, eval₂Hom_X']
  exact witt_subspace_eq_lem_1470 c hl x t ht

private theorem witt_subspace_eq_of_witt_lem_20 (c : Bool) {l : S} (hl : IsUnit l)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) :
    wittDef_32 c (wittSubspaceDef_708 c l x) ρ = wittDef_32 c x ρ := by
  funext v
  simp only [wittDef_32]
  rw [witt_subspace_eq_lem_2156 _ _ c (witt_subspace_eq_lem_666 c hl x)]

private theorem witt_subspace_eq_of_witt_lem_66 [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) :
    coreArithmeticDef_1616 g a b a₀ c P (wittSubspaceDef_708 c l x) ρ = coreArithmeticDef_1616 g a b a₀ c P x ρ := by
  have hX := witt_subspace_eq_lem_666 c hl x
  simp only [coreArithmeticDef_1616, witt_subspace_eq_of_witt_lem_20 c hl x ρ, poly_deriv_eq_lem_56 _ _ c hX,
    witt_subspace_ne_lem_4 _ _ c hX, witt_subspace_eq_lem_2246 _ _ c hX]

end convexMeasureDef_66

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def wittSubspaceDef_150 (𝒞 : Cone) (d₀ d' p : ℕ) : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem witt_subspace_ne_lem_8 {c : Bool} {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [absDef_458, den] at ht

private theorem coeff_eq_lem_78 {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (v : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d')) (core_arithmetic_eq_lem_15176 : absDef_4 c v.1.1) :
    (wittSubspaceDef_708 c l x v.1.1).coeff v.1.2 = l ^ wittSubspaceDef_150 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [primeDef_182] at hj; omega
  simp only [wittSubspaceDef_708, core_arithmetic_eq_lem_15176, ↓reduceIte, wittSubspaceDef_150]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [coeff_eq_lem_14, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def polyDef_90 {S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (wittSubspaceDef_150 𝒞 d₀ d' p) m

private theorem witt_subspace_eq_lem_1720 {S : Type} [CommRing S] [CharP S p]
    [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
    (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'))
    (core_arithmetic_eq_lem_15176 : ∀ v ∈ R.vars, absDef_4 c v.1.1) (l : S) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittSubspaceDef_708 c l x) R = (polyDef_90 x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [polyDef_90, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, absDef_4 c v.1.1 := fun v hvm =>
    core_arithmetic_eq_lem_15176 v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ wittSubspaceDef_150 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [coeff_eq_lem_78 c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ wittSubspaceDef_150 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (wittSubspaceDef_150 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem coeff_eq_lem_838 {S : Type} [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')) (n : ℕ) :
    (polyDef_90 x R).coeff n =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (weightedHomogeneousComponent (wittSubspaceDef_150 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, polyDef_90, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (wittSubspaceDef_150 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem witt_subspace_eq_lem_1262 (m : CombinatoricsGraphNs4 (primeDef_182 𝒞 d₀ d')) :
    deg_ne_lem p (1 : SharpForm 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (wittSubspaceDef_150 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, val_iff_lem_160, wittSubspaceDef_150, primeDef_182, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem witt_subspace_prop_of_prime_lem_48 {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (g : ℕ) (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, wittDef_36 x (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have core_arithmetic_eq_lem_15176 := witt_subspace_mem_lem_196 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, absDef_458 c t → x t = wittDef_106 x t * x (den c) := by
    intro t ht
    have zmodDef_48 : wittDef_106 x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ absDef_458 true t := combinatorics_graph_not_lem_4 ht (by decide)
        simp [wittDef_106, h1, ht]
      · simp [wittDef_106, ht]
    rw [zmodDef_48, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [witt_subspace_eq_lem_2794 _ core_arithmetic_eq_lem_15176, supp_eq_of_mvpoly_poly_lem_2 _ _ _ x (wittDef_106 x) core_arithmetic_eq_lem_15176 hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem witt_subspace_exists_of_prime_lem_12 {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth} {R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')}
    (hR : IsPrimePropPred24 p g a b a' a₀ c P R) (core_arithmetic_eq_lem_15176 : ∀ v ∈ R.vars, absDef_4 c v.1.1) :
    ∃ R', IsPrimePropPred34 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (wittSubspaceDef_150 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (wittSubspaceDef_150 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, witt_subspace_eq_lem_1262, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply core_arithmetic_eq_lem_15176
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ polynomial_rings_eq_lem_148 hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective
    have log_height_finrank_le_lem_62 := witt_subspace_prop_of_prime_lem_48 g c x polynomial_rings_eq_lem_148 hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, coreArithmeticDef_1616 g a b a₀ c P x (ρ σ) with hT
    have zmodDef_48 : ∀ l : S, l ≠ 0 → (polyDef_90 x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := witt_subspace_eq_lem_666 c hlu x
      have hden : (wittSubspaceDef_708 c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : absDef_4 c (den c : SharpForm 𝒞 d₀ d') := by cases c <;> simp [absDef_4, den]
        simp [wittSubspaceDef_708, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← witt_subspace_eq_lem_1720 c x R core_arithmetic_eq_lem_15176 l, hR S (wittSubspaceDef_708 c l x) ρ ?_ ?_ ?_]
      · simp only [witt_subspace_eq_of_witt_lem_66 g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← log_height_finrank_le_lem_62 i]
        simp only [wittDef_36]
        exact eval₂Hom_congr' rfl (fun t ht _ => witt_subspace_eq_lem_1470 c hlu x t
          (witt_subspace_ne_lem_8 (witt_subspace_mem_lem_196 g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [poly_deriv_eq_lem_114 _ _ c hX, hsplit]
    have hQ : polyDef_90 x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, zmodDef_48 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← coeff_eq_lem_838, hc]
    simp

end Arithmetic2.AbelianHeights
