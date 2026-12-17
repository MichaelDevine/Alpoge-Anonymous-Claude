module
public import Proofs.NumberField.NumberFieldPolySubmodule2
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq27
public import Proofs.NumberField.NumberFieldPolyRingHom6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

section AuxNs5246

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev AuxStruct7 (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def mvpolySumDef_26 (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def mvpolyDef_195 (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : AuxStruct7 n) : MvPolynomial α R :=
  mvpolySumDef_26 (la 1) ^ (p.1.1 : ℕ) * mvpolySumDef_26 (la 2) ^ (p.1.2 : ℕ) * mvpolySumDef_26 (la 0) ^ (n - p.1.1 - p.1.2)

private def mvpolyPolyFinsetDef_25 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * mvpolySumDef_26 (la 1) ^ i * mvpolySumDef_26 (la 2) ^ j * mvpolySumDef_26 (la 0) ^ (d - i - j)

private def polySumDef_8 {n : ℕ} (f : AuxStruct7 n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem mvpoly_lem_104 (l : α → Fin (c + 1)) :
    (mvpolySumDef_26 l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem mvpoly_lem_30 (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : AuxStruct7 n) :
    (mvpolyDef_195 la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((mvpoly_lem_104 (R := R) (la 1)).pow p.1.1).mul
    ((mvpoly_lem_104 (la 2)).pow p.1.2)).mul ((mvpoly_lem_104 (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem of_poly_lem_144 (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (mvpolyPolyFinsetDef_25 la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((mvpoly_lem_104 (R := R) (la 1)).pow i)).mul ((mvpoly_lem_104 (la 2)).pow j)).mul
        ((mvpoly_lem_104 (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem aux_lt_lem_1238 {n : ℕ} (f : AuxStruct7 n → R) : (polySumDef_8 f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem aux_lem_23281 {n : ℕ} (f : AuxStruct7 n → R) : AuxNs5989 n (polySumDef_8 f) :=
  AuxNs5989.aux_sym_39 _ fun p _ => ((of_poly_lem_21 (natDegree_C_mul_X_pow_le _ _)).mul (poly_lem_158.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem poly_lem_21 (n : ℕ) : AuxNs5989 n (Y ^ n : R[X][Y]) :=
  ((poly_lem_158 (R := R)).pow n).mono (by simp)

private theorem eq_of_ring_hom_lem_107 {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : AuxStruct7 n → R) :
    (polySumDef_8 f).map (mapRingHom φ) = polySumDef_8 (φ ∘ f) := by
  simp [polySumDef_8, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem mvpoly_aeval_eq_of_ring_hom_lem_12 (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((mvpolySumDef_26 l : MvPolynomial α R).map φ) = sumDef_201 e l := by
  simp [mvpolySumDef_26, sumDef_201]

private theorem mvpoly_aeval_of_ring_hom_lem_2 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : AuxStruct7 n) :
    MvPolynomial.aeval e ((mvpolyDef_195 la n p : MvPolynomial α R).map φ) =
      auxDef_11738 e la 1 ^ (p.1.1 : ℕ) * auxDef_11738 e la 2 ^ (p.1.2 : ℕ) * auxDef_11738 e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [mvpolyDef_195, mvpoly_aeval_eq_of_ring_hom_lem_12, auxDef_11738]

private theorem mvpoly_aeval_of_poly_lem_2 (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((mvpolyPolyFinsetDef_25 la d q).map φ) =
      aux_decl_932 d (q.map (mapRingHom φ)) (auxDef_11738 e la 0) (auxDef_11738 e la 1) (auxDef_11738 e la 2) := by
  simp [mvpolyPolyFinsetDef_25, aux_decl_932, mvpoly_aeval_eq_of_ring_hom_lem_12, auxDef_11738, Polynomial.coeff_map]

private theorem submodule_mem_of_coeff_lem {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    aux_decl_932 n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : AuxStruct7 n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem sum_lem_264 {n : ℕ} (f : AuxStruct7 n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (auxDef_2065 s) (auxDef_13601 s) (polySumDef_8 f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [polySumDef_8, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, auxDef_2065,
    auxDef_13601, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem aux_eq_lem_16293 {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end AuxNs5246

variable {g d : ℕ} {Ω : Type} {X : Ω → aux_sym_2482 g d} {J : Ω → ℝ} {e : ∀ o, Fin (aux_sym_8316 g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)}

theorem poly_exists_lem_11 (hg : 2 ≤ g) (he : ∀ o, (X o).AuxStruct (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AuxNs6201 (e o) la G) :
    ∃ G : (AuxNs2579 (fun o => (X o).F) J)[X][Y], G.Monic ∧ AuxNs5989 (8 * g - 8) G ∧
      ∀ o, (X o).AuxNs6201 (e o) la (G.map (mapRingHom (AuxNs2579.aux_sym_42 o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, auxDef_11738 (e o) la 0 ≠ 0 := fun o => (hG₀ o).aux_sym_356.1
  have aux_sym_1276 : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).poly_eq_lem_2 hg
  have h_step_25190 : ∀ o, AuxNs5989 n (G₀ o) := fun o => hn ▸ (hG₀ o).aux_sym_7283 hg
  have hΨ : (-(mvpolySumDef_26 (R := AuxNs2579 (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((mvpoly_lem_104 (R := AuxNs2579 (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := AuxNs2579.aeval_sum_exists_of_mvpoly_lem e (fun o => hn ▸ (he o).fld_1590)
    (fun p : AuxStruct7 n => mvpolyDef_195 la n p) _ (fun p => mvpoly_lem_30 la p) hΨ (fun o => by
      have hP := (hG₀ o).aux_lem_11925
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← aux_sym_1276 o, hP.monic.coeff_natDegree, sub_self]
      have heq : aux_decl_932 n (G₀ o - Y ^ n) (auxDef_11738 (e o) la 0) (auxDef_11738 (e o) la 1) (auxDef_11738 (e o) la 2) =
          -(auxDef_11738 (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [auxDef_2065, auxDef_13601] at h0
        rw [((h_step_25190 o).aux_sym_60 (poly_lem_21 n)).aux_lem_15212 (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have aux_sym_6589 : MvPolynomial.aeval (e o) ((-(mvpolySumDef_26 (R := AuxNs2579 (fun o => (X o).F) J) (la 2) ^ n)).map (AuxNs2579.aux_sym_42 o)) =
          -(auxDef_11738 (e o) la 2 ^ n) := by
        simp [mvpoly_aeval_eq_of_ring_hom_lem_12, auxDef_11738]
      simp only [mvpoly_aeval_of_ring_hom_lem_2]
      rw [aux_sym_6589, ← heq]
      exact submodule_mem_of_coeff_lem _ hq _)
  refine ⟨Y ^ n + polySumDef_8 c, monic_X_pow_add (aux_lt_lem_1238 c), (poly_lem_21 n).add (aux_lem_23281 c), fun o => ?_⟩
  have hP := (hG₀ o).aux_lem_11925
  have aux_sym_5060 : (Y ^ n + polySumDef_8 c).map (mapRingHom (AuxNs2579.aux_sym_42 o)) =
      Y ^ n + polySumDef_8 fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, eq_of_ring_hom_lem_107]
    rfl
  rw [aux_sym_5060]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.eq_zero_of_poly_lem_7 ?_ ?_
  · have aux_sym_8036 := hP.monic.ne_zero
    have aux_sym_8921 : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree aux_sym_8036, aux_sym_1276 o, degree_X_pow]) aux_sym_8036
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree aux_sym_8036, aux_sym_1276 o] at this
    rw [aux_sym_1276 o, show Y ^ n + polySumDef_8 (fun p => (c p).1 o) - G₀ o =
      polySumDef_8 (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (aux_lt_lem_1238 _) aux_sym_8921)
  · have key := sum_lem_264 (fun p => (c p).1 o) _ (hs0 o)
    have aux_sym_8282 := hc o
    simp only [map_neg, map_pow, mvpoly_aeval_eq_of_ring_hom_lem_12, mvpoly_aeval_of_ring_hom_lem_2] at aux_sym_8282
    rw [← aux_sym_8282] at key
    have h1 : auxDef_11738 (e o) la 0 ^ n * aevalAeval (auxDef_2065 (auxDef_11738 (e o) la)) (auxDef_13601 (auxDef_11738 (e o) la))
        (Y ^ n + polySumDef_8 fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, auxDef_13601, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [auxDef_11738]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem aux_mem_lem_1774 (hg : 2 ≤ g) (he : ∀ o, (X o).AuxStruct (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AuxNs6201 (e o) la G) (a : Fin (aux_sym_8316 g d)) :
    (fun o => e o a / auxDef_11738 (e o) la 0) ∈ AuxNs1696 (fun o => (X o).F) J
      (fun o => auxDef_2065 (auxDef_11738 (e o) la)) fun o => auxDef_13601 (auxDef_11738 (e o) la) := by
  classical
  obtain ⟨G, -, h_step_6257, hG⟩ := poly_exists_lem_11 hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at h_step_6257
  have hs0 : ∀ o, auxDef_11738 (e o) la 0 ≠ 0 := fun o => (hG o).aux_sym_356.1
  have aux_sym_1515 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * mvpolyPolyFinsetDef_25 la (n - 1) (derivative G)).map
      (AuxNs2579.aux_sym_42 o)) = auxDef_11738 (e o) la 0 ^ n * (e o a / auxDef_11738 (e o) la 0 *
        aevalAeval (auxDef_2065 (auxDef_11738 (e o) la)) (auxDef_13601 (auxDef_11738 (e o) la))
          (derivative (G.map (mapRingHom (AuxNs2579.aux_sym_42 o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [mvpoly_aeval_of_poly_lem_2, ← derivative_map,
      ((h_step_6257.map _).aux_lem_224).aux_lem_15212 (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact aux_eq_lem_16293 (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * mvpolyPolyFinsetDef_25 la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (of_poly_lem_144 la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := AuxNs2579.aeval_sum_exists_of_mvpoly_lem e (fun o => hn ▸ (he o).fld_1590)
    (fun p : AuxStruct7 n => mvpolyDef_195 la n p) _ (fun p => mvpoly_lem_30 la p) hΨ (fun o => by
      obtain ⟨A, aux_sym_1012, h_step_31185, hA⟩ := (hG o).aux_lem_4793 hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at aux_sym_1012 h_step_31185
      rw [aux_sym_1515, hA]
      simp only [auxDef_2065, auxDef_13601]
      rw [← h_step_31185.aux_lem_15212 (hs0 o)]
      simpa only [mvpoly_aeval_of_ring_hom_lem_2, auxDef_11738] using
        submodule_mem_of_coeff_lem A (coeff_eq_zero_of_degree_lt aux_sym_1012) (auxDef_11738 (e o) la))
  refine ⟨polySumDef_8 c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [aux_eq_lem_9822, ← derivative_map]
    exact (hG o).aux_sym_356.2.1
  · rw [aux_eq_lem_9822, aux_eq_lem_9822, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← aux_sym_1515, hc o, eq_of_ring_hom_lem_107, sum_lem_264 _ _ (hs0 o)]
    simp only [mvpoly_aeval_of_ring_hom_lem_2]
    rfl

theorem aux_mem_lem_2588 (hg : 2 ≤ g) (he : ∀ o, (X o).AuxStruct (J o) (e o))
    (h : ∀ o, ∃ G, (X o).AuxNs6201 (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c' + 1)) :
    (fun o => auxDef_2065 (auxDef_11738 (e o) la')) ∈ AuxNs1696 (fun o => (X o).F) J
        (fun o => auxDef_2065 (auxDef_11738 (e o) la)) (fun o => auxDef_13601 (auxDef_11738 (e o) la)) ∧
      (fun o => auxDef_13601 (auxDef_11738 (e o) la')) ∈ AuxNs1696 (fun o => (X o).F) J
        (fun o => auxDef_2065 (auxDef_11738 (e o) la)) fun o => auxDef_13601 (auxDef_11738 (e o) la) := by
  have hs0 : ∀ o, auxDef_11738 (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.aux_sym_356.1
  have hw : ∀ k, (fun o => auxDef_11738 (e o) la' k / auxDef_11738 (e o) la 0) ∈ AuxNs1696
      (fun o => (X o).F) J (fun o => auxDef_2065 (auxDef_11738 (e o) la)) (fun o => auxDef_13601 (auxDef_11738 (e o) la)) := by
    intro k
    have : (fun o => auxDef_11738 (e o) la' k / auxDef_11738 (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / auxDef_11738 (e o) la 0 := by
      funext o
      simp [auxDef_11738, sumDef_201, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (aux_mem_lem_1774 hg he h a)
  have hq : ∀ k k', (fun o => auxDef_11738 (e o) la' k / auxDef_11738 (e o) la' k') =
      fun o => auxDef_11738 (e o) la' k / auxDef_11738 (e o) la 0 / (auxDef_11738 (e o) la' k' / auxDef_11738 (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [auxDef_2065, hq] using AuxNs1696.aux_lem_535 (hw 1) (hw 0),
    by simpa only [auxDef_13601, hq] using AuxNs1696.aux_lem_535 (hw 2) (hw 0)⟩

end aux_sym_5167.aux_sym_3096
