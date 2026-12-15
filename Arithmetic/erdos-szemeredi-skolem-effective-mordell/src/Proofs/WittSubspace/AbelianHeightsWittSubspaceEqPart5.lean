module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

section h_step_hyp_4684

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_456 (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E = E := by
  have h0 : ∀ m ∈ E.support, mvpolyPolyDef_1424 T m = 0 := by
    intro m hm
    simp only [mvpolyPolyDef_1424, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (mvpolyPolyDef_1424 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem supp_eq_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) = (u : R) ^ (E.support.sup (mvpolyPolyDef_1424 T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_94
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : mvpolyPolyDef_1424 T m ≤ E.support.sup (mvpolyPolyDef_1424 T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ mvpolyPolyDef_1424 T m := by
    simp only [mvpolyPolyDef_1424, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ mvpolyPolyDef_1424 T m * (↑u⁻¹ : R) ^ mvpolyPolyDef_1424 T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end h_step_hyp_4684

section h_step_hyp_26134

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem witt_subspace_eq_lem_2072 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : matrixCoeffDef_8 (c.map f) d (h.map f) i = f (matrixCoeffDef_8 c d h i) := by
  simp [matrixCoeffDef_8, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem combinatorics_graph_eq_of_poly_lem_6 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    detDef_34 (c.map f) d (h.map f) = f (detDef_34 c d h) := by
  rw [detDef_34, detDef_34, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [matrixDef_448, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, witt_subspace_eq_lem_2072 f hc]

private theorem witt_subspace_lt_of_nat_deg_lem [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem witt_subspace_prop_of_nat_deg_sum_lem [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, matrixCoeffDef_8 c d h i * r ^ (i : ℕ) := by
  have core_arithmetic_exists_lem_828 := witt_subspace_lt_of_nat_deg_lem hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have IsPolyCoeffNatDegLePred6 : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' IsPolyCoeffNatDegLePred6, Finset.sum_range]
  rfl

private theorem witt_subspace_prop_of_nat_deg_lem [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (detDef_34 c d h)) : IsUnit (h.eval r) := by
  have core_arithmetic_exists_lem_828 := witt_subspace_lt_of_nat_deg_lem hc hd hr
  let M := matrixDef_448 c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have core_arithmetic_eq_lem_15176 : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => witt_subspace_prop_of_nat_deg_sum_lem hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [core_arithmetic_eq_lem_15176, Finset.sum_eq_single ⟨0, core_arithmetic_exists_lem_828⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem witt_subspace_eq_zero_of_nat_deg_lem [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, matrixCoeffDef_8 c d h i = 0) : h.eval r = 0 := by
  rw [witt_subspace_prop_of_nat_deg_sum_lem hc hd hr]
  simp [h0]

end h_step_hyp_26134

section PolynomialRingsNs2322

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def wittSubspaceDef_832 : mvpolyPolyDef_678 𝒞 d₀ d' →+* mvpolyPolyDef_678 𝒞 d₀ d' :=
  (aeval fun t : SharpForm 𝒞 d₀ d' =>
    if absDef_458 true t then (X t : mvpolyPolyDef_678 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem witt_subspace_eq_lem_1784 (t : SharpForm 𝒞 d₀ d') :
    wittSubspaceDef_832 (X t) = if absDef_458 true t then (X t : mvpolyPolyDef_678 𝒞 d₀ d') else 0 := by
  simp [wittSubspaceDef_832]

private theorem supp_mem_lem_36 {E : mvpolyPolyDef_678 𝒞 d₀ d'} (hE : wittSubspaceDef_832 E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, absDef_458 true i := by
  have hmem : E ∈ supported ℤ {t : SharpForm 𝒞 d₀ d' | absDef_458 true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : wittSubspaceDef_832 E ∈ (aeval fun t : SharpForm 𝒞 d₀ d' =>
        if absDef_458 true t then (X t : mvpolyPolyDef_678 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem witt_subspace_not_lem_18 {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 true t) :
    ¬ absDef_244 t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [absDef_458, absDef_244]

private theorem witt_subspace_not_lem_22 {t : SharpForm 𝒞 d₀ d'} (ht : absDef_458 true t) :
    ¬ absDef_458 false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [absDef_458]

private theorem witt_subspace_prop_lem_864 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (wittSubspaceDef_634 c k) : mvpolyPolyDef_678 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polySumDef, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem witt_subspace_prop_lem_226 :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map wittSubspaceDef_832 = polySumDef true := by
  simp [polySumDef, Polynomial.map_sum, absDef_458, wittSubspaceDef_634]

private theorem witt_subspace_prop_lem_494 :
    (polyDef_12 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map wittSubspaceDef_832 = polyDef_12 true := by
  simp [polyDef_12, polySumDef_16, Polynomial.map_sum, absDef_458, wittSubspaceDef_216]

private theorem witt_subspace_prop_lem_676 (v : 𝒞.θ ⊕ 𝒞.η) :
    (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map wittSubspaceDef_832 = mvpolyPolyDef_974 true v := by
  rcases v with a | j
  · simp [mvpolyPolyDef_974, polySumDef_4, Polynomial.map_sum, witt_subspace_prop_lem_494, absDef_458, wittSubspaceDef_644]
  · simp [mvpolyPolyDef_974, polySumDef_16, Polynomial.map_sum, absDef_458, wittSubspaceDef_802]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_98 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map wittSubspaceDef_832 =
      aeval (mvpolyPolyDef_974 true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, witt_subspace_prop_lem_676]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_368 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    wittSubspaceDef_832 (matrixCoeffDef_8 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (mvpolyPolyDef_974 true) G) k) =
      matrixCoeffDef_8 (polySumDef true) d' (aeval (mvpolyPolyDef_974 true) G) k := by
  rw [← witt_subspace_eq_lem_2072 _ (witt_subspace_prop_lem_864 true).1, witt_subspace_prop_lem_226, witt_subspace_prop_of_mvpoly_poly_lem_98]

private theorem witt_subspace_prop_of_mvpoly_poly_lem_110 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    wittSubspaceDef_832 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (mvpolyPolyDef_974 true) G)) = detDef_34 (polySumDef true) d' (aeval (mvpolyPolyDef_974 true) G) := by
  rw [← combinatorics_graph_eq_of_poly_lem_6 _ (witt_subspace_prop_lem_864 true).1, witt_subspace_prop_lem_226, witt_subspace_prop_of_mvpoly_poly_lem_98]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_subspace_eq_of_witt_mvpoly_lem_2 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (wittDef_32 true x ρ) G = ((aeval (mvpolyPolyDef_974 true) G).map (wittDef_36 x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, wittDef_32]

private theorem witt_subspace_exists_lem_60 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : mvpolyPolyDef_678 𝒞 d₀ d') (hE : wittSubspaceDef_832 E = E) :
    aeval x (wittSubspaceDef_208 E) =
      (u : WittVector p S) ^ (E.support.sup (mvpolyPolyDef_1424 (absDef_458 true))) *
        wittDef_36 x E := by
  have core_arithmetic_eq_lem_15176 := supp_mem_lem_36 hE
  unfold wittSubspaceDef_208
  rw [witt_subspace_eq_of_mvpoly_poly_lem_456 absDef_244 wittSubspaceDef_268 E fun m hm i hi => witt_subspace_not_lem_18 (core_arithmetic_eq_lem_15176 m hm i hi),
    witt_subspace_eq_of_mvpoly_poly_lem_456 (absDef_458 false) (den false) E
      fun m hm i hi => witt_subspace_not_lem_22 (core_arithmetic_eq_lem_15176 m hm i hi),
    supp_eq_of_mvpoly_poly_lem_2 (absDef_458 true) (den true) E x (wittDef_106 x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := core_arithmetic_eq_lem_15176 m hm i hi
    simp [wittDef_106, hi', hu]

end PolynomialRingsNs2322

private theorem polynomial_rings_prop_of_witt_coeff_lem {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem witt_subspace_eq_zero_lem_102 (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.mvpolyPolyDef_816, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have h_mem_hyp_2074 : Submodule.span _ (𝒞.mvpolyPolyDef_816 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h_mem_hyp_2074] at hG
  have hle : Ideal.span (𝒞.mvpolyPolyDef_816 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem witt_abs_eq_lem : IsWittPrimeEqPred2 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ h_zmod_eq_hyp_14 hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := polynomial_rings_prop_of_witt_coeff_lem _ hden
  have hc := witt_subspace_prop_lem_864 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have h_step_hyp_24750 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).Monic :=
    hc.1.map _
  have h_deriv_hyp_22 : ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittDef_36 x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨witt_subspace_eq_zero_lem_102 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', matrixCoeffDef_8 ((polySumDef true).map (wittDef_36 x)) d'
        ((aeval (mvpolyPolyDef_974 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (wittDef_36 x)) k = 0 := by
      intro k
      have h1 := h_zmod_eq_hyp_14 (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          matrixCoeffDef_8 (polySumDef true) d' (aeval (mvpolyPolyDef_974 true) G) k := rfl
      rw [h2, witt_subspace_exists_lem_60 x u hu.symm _ (witt_subspace_prop_of_mvpoly_poly_lem_368 G k)] at h1
      rw [witt_subspace_eq_lem_2072 _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [witt_subspace_eq_of_witt_mvpoly_lem_2]
    exact witt_subspace_eq_zero_of_nat_deg_lem h_step_hyp_24750 h_deriv_hyp_22 hρ _ h0
  · have hW := polynomial_rings_prop_of_witt_coeff_lem _ hΔ
    rw [witt_subspace_exists_lem_60 x u hu.symm _ (witt_subspace_prop_of_mvpoly_poly_lem_110 _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← combinatorics_graph_eq_of_poly_lem_6 _ hc.1] at hN
    have h4 := witt_subspace_prop_of_nat_deg_lem h_step_hyp_24750 h_deriv_hyp_22 hρ _ hN
    rw [witt_subspace_eq_of_witt_mvpoly_lem_2]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end Arithmetic2.AbelianHeights
