module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

section h_step_4113

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem eq_of_mvpoly_lem_269 (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : mvpoly_aux_3 T n E = E := by
  have h0 : ∀ m ∈ E.support, sumDef_235 T m = 0 := by
    intro m hm
    simp only [sumDef_235, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (sumDef_235 T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold mvpoly_aux_3
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem aeval_of_mvpoly_lem_18 {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (mvpoly_aux_3 T n E) = (u : R) ^ (E.support.sup (sumDef_235 T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold mvpoly_aux_3
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumDef_235 T m ≤ E.support.sup (sumDef_235 T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have aux_sym_8200 : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ sumDef_235 T m := by
    simp only [sumDef_235, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [aux_sym_8200]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ sumDef_235 T m * (↑u⁻¹ : R) ^ sumDef_235 T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end h_step_4113

section h_step_23099

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem eq_of_poly_ring_hom_lem_32 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : polyCoeffDef_13 (c.map f) d (h.map f) i = f (polyCoeffDef_13 c d h i) := by
  simp [polyCoeffDef_13, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem eq_of_poly_ring_hom_lem_58 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    aux_sym_9797 (c.map f) d (h.map f) = f (aux_sym_9797 c d h) := by
  rw [aux_sym_9797, aux_sym_9797, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [polyMatrixDef_5, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, eq_of_poly_ring_hom_lem_32 f hc]

private theorem lt_of_poly_eval_lem [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem eval_sum_eq_of_poly_lem_7 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, polyCoeffDef_13 c d h i * r ^ (i : ℕ) := by
  have aux_sym_6653 := lt_of_poly_eval_lem hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have aux_sym_8921 : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' aux_sym_8921, Finset.sum_range]
  rfl

private theorem eval_of_poly_lem_4 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (aux_sym_9797 c d h)) : IsUnit (h.eval r) := by
  have aux_sym_6653 := lt_of_poly_eval_lem hc hd hr
  let M := polyMatrixDef_5 c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have aux_sym_6589 : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => eval_sum_eq_of_poly_lem_7 hc hd hr _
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
        rw [aux_sym_6589, Finset.sum_eq_single ⟨0, aux_sym_6653⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem eval_eq_zero_of_poly_lem_4 [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, polyCoeffDef_13 c d h i = 0) : h.eval r = 0 := by
  rw [eval_sum_eq_of_poly_lem_7 hc hd hr]
  simp [h0]

end h_step_23099

section AuxNs6835

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def ringHomAevalDef_4 : mvpolyDef_152 𝒞 d₀ d' →+* mvpolyDef_152 𝒞 d₀ d' :=
  (aeval fun t : AuxNs1303 𝒞 d₀ d' =>
    if aux_sym_8554 true t then (X t : mvpolyDef_152 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem aux_eq_lem_8265 (t : AuxNs1303 𝒞 d₀ d') :
    ringHomAevalDef_4 (X t) = if aux_sym_8554 true t then (X t : mvpolyDef_152 𝒞 d₀ d') else 0 := by
  simp [ringHomAevalDef_4]

private theorem aux_mem_lem_1087 {E : mvpolyDef_152 𝒞 d₀ d'} (hE : ringHomAevalDef_4 E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, aux_sym_8554 true i := by
  have hmem : E ∈ supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : ringHomAevalDef_4 E ∈ (aeval fun t : AuxNs1303 𝒞 d₀ d' =>
        if aux_sym_8554 true t then (X t : mvpolyDef_152 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem aux_lem_20319 {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 true t) :
    ¬ aux_sym_4458 t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [aux_sym_8554, aux_sym_4458]

private theorem aux_lem_27402 {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_8554 true t) :
    ¬ aux_sym_8554 false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [aux_sym_8554]

private theorem poly_eq_lem_173 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (auxDef_8348 c k) : mvpolyDef_152 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [polySumDef_4, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem aux_eq_lem_4073 :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map ringHomAevalDef_4 = polySumDef_4 true := by
  simp [polySumDef_4, Polynomial.map_sum, aux_sym_8554, auxDef_8348]

private theorem aux_eq_lem_8213 :
    (polyDef_29 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map ringHomAevalDef_4 = polyDef_29 true := by
  simp [polyDef_29, polySumDef_26, Polynomial.map_sum, aux_sym_8554, auxDef_2507]

private theorem aux_eq_lem_10969 (v : 𝒞.θ ⊕ 𝒞.η) :
    (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map ringHomAevalDef_4 = auxDef_9411 true v := by
  rcases v with a | j
  · simp [auxDef_9411, polySumDef_10, Polynomial.map_sum, aux_eq_lem_8213, aux_sym_8554, auxDef_8474]
  · simp [auxDef_9411, polySumDef_26, Polynomial.map_sum, aux_sym_8554, auxDef_10725]

private theorem aeval_of_mvpoly_lem_27 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map ringHomAevalDef_4 =
      aeval (auxDef_9411 true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, aux_eq_lem_10969]

private theorem aeval_of_mvpoly_lem_104 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    ringHomAevalDef_4 (polyCoeffDef_13 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (auxDef_9411 true) G) k) =
      polyCoeffDef_13 (polySumDef_4 true) d' (aeval (auxDef_9411 true) G) k := by
  rw [← eq_of_poly_ring_hom_lem_32 _ (poly_eq_lem_173 true).1, aux_eq_lem_4073, aeval_of_mvpoly_lem_27]

private theorem aeval_eq_of_mvpoly_lem_83 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    ringHomAevalDef_4 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (auxDef_9411 true) G)) = aux_sym_9797 (polySumDef_4 true) d' (aeval (auxDef_9411 true) G) := by
  rw [← eq_of_poly_ring_hom_lem_58 _ (poly_eq_lem_173 true).1, aux_eq_lem_4073, aeval_of_mvpoly_lem_27]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_eval_eq_of_witt_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (wittEvalDef true x ρ) G = ((aeval (auxDef_9411 true) G).map (wittRingHomEvalDef x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, wittEvalDef]

private theorem aeval_lem_19 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : mvpolyDef_152 𝒞 d₀ d') (hE : ringHomAevalDef_4 E = E) :
    aeval x (auxDef_2382 E) =
      (u : WittVector p S) ^ (E.support.sup (sumDef_235 (aux_sym_8554 true))) *
        wittRingHomEvalDef x E := by
  have aux_sym_6589 := aux_mem_lem_1087 hE
  unfold auxDef_2382
  rw [eq_of_mvpoly_lem_269 aux_sym_4458 auxDef_3142 E fun m hm i hi => aux_lem_20319 (aux_sym_6589 m hm i hi),
    eq_of_mvpoly_lem_269 (aux_sym_8554 false) (den false) E
      fun m hm i hi => aux_lem_27402 (aux_sym_6589 m hm i hi),
    aeval_of_mvpoly_lem_18 (aux_sym_8554 true) (den true) E x (wittDef_32 x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := aux_sym_6589 m hm i hi
    simp [wittDef_32, hi', hu]

end AuxNs6835

private theorem of_witt_coeff_lem_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem aeval_eq_zero_lem_13 (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.mvpolyFinsetDef_9, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have h_step_26873 : Submodule.span _ (𝒞.mvpolyFinsetDef_9 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h_step_26873] at hG
  have hle : Ideal.span (𝒞.mvpolyFinsetDef_9 : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem aux_lem_32322 : wittPrimeCoeffDef_24 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ h_step_12015 hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := of_witt_coeff_lem_6 _ hden
  have hc := poly_eq_lem_173 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have h_step_21904 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).Monic :=
    hc.1.map _
  have h_step_42809 : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (wittRingHomEvalDef x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨aeval_eq_zero_lem_13 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', polyCoeffDef_13 ((polySumDef_4 true).map (wittRingHomEvalDef x)) d'
        ((aeval (auxDef_9411 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (wittRingHomEvalDef x)) k = 0 := by
      intro k
      have h1 := h_step_12015 (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          polyCoeffDef_13 (polySumDef_4 true) d' (aeval (auxDef_9411 true) G) k := rfl
      rw [h2, aeval_lem_19 x u hu.symm _ (aeval_of_mvpoly_lem_104 G k)] at h1
      rw [eq_of_poly_ring_hom_lem_32 _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [aeval_eval_eq_of_witt_lem]
    exact eval_eq_zero_of_poly_lem_4 h_step_21904 h_step_42809 hρ _ h0
  · have hW := of_witt_coeff_lem_6 _ hΔ
    rw [aeval_lem_19 x u hu.symm _ (aeval_eq_of_mvpoly_lem_83 _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← eq_of_poly_ring_hom_lem_58 _ hc.1] at hN
    have h4 := eval_of_poly_lem_4 h_step_21904 h_step_42809 hρ _ hN
    rw [aeval_eval_eq_of_witt_lem]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end aux_sym_5167.aux_sym_6953
