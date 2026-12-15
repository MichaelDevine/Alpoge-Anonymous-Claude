module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

section h_step_hyp_4684

variable {ι A : Type} [CommRing A]

private lemma witt_subspace_eq_lem_2432 (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ mvpolyPolyDef_1424 T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, mvpolyPolyDef_1424, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma artin_galois_eq_of_mvpoly_poly_lem_358 (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) =
      f n ^ E.support.sup (mvpolyPolyDef_1424 T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [combinatorics_graph_prop_of_mvpoly_poly_lem_94, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), witt_subspace_eq_lem_2432 T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := mvpolyPolyDef_1424 T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end h_step_hyp_4684

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma witt_subspace_not_lem_12 {c : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) : ¬ absDef_244 t := by
  rcases t with ⟨c', v⟩ | t
  · simp [absDef_244]
  · simp [absDef_458] at h

private lemma witt_subspace_not_lem_22 {t : SharpForm 𝒞 d₀ d'} (h : absDef_458 true t) :
    ¬ absDef_458 false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [absDef_458] at h
  · simp only [absDef_458] at h ⊢
    simp [h]
  · simp [absDef_458] at h

private lemma witt_subspace_not_lem_4 (c c' : Bool) :
    ¬ absDef_458 c (den c' : SharpForm 𝒞 d₀ d') := by
  simp [absDef_458, den]

private lemma witt_subspace_not_lem_20 (c : Bool) :
    ¬ absDef_458 c (wittSubspaceDef_268 : SharpForm 𝒞 d₀ d') := by
  simp [absDef_458, wittSubspaceDef_268]

private lemma mvpoly_poly_exists_lem_80 : ¬ absDef_244 (wittSubspaceDef_268 : SharpForm 𝒞 d₀ d') := by
  simp [absDef_244, wittSubspaceDef_268]

private lemma witt_subspace_exists_lem_60 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x wittSubspaceDef_268)) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (wittSubspaceDef_208 E) = k * wittDef_36 x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : SharpForm 𝒞 d₀ d' → WittVector p S,
      g = fun t => if absDef_458 true t then wittDef_106 x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : SharpForm 𝒞 d₀ d' → WittVector p S,
      g = fun t => if absDef_244 t then x t else wittDef_106 x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [witt_subspace_not_lem_4, ↓reduceIte]
  have v₂ : g₂ wittSubspaceDef_268 = x wittSubspaceDef_268 := by
    rw [hg₂]
    simp only [mvpoly_poly_exists_lem_80, wittDef_106, witt_subspace_not_lem_20, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if absDef_458 true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : absDef_458 true t
    · simp only [h, wittDef_106, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if absDef_458 false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : absDef_458 false t
    · have h₁ := witt_subspace_not_lem_12 h
      have h₂ : ¬ absDef_458 true t := fun h' => witt_subspace_not_lem_22 h' h
      simp only [h, h₁, h₂, wittDef_106, ↓reduceIte]
    · by_cases h' : absDef_244 t
      · have h₂ : ¬ absDef_458 true t := fun h'' => witt_subspace_not_lem_12 h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : absDef_458 true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, wittDef_106, ↓reduceIte]
  have e₃ : ∀ t, wittDef_106 x t =
      if absDef_244 t then g₂ t * Ring.inverse (g₂ wittSubspaceDef_268) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : absDef_244 t
    · have h₁ : ¬ absDef_458 true t := fun h' => witt_subspace_not_lem_12 h' h
      have h₂ : ¬ absDef_458 false t := fun h' => witt_subspace_not_lem_12 h' h
      simp only [h, h₁, h₂, wittDef_106, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have tensorLiouvilleDef_56 : IsUnit (g₂ wittSubspaceDef_268) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, wittSubspaceDef_208, artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ x g₁ ht e₁,
    artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ g₁ g₂ u₁ e₂, artin_galois_eq_of_mvpoly_poly_lem_358 _ _ _ g₂ (wittDef_106 x) tensorLiouvilleDef_56 e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma coeff_prop_of_witt_lem_8 {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma witt_subspace_eq_lem_2398 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (detDef_34 c d h) = detDef_34 (c.map f) d (h.map f) := by
  unfold detDef_34
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixDef_448, matrixCoeffDef_8,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma nat_deg_eq_zero_lem_12 {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (h_step_hyp_9328 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    detDef_34 c c.natDegree h = 0 := by
  unfold detDef_34
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, h_step_hyp_9328⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree h_step_hyp_9328]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, matrixDef_448, matrixCoeffDef_8, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma separable_prop_of_deriv_nat_deg_lem {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : detDef_34 c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have h_le_hyp_2628 : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_le_hyp_2628
    exact hc.ne_zero h_le_hyp_2628.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (nat_deg_eq_zero_lem_12 hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← h_le_hyp_2628]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← h_le_hyp_2628]
    rw [hs]
    ring

private lemma prod_eq_of_inj_nat_deg_lem_4 {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have mvpoly_poly_tot_deg_le_lem_206 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at mvpoly_poly_tot_deg_le_lem_206
  rw [← mvpoly_poly_tot_deg_le_lem_206]
  rfl

private lemma witt_subspace_prop_lem_532 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma witt_subspace_prop_lem_986 (c : Bool) :
    (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold polySumDef
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem witt_subspace_eq_lem_2866 : IsWittSubspaceEqPred108 := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  simp only [polyDerivProdDef, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := coeff_prop_of_witt_lem_8 hunit
  obtain ⟨hunit, -⟩ := coeff_prop_of_witt_lem_8 hunit
  obtain ⟨hunit, -⟩ := coeff_prop_of_witt_lem_8 hunit
  obtain ⟨hden, hnorm⟩ := coeff_prop_of_witt_lem_8 hunit
  obtain ⟨hden, h_step_hyp_10702⟩ := coeff_prop_of_witt_lem_8 hden
  obtain ⟨h_eq_hyp_2876, hfalse⟩ := coeff_prop_of_witt_lem_8 hden
  obtain ⟨hnt, submodule_le_lem_172⟩ := coeff_prop_of_witt_lem_8 hnorm
  obtain ⟨hnt, -⟩ := coeff_prop_of_witt_lem_8 hnt
  obtain ⟨hnt, -⟩ := coeff_prop_of_witt_lem_8 hnt
  obtain ⟨submodule_le_lem_172, -⟩ := coeff_prop_of_witt_lem_8 submodule_le_lem_172
  obtain ⟨submodule_le_lem_172, -⟩ := coeff_prop_of_witt_lem_8 submodule_le_lem_172
  have hdisc : IsUnit ((MvPolynomial.aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef c) d'
      (derivative (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [submodule_le_lem_172, hnt]
  obtain ⟨k, hk⟩ := witt_subspace_exists_lem_60 x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_eq_hyp_2876.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_hyp_10702.ne_zero)
    (detDef_34 (polySumDef c) d' (derivative (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have zmodDef_48 := (coeff_prop_of_witt_lem_8 hdisc).2
  have h_step_hyp_18768 := (witt_subspace_prop_lem_532 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)
  have IsPolyCoeffNatDegLePred6 :
      ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).natDegree = d' := by
    rw [(witt_subspace_prop_lem_532 c).natDegree_map, witt_subspace_prop_lem_986]
  rw [witt_subspace_eq_lem_2398 _ (witt_subspace_prop_lem_532 c), ← derivative_map] at zmodDef_48
  change IsUnit (WittVector.constantCoeff _) at zmodDef_48
  rw [witt_subspace_eq_lem_2398 _ h_step_hyp_18768, ← derivative_map] at zmodDef_48
  have hsep := separable_prop_of_deriv_nat_deg_lem (h_step_hyp_18768.map _)
    (by rw [h_step_hyp_18768.natDegree_map WittVector.constantCoeff, IsPolyCoeffNatDegLePred6]; exact zmodDef_48.ne_zero)
  obtain ⟨ρ, witt_subspace_prop_of_mvpoly_poly_lem_138, hinj, h_step_hyp_43638⟩ := hroots p S d' _ h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hsep
  refine ⟨ρ, prod_eq_of_inj_nat_deg_lem_4 h_step_hyp_18768 IsPolyCoeffNatDegLePred6 ρ ?_ witt_subspace_prop_of_mvpoly_poly_lem_138, hinj, h_step_hyp_43638⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end Arithmetic2.AbelianHeights
