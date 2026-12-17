module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

section h_step_4113

variable {ι A : Type} [CommRing A]

private lemma prod_eq_lem_115 (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ sumDef_235 T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, sumDef_235, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma eval_of_mvpoly_lem_18 (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (mvpoly_aux_3 T n E) =
      f n ^ E.support.sup (sumDef_235 T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [mvpoly_aux_3, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), prod_eq_lem_115 T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := sumDef_235 T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end h_step_4113

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma aux_lem_13632 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) : ¬ aux_sym_4458 t := by
  rcases t with ⟨c', v⟩ | t
  · simp [aux_sym_4458]
  · simp [aux_sym_8554] at h

private lemma aux_lem_27402 {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 true t) :
    ¬ aux_sym_8554 false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [aux_sym_8554] at h
  · simp only [aux_sym_8554] at h ⊢
    simp [h]
  · simp [aux_sym_8554] at h

private lemma aux_lem_9513 (c c' : Bool) :
    ¬ aux_sym_8554 c (den c' : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_8554, den]

private lemma aux_lem_22998 (c : Bool) :
    ¬ aux_sym_8554 c (auxDef_3142 : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_8554, auxDef_3142]

private lemma aux_lem_8736 : ¬ aux_sym_4458 (auxDef_3142 : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_4458, auxDef_3142]

private lemma aeval_lem_19 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x auxDef_3142)) (E : mvpolyDef_152 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (auxDef_2382 E) = k * wittRingHomEvalDef x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : AuxNs1303 𝒞 d₀ d' → WittVector p S,
      g = fun t => if aux_sym_8554 true t then wittDef_32 x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : AuxNs1303 𝒞 d₀ d' → WittVector p S,
      g = fun t => if aux_sym_4458 t then x t else wittDef_32 x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [aux_lem_9513, ↓reduceIte]
  have v₂ : g₂ auxDef_3142 = x auxDef_3142 := by
    rw [hg₂]
    simp only [aux_lem_8736, wittDef_32, aux_lem_22998, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if aux_sym_8554 true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : aux_sym_8554 true t
    · simp only [h, wittDef_32, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if aux_sym_8554 false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : aux_sym_8554 false t
    · have h₁ := aux_lem_13632 h
      have h₂ : ¬ aux_sym_8554 true t := fun h' => aux_lem_27402 h' h
      simp only [h, h₁, h₂, wittDef_32, ↓reduceIte]
    · by_cases h' : aux_sym_4458 t
      · have h₂ : ¬ aux_sym_8554 true t := fun h'' => aux_lem_13632 h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : aux_sym_8554 true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, wittDef_32, ↓reduceIte]
  have e₃ : ∀ t, wittDef_32 x t =
      if aux_sym_4458 t then g₂ t * Ring.inverse (g₂ auxDef_3142) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : aux_sym_4458 t
    · have h₁ : ¬ aux_sym_8554 true t := fun h' => aux_lem_13632 h' h
      have h₂ : ¬ aux_sym_8554 false t := fun h' => aux_lem_13632 h' h
      simp only [h, h₁, h₂, wittDef_32, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have aux_sym_2424 : IsUnit (g₂ auxDef_3142) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, auxDef_2382, eval_of_mvpoly_lem_18 _ _ _ x g₁ ht e₁,
    eval_of_mvpoly_lem_18 _ _ _ g₁ g₂ u₁ e₂, eval_of_mvpoly_lem_18 _ _ _ g₂ (wittDef_32 x) aux_sym_2424 e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma coeff_of_witt_lem_12 {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma eq_of_poly_ring_hom_lem_37 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (aux_sym_9797 c d h) = aux_sym_9797 (c.map f) d (h.map f) := by
  unfold aux_sym_9797
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, polyMatrixDef_5, polyCoeffDef_13,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma poly_eq_zero_lem_12 {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (h_step_8192 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    aux_sym_9797 c c.natDegree h = 0 := by
  unfold aux_sym_9797
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, h_step_8192⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree h_step_8192]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, polyMatrixDef_5, polyCoeffDef_13, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma of_poly_lem_191 {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : aux_sym_9797 c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have h_step_9736 : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h_step_9736
    exact hc.ne_zero h_step_9736.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (poly_eq_zero_lem_12 hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← h_step_9736]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← h_step_9736]
    rw [hs]
    ring

private lemma prod_eq_of_poly_eval_lem {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (aux_sym_5102 : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (aux_sym_5102 σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have aux_sym_8200 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at aux_sym_8200
  rw [← aux_sym_8200]
  rfl

private lemma poly_lem_93 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma poly_eq_lem_192 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold polySumDef_4
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem aux_lem_26921 : auxDef_1215 := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  simp only [polyAevalProdDef, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := coeff_of_witt_lem_12 hunit
  obtain ⟨hunit, -⟩ := coeff_of_witt_lem_12 hunit
  obtain ⟨hunit, -⟩ := coeff_of_witt_lem_12 hunit
  obtain ⟨hden, hnorm⟩ := coeff_of_witt_lem_12 hunit
  obtain ⟨hden, h_step_9400⟩ := coeff_of_witt_lem_12 hden
  obtain ⟨h_step_16598, hfalse⟩ := coeff_of_witt_lem_12 hden
  obtain ⟨hnt, aux_sym_6672⟩ := coeff_of_witt_lem_12 hnorm
  obtain ⟨hnt, -⟩ := coeff_of_witt_lem_12 hnt
  obtain ⟨hnt, -⟩ := coeff_of_witt_lem_12 hnt
  obtain ⟨aux_sym_6672, -⟩ := coeff_of_witt_lem_12 aux_sym_6672
  obtain ⟨aux_sym_6672, -⟩ := coeff_of_witt_lem_12 aux_sym_6672
  have hdisc : IsUnit ((MvPolynomial.aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d'
      (derivative (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [aux_sym_6672, hnt]
  obtain ⟨k, hk⟩ := aeval_lem_19 x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_16598.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_step_9400.ne_zero)
    (aux_sym_9797 (polySumDef_4 c) d' (derivative (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have aux_sym_1515 := (coeff_of_witt_lem_12 hdisc).2
  have h_step_16576 := (poly_lem_93 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)
  have aux_sym_8921 :
      ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).natDegree = d' := by
    rw [(poly_lem_93 c).natDegree_map, poly_eq_lem_192]
  rw [eq_of_poly_ring_hom_lem_37 _ (poly_lem_93 c), ← derivative_map] at aux_sym_1515
  change IsUnit (WittVector.constantCoeff _) at aux_sym_1515
  rw [eq_of_poly_ring_hom_lem_37 _ h_step_16576, ← derivative_map] at aux_sym_1515
  have hsep := of_poly_lem_191 (h_step_16576.map _)
    (by rw [h_step_16576.natDegree_map WittVector.constantCoeff, aux_sym_8921]; exact aux_sym_1515.ne_zero)
  obtain ⟨ρ, aux_sym_5102, hinj, h_step_38536⟩ := hroots p S d' _ h_step_16576 aux_sym_8921 hsep
  refine ⟨ρ, prod_eq_of_poly_eval_lem h_step_16576 aux_sym_8921 ρ ?_ aux_sym_5102, hinj, h_step_38536⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end aux_sym_5167.aux_sym_6953
