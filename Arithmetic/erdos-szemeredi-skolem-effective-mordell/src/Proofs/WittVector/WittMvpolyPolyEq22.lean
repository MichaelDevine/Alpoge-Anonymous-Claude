module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

section h_step_41063

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_coeff_eq_lem_43 (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_coeff_eq_lem_38 (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [witt_coeff_eq_lem_43 t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem coeff_eval_lem_4 (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem coeff_eval_eq_of_witt_lem_6 (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [coeff_eval_lem_4, coeff_eval_lem_4, ht]

private theorem witt_coeff_eq_of_poly_lem [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := witt_coeff_eq_lem_43 t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have aux_sym_8385 : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, aux_sym_8385, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := coeff_eval_eq_of_witt_lem_6 _ hu0
  rw [hsum, witt_coeff_eq_lem_38, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end h_step_41063

section h_step_55200

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem eq_of_mvpoly_lem_269 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : mvpoly_aux_3 T n E = E := by
  have h_step_11800 : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, sumDef_235 T m = 0 := by
    intro m hm
    unfold sumDef_235 Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (h_step_11800 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (sumDef_235 T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold mvpoly_aux_3
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem mem_of_mvpoly_lem_122 {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : mvpoly_aux_3 T n E ∈ supported ℤ (insert n s) := by
  have h_step_11800 : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold mvpoly_aux_3
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact h_step_11800 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem prod_lem_37 {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ sumDef_235 T m := by
  unfold sumDef_235 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem aeval_of_mvpoly_lem_18 {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (mvpoly_aux_3 T n E) = x n ^ (E.support.sup (sumDef_235 T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold mvpoly_aux_3
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : sumDef_235 T m ≤ E.support.sup (sumDef_235 T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    prod_lem_37 T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end h_step_55200

section AuxNs535

variable {𝒞 : Cone} {d₀ d' : ℕ}

open AuxNs1303

private theorem aux_eq_lem_11079 {c c' : Bool} {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 c t)
    (h' : aux_sym_8554 c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [aux_sym_8554]

private theorem aux_lem_20319 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (h : aux_sym_8554 c t) :
    ¬ aux_sym_4458 t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [aux_sym_8554, aux_sym_4458]

private theorem aux_lem_9513 (c c' : Bool) :
    ¬ aux_sym_8554 c (den c' : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_8554, den]

private theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem aux_le_lem_8545 (c : Bool) :
    (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_eq_lem_4 (c : Bool) {E : mvpolyDef_152 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | aux_sym_8554 c t}) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (auxDef_2382 E) = x (den c) ^ N * wittRingHomEvalDef x E := by
  have h_step_11800 : (E.vars : Set (AuxNs1303 𝒞 d₀ d')) ⊆ {t | aux_sym_8554 c t} :=
    mem_supported.mp hE
  have h_step_9400 : mvpoly_aux_3 aux_sym_4458 auxDef_3142 E = E :=
    eq_of_mvpoly_lem_269 _ hE fun i hi => aux_lem_20319 hi
  have aux_sym_1515 : aeval (fun i => if aux_sym_8554 c i then x i * Ring.inverse (x (den c)) else x i) E =
      wittRingHomEvalDef x E := by
    rw [wittRingHomEvalDef, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : aux_sym_8554 c i :=
      h_step_11800 ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ aux_sym_8554 true i := fun h => absurd (aux_eq_lem_11079 hci h) (by decide)
      simp [wittDef_32, hci, hnt]
    · simp [wittDef_32, hci]
  unfold auxDef_2382
  rw [h_step_9400]
  cases c
  · have hmem := mem_of_mvpoly_lem_122 (aux_sym_8554 false) (n := den false) hE
    rw [eq_of_mvpoly_lem_269 (aux_sym_8554 true) hmem, aeval_of_mvpoly_lem_18 _ x hu]
    · exact ⟨_, by rw [aux_sym_1515]⟩
    · rintro i (rfl | hi)
      · exact aux_lem_9513 _ _
      · exact fun h => absurd (aux_eq_lem_11079 hi h) (by decide)
  · rw [eq_of_mvpoly_lem_269 (aux_sym_8554 false) hE, aeval_of_mvpoly_lem_18 _ x hu]
    · exact ⟨_, by rw [aux_sym_1515]⟩
    · exact fun i hi h => absurd (aux_eq_lem_11079 hi h) (by decide)

private theorem aux_mem_lem_2037 (g : ℕ) (c : Bool) (k : Fin d') :
    aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t} := by
  set B := supported ℤ {t : AuxNs1303 𝒞 d₀ d' | aux_sym_8554 c t}
  have hX : ∀ t : AuxNs1303 𝒞 d₀ d', aux_sym_8554 c t → (X t : mvpolyDef_152 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let aux_sym_9701 : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (auxDef_10853 c k), hX _ (by simp [aux_sym_8554, auxDef_10853])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (auxDef_8348 c k), hX _ (by simp [aux_sym_8554, auxDef_8348])⟩ *
      Polynomial.X ^ (k : ℕ)
  let aux_sym_9551 : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (auxDef_2507 c k), hX _ (by simp [aux_sym_8554, auxDef_2507])⟩ *
      Polynomial.X ^ (k : ℕ)
  have aux_sym_2239 : aux_sym_9701.map (algebraMap B (mvpolyDef_152 𝒞 d₀ d')) = polySumDef_16 c := by
    simp [aux_sym_9701, polySumDef_16, Polynomial.map_sum]
  have h_step_43007 : mc'.map (algebraMap B (mvpolyDef_152 𝒞 d₀ d')) = polySumDef_4 c := by
    simp [mc', polySumDef_4, Polynomial.map_sum]
  have hpe : aux_sym_9551.map (algebraMap B (mvpolyDef_152 𝒞 d₀ d')) = polyDef_29 c := by
    simp [aux_sym_9551, polyDef_29, polySumDef_26, Polynomial.map_sum]
  have h_step_16576 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((aux_sym_9701.comp aux_sym_9551) %ₘ mc').map (algebraMap B (mvpolyDef_152 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ h_step_16576, Polynomial.map_comp, aux_sym_2239, h_step_43007, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end AuxNs535

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open AuxNs1303 Polynomial

private theorem eval_eq_zero_of_witt_aeval_lem {g : ℕ} {c : Bool}
    {x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S}
    (h_step_22216 : ∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ = 0) :
    ((polySumDef_16 c).map (wittRingHomEvalDef x)).eval (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      wittRingHomEvalDef x (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := aeval_eq_lem_4 c (aux_mem_lem_2037 g c k) x hu
    have h := h_step_22216 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have h_step_16576 := poly_lem_93 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((polySumDef_16 c).comp (polyDef_29 c) %ₘ polySumDef_4 c).map (wittRingHomEvalDef x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ h_step_16576)
        ((aux_le_lem_8545 c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ h_step_16576, modByMonic_eq_zero_iff_dvd (h_step_16576.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem aux_eq_lem_8218 (y y' : aux_sym_3628 p ι S) (F : AuxStruct4 K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open AuxNs1303 in
public theorem aux_lem_11255 : wittPrimeCoeffDef_23 := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' h_step_22216 hu hρ h_step_39170 h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have h_step_38918 : (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ).coeff 0 =
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ').coeff 0 := coeff_eval_eq_of_witt_lem_6 _ h0
  have hD : (((Polynomial.derivative (polySumDef_16 c)).map (wittRingHomEvalDef x)).eval
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (polySumDef_16 c)).map (wittRingHomEvalDef x)).eval
        (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ')).coeff 0 := coeff_eval_eq_of_witt_lem_6 _ h_step_38918
  have hy0 : ∀ v, (wittEvalDef c x ρ v).coeff 0 = (wittEvalDef c x ρ' v).coeff 0 :=
    fun v => coeff_eval_eq_of_witt_lem_6 _ h0
  have hB0 : ∀ f, (((polyDef_56 c f).map (wittRingHomEvalDef x)).eval ρ).coeff 0 =
      (((polyDef_56 c f).map (wittRingHomEvalDef x)).eval ρ').coeff 0 := fun f => coeff_eval_eq_of_witt_lem_6 _ h0
  have h_step_17512 : (∀ f, ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (wittEvalDef c x ρ) (P f) =
      ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (wittEvalDef c x ρ') (P f)) →
      auxDef_7641 g a b a₀ c P x ρ = auxDef_7641 g a b a₀ c P x ρ' := by
    intro aux_sym_398
    simp only [auxDef_7641, hD, hB0, aux_sym_398, hy0]
  by_cases hD0 : (((Polynomial.derivative (polySumDef_16 c)).map (wittRingHomEvalDef x)).eval
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine h_step_17512 fun f => aux_eq_lem_8218 _ _ _ fun m hm v aux_sym_6589 => ?_
      have hw : Finsupp.weight (fun v : AuxNs4096.aux_sym_9450.aux_sym_384 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have h_step_27897 : m v ≠ 0 := Finsupp.mem_support_iff.mp aux_sym_6589
      have h_step_29544 : v.1.2 = 0 := by
        have := hw v aux_sym_6589
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left h_step_27897
      rw [h_step_29544]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [auxDef_7641, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have h_step_25949 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [auxDef_7641, ← hD, hD0, zero_pow h_step_25949, zero_mul]
  · have hC := eval_eq_zero_of_witt_aeval_lem h_step_22216 hu' hρ
    have hC' := eval_eq_zero_of_witt_aeval_lem h_step_22216 hu' h_step_39170
    have e1 := witt_coeff_eq_of_poly_lem ((polySumDef_16 c).map (wittRingHomEvalDef x))
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ)
    have e2 := witt_coeff_eq_of_poly_lem ((polySumDef_16 c).map (wittRingHomEvalDef x))
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← h_step_38918, ← hD] at e2
    have h_step_1020 : (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ).coeff 1 =
        (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have aux_sym_8976 : ∀ (a' : 𝒞.θ) (r : WittVector p S), wittEvalDef c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (wittRingHomEvalDef x (X (auxDef_8474 c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((polyDef_29 c).map (wittRingHomEvalDef x)).eval r) := by
      intro a' r
      simp [wittEvalDef, auxDef_9411, polySumDef_10, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine h_step_17512 fun f => aux_eq_lem_8218 _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (wittEvalDef c x ρ (Sum.inl a')).coeff 1 = (wittEvalDef c x ρ' (Sum.inl a')).coeff 1
        rw [aux_sym_8976, aux_sym_8976]
        conv_lhs => rw [witt_coeff_eq_of_poly_lem]
        conv_rhs => rw [witt_coeff_eq_of_poly_lem]
        rw [← h_step_38918, h_step_1020, coeff_eval_eq_of_witt_lem_6 (Polynomial.derivative _) h_step_38918]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end aux_sym_5167.aux_sym_6953
