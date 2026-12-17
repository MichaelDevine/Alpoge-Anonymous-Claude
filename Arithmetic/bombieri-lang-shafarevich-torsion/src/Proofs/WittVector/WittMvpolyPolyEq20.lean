module
public import Proofs.WittVector.WittIntermediateFieldNumberField5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.WittMvpolyNs10

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

section AuxNs1889

theorem aeval_eq_of_mvpoly_lem_17 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem witt_coeff_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have aux_sym_6778 : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, aux_sym_6778, ← h0, add_zero, mul_comm]

theorem eq_of_poly_ring_hom_lem_37 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (aux_sym_9797 c d h) = aux_sym_9797 (c.map f) d (h.map f) := by
  unfold aux_sym_9797 polyMatrixDef_5 polyCoeffDef_13
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem finset_multiset_eq_of_poly_lem {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (aux_sym_5102 : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have aux_sym_8036 : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots aux_sym_8036).2 (aux_sym_5102 σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end AuxNs1889

section h_step_4113

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem aux_eq_lem_3769 (a b : ι →₀ ℕ) :
    sumDef_235 T (a + b) = sumDef_235 T a + sumDef_235 T b := by
  unfold sumDef_235
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem finsupp_eq_zero_lem {n : ι} (hn : ¬ T n) (k : ℕ) :
    sumDef_235 T (Finsupp.single n k) = 0 := by
  unfold sumDef_235
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem eq_of_mvpoly_lem_41 (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (mvpoly_aux_4 T n D E).support) :
    ∃ m ∈ E.support, sumDef_235 T' m' = sumDef_235 T' m := by
  classical
  unfold mvpoly_aux_4 at hm'
  obtain ⟨m, hm, h_step_15273⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset h_step_15273
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, aux_eq_lem_3769, finsupp_eq_zero_lem T' hn, add_zero]⟩

theorem aeval_of_mvpoly_lem_89 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, sumDef_235 T m ≤ D) :
    aeval x (mvpoly_aux_4 T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have aux_sym_6589 : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [mvpoly_aux_4, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have aux_sym_8200 : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ sumDef_235 T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, sumDef_235, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [aux_sym_8200]
  have hD' : x n ^ D * v ^ sumDef_235 T m = x n ^ (D - sumDef_235 T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, aux_sym_6589, one_pow, mul_one]
  rw [← hD']
  ring

end h_step_4113

section AuxNs6835

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem aux_lem_15762 :
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true auxDef_3142) ∧
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false auxDef_3142) ∧
    (¬ aux_sym_4458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ aux_sym_4458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ aux_sym_4458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') auxDef_3142) := by
  simp [aux_sym_8554, aux_sym_4458, den, auxDef_3142]

theorem aux_lem_2922 (t : AuxNs1303 𝒞 d₀ d') :
    (aux_sym_8554 true t → ¬ aux_sym_8554 false t) ∧ (aux_sym_8554 true t → ¬ aux_sym_4458 t) ∧
    (aux_sym_8554 false t → ¬ aux_sym_4458 t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [aux_sym_8554, aux_sym_4458]

theorem aux_lem_7103 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (t : AuxNs1303 𝒞 d₀ d') :
    ((if aux_sym_4458 t then
        (if aux_sym_8554 false t then
          (if aux_sym_8554 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if aux_sym_8554 true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x auxDef_3142)
      else
        (if aux_sym_8554 false t then
          (if aux_sym_8554 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if aux_sym_8554 true t then x t * Ring.inverse (x (den true)) else x t))) =
      wittDef_32 x t) ∧
    ((if aux_sym_8554 true t then
        (if aux_sym_8554 false t then
          (if aux_sym_4458 t then x t * Ring.inverse (x auxDef_3142) else x t) *
            Ring.inverse (x (den false))
          else (if aux_sym_4458 t then x t * Ring.inverse (x auxDef_3142) else x t)) *
            Ring.inverse (x (den true))
      else
        (if aux_sym_8554 false t then
          (if aux_sym_4458 t then x t * Ring.inverse (x auxDef_3142) else x t) *
            Ring.inverse (x (den false))
          else (if aux_sym_4458 t then x t * Ring.inverse (x auxDef_3142) else x t))) =
      wittDef_32 x t) := by
  obtain ⟨h12, h13, h23⟩ := aux_lem_2922 t
  unfold wittDef_32
  by_cases h1 : aux_sym_8554 true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : aux_sym_8554 false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : aux_sym_4458 t <;> simp [h1, h2, h3]

theorem aeval_eq_lem_159 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (E : mvpolyDef_152 𝒞 d₀ d') :
    wittRingHomEvalDef x E = aeval (wittDef_32 x) E := by
  simp [wittRingHomEvalDef, aeval_def, algebraMap_int_eq]

theorem aeval_lem_19 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142)) (E : mvpolyDef_152 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (auxDef_2382 E) = u * wittRingHomEvalDef x E := by
  obtain ⟨aux_sym_5336, -, aux_sym_3657, -, -, aux_sym_7150, -, -, -⟩ := aux_lem_15762 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : AuxNs1303 𝒞 d₀ d' → Prop} [DecidablePred T] (n : AuxNs1303 𝒞 d₀ d')
      (F : mvpolyDef_152 𝒞 d₀ d'), mvpoly_aux_3 T n F = mvpoly_aux_4 T n (F.support.sup (sumDef_235 T)) F :=
    fun _ _ => rfl
  unfold auxDef_2382
  rw [hI, aeval_of_mvpoly_lem_89 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_of_mvpoly_lem_89 _ _ _ (by simpa [aux_sym_5336] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_of_mvpoly_lem_89 _ _ _ (by simpa [aux_sym_3657, aux_sym_7150] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [aux_sym_5336, aux_sym_3657, aux_sym_7150, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, aeval_eq_lem_159]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [aux_sym_5336, aux_sym_3657, aux_sym_7150] using (aux_lem_7103 x t).1

theorem witt_aeval_eq_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x auxDef_3142)) (E E' : mvpolyDef_152 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (auxDef_7822 E E') = u * wittRingHomEvalDef x E ∧
      aeval x (auxDef_7822 E' E) = u * wittRingHomEvalDef x E' := by
  obtain ⟨-, -, -, -, aux_sym_4183, -, aux_sym_9378, aux_sym_7587, -⟩ := aux_lem_15762 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : mvpolyDef_152 𝒞 d₀ d'), aeval x (auxDef_7822 F F') =
      x auxDef_3142 ^ max (mvpolyDef_199 aux_sym_4458 F) (mvpolyDef_199 aux_sym_4458 F') *
      (x (den false) ^ max (mvpolyDef_199 (aux_sym_8554 false) F)
          (mvpolyDef_199 (aux_sym_8554 false) F') *
        (x (den true) ^ max (mvpolyDef_199 (aux_sym_8554 true) F)
          (mvpolyDef_199 (aux_sym_8554 true) F') * wittRingHomEvalDef x F)) := by
    intro F F'
    unfold auxDef_7822
    have h1 : ∀ m ∈ F.support, sumDef_235 (aux_sym_8554 true) m ≤
        max (mvpolyDef_199 (aux_sym_8554 true) F) (mvpolyDef_199 (aux_sym_8554 true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (mvpoly_aux_4 (aux_sym_8554 true) (den true)
        (max (mvpolyDef_199 (aux_sym_8554 true) F) (mvpolyDef_199 (aux_sym_8554 true) F'))
          F).support, sumDef_235 (aux_sym_8554 false) m ≤
        max (mvpolyDef_199 (aux_sym_8554 false) F)
          (mvpolyDef_199 (aux_sym_8554 false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := eq_of_mvpoly_lem_41 _ _ aux_sym_4183 _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (mvpoly_aux_4 (aux_sym_8554 false) (den false)
        (max (mvpolyDef_199 (aux_sym_8554 false) F) (mvpolyDef_199 (aux_sym_8554 false) F'))
        (mvpoly_aux_4 (aux_sym_8554 true) (den true)
          (max (mvpolyDef_199 (aux_sym_8554 true) F) (mvpolyDef_199 (aux_sym_8554 true) F'))
            F)).support, sumDef_235 aux_sym_4458 m ≤
        max (mvpolyDef_199 aux_sym_4458 F) (mvpolyDef_199 aux_sym_4458 F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := eq_of_mvpoly_lem_41 _ _ aux_sym_9378 _ _ hm
      obtain ⟨m₀, hm₀, aux_sym_7719⟩ := eq_of_mvpoly_lem_41 _ _ aux_sym_7587 _ _ hm₁
      rw [he, aux_sym_7719]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [aeval_of_mvpoly_lem_89 _ _ _ h₃ _ _ h3, aeval_of_mvpoly_lem_89 _ _ _ (by simpa [aux_sym_9378] using h₂) _ _ h2,
      aeval_of_mvpoly_lem_89 _ _ _ (by simpa [aux_sym_7587, aux_sym_4183] using h₁) _ _ h1, aeval_eq_lem_159]
    simp only [aux_sym_4183, aux_sym_9378, aux_sym_7587, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [aux_sym_4183, aux_sym_9378, aux_sym_7587] using (aux_lem_7103 x t).2))
  refine ⟨x auxDef_3142 ^ max (mvpolyDef_199 aux_sym_4458 E) (mvpolyDef_199 aux_sym_4458 E') *
      (x (den false) ^ max (mvpolyDef_199 (aux_sym_8554 false) E)
        (mvpolyDef_199 (aux_sym_8554 false) E') *
      x (den true) ^ max (mvpolyDef_199 (aux_sym_8554 true) E)
        (mvpolyDef_199 (aux_sym_8554 true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (mvpolyDef_199 aux_sym_4458 E'),
      max_comm (mvpolyDef_199 (aux_sym_8554 false) E'),
      max_comm (mvpolyDef_199 (aux_sym_8554 true) E')]
    ring

theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polySumDef_4
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def auxDef_5564 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (mvpolyDef_152 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (wittRingHomEvalDef x))

theorem eq_zero_of_witt_poly_lem (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (mvpolyDef_152 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, wittRingHomEvalDef x (polyDef_49 c h k) = 0)
    (hρ : ((polySumDef_4 c).map (wittRingHomEvalDef x)).eval ρ = 0) : auxDef_5564 x ρ h = 0 := by
  have hm := poly_lem_93 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have aux_sym_8921 : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold polySumDef_4
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have aux_sym_6647 : (h %ₘ polySumDef_4 c).map (wittRingHomEvalDef x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := aux_sym_8921
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [auxDef_5564, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, aux_sym_6647, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end AuxNs6835

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth}

theorem aeval_eq_lem_80 {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.aux_sym_257 l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  aeval_eq_of_mvpoly_lem_17 (𝒞.fld_2844 f) μ y

theorem witt_lem_52 (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (u : S) (z : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.aux_sym_257 l * z l) (P f) =
      u ^ (p * e + b) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_384 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.aux_sym_257 v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, witt_coeff_eq_of_prime_lem_3, ← pow_mul]
      simp
  have h := aeval_eq_of_mvpoly_lem_17 (hP.1 f).1 u
    (fun v : aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_384 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem coeff_of_witt_lem_2 (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.aux_decl_954 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (fun l => μ ^ 𝒞.aux_sym_257 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have aux_sym_2202 : (fun l => μ ^ 𝒞.aux_sym_257 l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.aux_sym_257 l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.aux_sym_257 l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [aux_sym_2202, witt_lem_52 hP f, (hP.2 S y hy).2 f _ ht]

theorem coeff_sum_of_witt_lem_3 (hP : 𝒞.wittMvpolyPrimeDef_6 p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.aux_decl_954 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.aux_sym_257 l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (fun l => μ ^ 𝒞.aux_sym_257 l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (fun l => μ ^ 𝒞.aux_sym_257 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f) :=
    fun f => coeff_of_witt_lem_2 hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have h_step_51736 : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [aeval_eq_lem_80] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have h_step_33565 : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [h_step_51736, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have aux_sym_6793 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have aux_sym_4295 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth y (P f₀) := by
    rw [← h_step_33565]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * aux_sym_4295 -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * aux_sym_6793

end Sections

end aux_sym_5167.aux_sym_6953.WittMvpolyNs10
