module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceSectionsNs

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

section General

theorem witt_subspace_eq_of_mvpoly_poly_lem_40 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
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

theorem witt_teichmuller_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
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
  have matrix_linear_mem_lem_1702 : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, matrix_linear_mem_lem_1702, ← h0, add_zero, mul_comm]

theorem witt_subspace_eq_lem_2398 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (detDef_34 c d h) = detDef_34 (c.map f) d (h.map f) := by
  unfold detDef_34 matrixDef_448 matrixCoeffDef_8
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem witt_subspace_eq_of_poly_inj_lem {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have coeff_ne_zero_of_val_lem : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots coeff_ne_zero_of_val_lem).2 (witt_subspace_prop_of_mvpoly_poly_lem_138 σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end General

section h_step_hyp_4684

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem witt_subspace_eq_lem_768 (a b : ι →₀ ℕ) :
    mvpolyPolyDef_1424 T (a + b) = mvpolyPolyDef_1424 T a + mvpolyPolyDef_1424 T b := by
  unfold mvpolyPolyDef_1424
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem witt_subspace_eq_zero_lem_20 {n : ι} (hn : ¬ T n) (k : ℕ) :
    mvpolyPolyDef_1424 T (Finsupp.single n k) = 0 := by
  unfold mvpolyPolyDef_1424
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem supp_exists_of_mvpoly_poly_lem_8 (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n D E).support) :
    ∃ m ∈ E.support, mvpolyPolyDef_1424 T' m' = mvpolyPolyDef_1424 T' m := by
  classical
  unfold combinatorics_graph_prop_of_mvpoly_poly_lem_138 at hm'
  obtain ⟨m, hm, h_lt_hyp_580⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset h_lt_hyp_580
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, witt_subspace_eq_lem_768, witt_subspace_eq_zero_lem_20 T' hn, add_zero]⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_434 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, mvpolyPolyDef_1424 T m ≤ D) :
    aeval x (combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have core_arithmetic_eq_lem_15176 : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [combinatorics_graph_prop_of_mvpoly_poly_lem_138, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have mvpoly_poly_tot_deg_le_lem_206 : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ mvpolyPolyDef_1424 T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, mvpolyPolyDef_1424, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [mvpoly_poly_tot_deg_le_lem_206]
  have hD' : x n ^ D * v ^ mvpolyPolyDef_1424 T m = x n ^ (D - mvpolyPolyDef_1424 T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, core_arithmetic_eq_lem_15176, one_pow, mul_one]
  rw [← hD']
  ring

end h_step_hyp_4684

section PolynomialRingsNs2322

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_subspace_not_lem_16 :
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true wittSubspaceDef_268) ∧
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false wittSubspaceDef_268) ∧
    (¬ absDef_244 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ absDef_244 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ absDef_244 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') wittSubspaceDef_268) := by
  simp [absDef_458, absDef_244, den, wittSubspaceDef_268]

theorem witt_subspace_not_lem_2 (t : SharpForm 𝒞 d₀ d') :
    (absDef_458 true t → ¬ absDef_458 false t) ∧ (absDef_458 true t → ¬ absDef_244 t) ∧
    (absDef_458 false t → ¬ absDef_244 t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [absDef_458, absDef_244]

theorem witt_subspace_prop_lem_210 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (t : SharpForm 𝒞 d₀ d') :
    ((if absDef_244 t then
        (if absDef_458 false t then
          (if absDef_458 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if absDef_458 true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x wittSubspaceDef_268)
      else
        (if absDef_458 false t then
          (if absDef_458 true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if absDef_458 true t then x t * Ring.inverse (x (den true)) else x t))) =
      wittDef_106 x t) ∧
    ((if absDef_458 true t then
        (if absDef_458 false t then
          (if absDef_244 t then x t * Ring.inverse (x wittSubspaceDef_268) else x t) *
            Ring.inverse (x (den false))
          else (if absDef_244 t then x t * Ring.inverse (x wittSubspaceDef_268) else x t)) *
            Ring.inverse (x (den true))
      else
        (if absDef_458 false t then
          (if absDef_244 t then x t * Ring.inverse (x wittSubspaceDef_268) else x t) *
            Ring.inverse (x (den false))
          else (if absDef_244 t then x t * Ring.inverse (x wittSubspaceDef_268) else x t))) =
      wittDef_106 x t) := by
  obtain ⟨h12, h13, h23⟩ := witt_subspace_not_lem_2 t
  unfold wittDef_106
  by_cases h1 : absDef_458 true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : absDef_458 false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : absDef_244 t <;> simp [h1, h2, h3]

theorem witt_subspace_eq_lem_3456 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    wittDef_36 x E = aeval (wittDef_106 x) E := by
  simp [wittDef_36, aeval_def, algebraMap_int_eq]

theorem witt_subspace_exists_lem_60 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268)) (E : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (wittSubspaceDef_208 E) = u * wittDef_36 x E := by
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, -, -, core_arithmetic_le_of_matrix_zmod_lem, -, -, -⟩ := witt_subspace_not_lem_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : SharpForm 𝒞 d₀ d' → Prop} [DecidablePred T] (n : SharpForm 𝒞 d₀ d')
      (F : mvpolyPolyDef_678 𝒞 d₀ d'), combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n F = combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n (F.support.sup (mvpolyPolyDef_1424 T)) F :=
    fun _ _ => rfl
  unfold wittSubspaceDef_208
  rw [hI, witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ (by simpa [linear_recurrence_eq_lem_486] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ (by simpa [linear_recurrence_eq_lem_320, core_arithmetic_le_of_matrix_zmod_lem] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, core_arithmetic_le_of_matrix_zmod_lem, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, witt_subspace_eq_lem_3456]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320, core_arithmetic_le_of_matrix_zmod_lem] using (witt_subspace_prop_lem_210 x t).1

theorem witt_eq_lem_220 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x wittSubspaceDef_268)) (E E' : mvpolyPolyDef_678 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (wittSubspaceDef_590 E E') = u * wittDef_36 x E ∧
      aeval x (wittSubspaceDef_590 E' E) = u * wittDef_36 x E' := by
  obtain ⟨-, -, -, -, linear_recurrence_eq_lem_372, -, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608, -⟩ := witt_subspace_not_lem_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : mvpolyPolyDef_678 𝒞 d₀ d'), aeval x (wittSubspaceDef_590 F F') =
      x wittSubspaceDef_268 ^ max (suppMvpolyPolyDef_2 absDef_244 F) (suppMvpolyPolyDef_2 absDef_244 F') *
      (x (den false) ^ max (suppMvpolyPolyDef_2 (absDef_458 false) F)
          (suppMvpolyPolyDef_2 (absDef_458 false) F') *
        (x (den true) ^ max (suppMvpolyPolyDef_2 (absDef_458 true) F)
          (suppMvpolyPolyDef_2 (absDef_458 true) F') * wittDef_36 x F)) := by
    intro F F'
    unfold wittSubspaceDef_590
    have h1 : ∀ m ∈ F.support, mvpolyPolyDef_1424 (absDef_458 true) m ≤
        max (suppMvpolyPolyDef_2 (absDef_458 true) F) (suppMvpolyPolyDef_2 (absDef_458 true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (combinatorics_graph_prop_of_mvpoly_poly_lem_138 (absDef_458 true) (den true)
        (max (suppMvpolyPolyDef_2 (absDef_458 true) F) (suppMvpolyPolyDef_2 (absDef_458 true) F'))
          F).support, mvpolyPolyDef_1424 (absDef_458 false) m ≤
        max (suppMvpolyPolyDef_2 (absDef_458 false) F)
          (suppMvpolyPolyDef_2 (absDef_458 false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := supp_exists_of_mvpoly_poly_lem_8 _ _ linear_recurrence_eq_lem_372 _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (combinatorics_graph_prop_of_mvpoly_poly_lem_138 (absDef_458 false) (den false)
        (max (suppMvpolyPolyDef_2 (absDef_458 false) F) (suppMvpolyPolyDef_2 (absDef_458 false) F'))
        (combinatorics_graph_prop_of_mvpoly_poly_lem_138 (absDef_458 true) (den true)
          (max (suppMvpolyPolyDef_2 (absDef_458 true) F) (suppMvpolyPolyDef_2 (absDef_458 true) F'))
            F)).support, mvpolyPolyDef_1424 absDef_244 m ≤
        max (suppMvpolyPolyDef_2 absDef_244 F) (suppMvpolyPolyDef_2 absDef_244 F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := supp_exists_of_mvpoly_poly_lem_8 _ _ core_arithmetic_eq_lem_21820 _ _ hm
      obtain ⟨m₀, hm₀, matrix_linear_eq_zero_lem_1192⟩ := supp_exists_of_mvpoly_poly_lem_8 _ _ core_arithmetic_eq_lem_17608 _ _ hm₁
      rw [he, matrix_linear_eq_zero_lem_1192]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ h₃ _ _ h3, witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ (by simpa [core_arithmetic_eq_lem_21820] using h₂) _ _ h2,
      witt_subspace_eq_of_mvpoly_poly_lem_434 _ _ _ (by simpa [core_arithmetic_eq_lem_17608, linear_recurrence_eq_lem_372] using h₁) _ _ h1, witt_subspace_eq_lem_3456]
    simp only [linear_recurrence_eq_lem_372, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [linear_recurrence_eq_lem_372, core_arithmetic_eq_lem_21820, core_arithmetic_eq_lem_17608] using (witt_subspace_prop_lem_210 x t).2))
  refine ⟨x wittSubspaceDef_268 ^ max (suppMvpolyPolyDef_2 absDef_244 E) (suppMvpolyPolyDef_2 absDef_244 E') *
      (x (den false) ^ max (suppMvpolyPolyDef_2 (absDef_458 false) E)
        (suppMvpolyPolyDef_2 (absDef_458 false) E') *
      x (den true) ^ max (suppMvpolyPolyDef_2 (absDef_458 true) E)
        (suppMvpolyPolyDef_2 (absDef_458 true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (suppMvpolyPolyDef_2 absDef_244 E'),
      max_comm (suppMvpolyPolyDef_2 (absDef_458 false) E'),
      max_comm (suppMvpolyPolyDef_2 (absDef_458 true) E')]
    ring

theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold polySumDef
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def wittPolyWittDef (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (wittDef_36 x))

theorem witt_subspace_eq_zero_of_witt_poly_lem (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, wittDef_36 x (polyDef_26 c h k) = 0)
    (hρ : ((polySumDef c).map (wittDef_36 x)).eval ρ = 0) : wittPolyWittDef x ρ h = 0 := by
  have hm := witt_subspace_prop_lem_532 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have IsPolyCoeffNatDegLePred6 : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold polySumDef
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have witt_subspace_eq_zero_lem_174 : (h %ₘ polySumDef c).map (wittDef_36 x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := IsPolyCoeffNatDegLePred6
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [wittPolyWittDef, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, witt_subspace_eq_zero_lem_174, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end PolynomialRingsNs2322

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth}

theorem witt_subspace_eq_lem_1760 {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  witt_subspace_eq_of_mvpoly_poly_lem_40 (𝒞.weighted_homog_eq_fld f) μ y

theorem witt_teichmuller_eq_lem_38 (hP : 𝒞.IsPrimePropPred4 p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (u : S) (z : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.mvpolyPolyIdealDef l * z l) (P f) =
      u ^ (p * e + b) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.mvpolyPolyIdealDef v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, witt_teichmuller_eq_of_prime_lem_4, ← pow_mul]
      simp
  have h := witt_subspace_eq_of_mvpoly_poly_lem_40 (hP.1 f).1 u
    (fun v : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem coeff_eq_of_witt_lem_16 (hP : 𝒞.IsPrimePropPred4 p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsWittSubspacePropPred52 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have matrix_linear_exists_lem_288 : (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.mvpolyPolyIdealDef l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.mvpolyPolyIdealDef l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [matrix_linear_exists_lem_288, witt_teichmuller_eq_lem_38 hP f, (hP.2 S y hy).2 f _ ht]

theorem coeff_sum_prop_of_witt_lem (hP : 𝒞.IsPrimePropPred4 p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsWittSubspacePropPred52 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (fun l => μ ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f) :=
    fun f => coeff_eq_of_witt_lem_16 hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have h_deriv_hyp_28 : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [witt_subspace_eq_lem_1760] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have h_le_hyp_9426 : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [h_deriv_hyp_28, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have artin_galois_eq_lem_6348 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have core_arithmetic_eq_of_matrix_lem_356 : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth y (P f₀) := by
    rw [← h_le_hyp_9426]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * core_arithmetic_eq_of_matrix_lem_356 -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * artin_galois_eq_lem_6348

end Sections

end Arithmetic2.AbelianHeights.WittSubspaceSectionsNs
