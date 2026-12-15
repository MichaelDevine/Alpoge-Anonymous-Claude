import Proofs.PolynomialRings.PolynomialRingsNsArtinGaloisNs56
import Proofs.PolynomialRings.PolynomialRingsNsPolynomialRingsEq

namespace PolynomialRingsNs.SchemesCurvesNs116
open MvPolynomial NumberField Height Filter
noncomputable section
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (σ : ArtinGaloisNs56 U Φ) (t : Φ)

def PolynomialRingsNs1928 (P : ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], ℕ → FinitePlace K → Prop) : Prop :=
  ∃ G' : Finset Φ, ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], (∀ g ∈ G', g ∈ σ.polynomialRingsDef_34 K) →
    ∃ T₁ : Finset (FinitePlace K), ∀ᶠ n in U, ∀ w ∉ T₁, w (σ.core_arithmetic_eq_lem_4396 K n t) ≤ 1 → P K n w

variable {σ t} {P Q : ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], ℕ → FinitePlace K → Prop}

theorem PolynomialRingsNs1928.mono (h : PolynomialRingsNs1928 σ t P) (hPQ : ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K] n w, P K n w → Q K n w) : PolynomialRingsNs1928 σ t Q :=
  h.imp fun _ h K _ hK => (h K hK).imp fun _ h => h.mono fun n h w hw hi => hPQ K n w (h w hw hi)

theorem tensor_liouville_eq_of_fin_place_lem {ι : Type} [Finite ι] {P : ι → ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], ℕ → FinitePlace K → Prop}
    (h : ∀ i, PolynomialRingsNs1928 σ t (P i)) : PolynomialRingsNs1928 σ t fun K _ n w => ∀ i, P i K n w := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  refine ⟨Finset.univ.biUnion G, fun K _ hK => ?_⟩
  choose T hT using fun i => hG i K fun g hg => hK g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩)
  exact ⟨Finset.univ.biUnion T, (eventually_all.2 hT).mono fun n h w hw hi i =>
    h i w (fun h' => hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)) hi⟩

theorem PolynomialRingsNs1928.core_arithmetic_eq_lem_264 (h : PolynomialRingsNs1928 σ t P) (h' : PolynomialRingsNs1928 σ t Q) : PolynomialRingsNs1928 σ t fun K _ n w => P K n w ∧ Q K n w := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨G ∪ G', fun K _ hK => ?_⟩
  obtain ⟨T, hT⟩ := hG K fun g hg => hK g (Finset.mem_union_left _ hg)
  obtain ⟨T', hT'⟩ := hG' K fun g hg => hK g (Finset.mem_union_right _ hg)
  exact ⟨T ∪ T', (hT.and hT').mono fun n h w hw hi => ⟨h.1 w (fun e => hw (Finset.mem_union_left _ e)) hi,
    h.2 w (fun e => hw (Finset.mem_union_right _ e)) hi⟩⟩

theorem tensor_liouville_eq_of_mvpoly_poly_lem_2 {ι : Type} [Fintype ι] (y : ι → Φ) (A B : MvPolynomial ι ℤ) (h : aeval y A = aeval y B) :
    PolynomialRingsNs1928 σ t fun K _ n _ => aeval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) A = aeval (fun i => σ.core_arithmetic_eq_lem_4396 K n (y i)) B := by
  classical
  refine ⟨Finset.univ.image y, fun K _ hK => ⟨∅, ?_⟩⟩
  have hy := fun i => hK _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  exact ((σ.polynomial_rings_eventually_of_mvpoly_poly_lem_4 y hy A).and (σ.polynomial_rings_eventually_of_mvpoly_poly_lem_4 y hy B)).mono fun n hn _ _ _ =>
    hn.1.symm.trans ((congrArg (σ.core_arithmetic_eq_lem_4396 K n) h).trans hn.2)

theorem tensor_liouville_eventually_lem_68 (σ : ArtinGaloisNs56 U Φ) (K : Subfield ArtinGaloisStruct462) (c : ArtinGaloisStruct462) :
    ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n (algebraMap ArtinGaloisStruct462 Φ c) = ideal_prime_eq_zero_lem K c := (σ.const c).mono fun _ h => congrArg (ideal_prime_eq_zero_lem K) h

theorem fin_place_le_lem_24 {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ T : Finset (FinitePlace K), ∀ w ∉ T, w c ≤ 1 := by
  by_cases h : c = 0
  · exact ⟨∅, fun w _ => by rw [h, map_zero]; exact zero_le_one⟩
  · exact ⟨(fin_place_log_height_abs_exists_lem h).toFinset, fun w hw => (not_not.1 ((fin_place_log_height_abs_exists_lem h).mem_toFinset.not.1 hw)).le⟩

theorem abs_le_lem_2310 {g : Φ} (hg : g ∈ Algebra.adjoin ArtinGaloisStruct462 {t}) : PolynomialRingsNs1928 σ t fun K _ n w => w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ 1 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun K _ _ => ⟨∅, .of_forall fun n w _ h => Set.mem_singleton_iff.1 hx ▸ h⟩⟩
  | algebraMap c =>
    refine ⟨∅, fun K _ _ => (fin_place_le_lem_24 (ideal_prime_eq_zero_lem K c)).imp fun T hT => (tensor_liouville_eventually_lem_68 σ K c).mono fun n h w hw _ => ?_⟩
    beta_reduce
    rw [h]
    exact hT w hw
  | add x y _ _ hx hy =>
    refine ((hx.core_arithmetic_eq_lem_264 hy).core_arithmetic_eq_lem_264 (tensor_liouville_eq_of_mvpoly_poly_lem_2 ![x, y, x + y] (X 2) (X 0 + X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.core_arithmetic_eq_lem_4396 K n (x + y) = σ.core_arithmetic_eq_lem_4396 K n x + σ.core_arithmetic_eq_lem_4396 K n y := by simpa using h.2
    rw [e]
    exact (w.add_le _ _).trans (max_le h.1.1 h.1.2)
  | mul x y _ _ hx hy =>
    refine ((hx.core_arithmetic_eq_lem_264 hy).core_arithmetic_eq_lem_264 (tensor_liouville_eq_of_mvpoly_poly_lem_2 ![x, y, x * y] (X 2) (X 0 * X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.core_arithmetic_eq_lem_4396 K n (x * y) = σ.core_arithmetic_eq_lem_4396 K n x * σ.core_arithmetic_eq_lem_4396 K n y := by simpa using h.2
    rw [e, map_mul]
    exact mul_le_one₀ h.1.1 (apply_nonneg _ _) h.1.2

theorem sum_lt_lem_146 {K ι : Type} [Field K] [NumberField K] (w : FinitePlace K) (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (fun x => w x < c) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by rwa [map_zero]) h

theorem tensor_liouville_le_lem_100 {g : Φ} (hg : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 {t}) g) :
    PolynomialRingsNs1928 σ t fun K _ n w => w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at h0
  refine ((tensor_liouville_eq_of_fin_place_lem fun i : Fin p.natDegree => abs_le_lem_2310 (σ := σ) (p.coeff i).2).core_arithmetic_eq_lem_264
    (tensor_liouville_eq_of_mvpoly_poly_lem_2 (fun o : Option (Fin p.natDegree) => o.elim g fun i => (p.coeff i : Φ)) (-X none ^ p.natDegree)
      (∑ i : Fin p.natDegree, X (some i) * X none ^ (i : ℕ)) ?_)).mono fun K _ n w h => not_lt.1 fun hlt => ?_
  · simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some]
    exact neg_eq_of_add_eq_zero_left h0
  · have e := h.2
    simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some] at e
    have := sum_lt_lem_146 w Finset.univ (fun i : Fin p.natDegree => σ.core_arithmetic_eq_lem_4396 K n (p.coeff i) * σ.core_arithmetic_eq_lem_4396 K n g ^ (i : ℕ))
      (pow_pos (zero_lt_one.trans hlt) p.natDegree) fun i _ => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (by positivity) (h.1 i)).trans_lt (pow_lt_pow_right₀ hlt i.2)
    rw [← e, map_neg_eq_map, map_pow] at this
    exact lt_irrefl _ this

variable [MatrixLinearNs232 ArtinGaloisStruct462 Φ] (ht : Transcendental ArtinGaloisStruct462 t)
include ht

theorem polynomial_rings_iff_lem_318 {f : Φ} (hf : f ≠ 0) (Z : Finset (Place ArtinGaloisStruct462 Φ)) (IsConvexMeasureExistsPred82 : ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 f 1 → v ∈ Z)
    {κ : Type} [Finite κ] (γ : Z → κ → Φ) (h0 : ∀ z k, ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 (γ z k) 0)
    (h1 : ∀ (z : Z) k, z.1.ArtinGaloisNs3068 (γ z k) 1) :
    PolynomialRingsNs1928 σ t fun K _ n w => w (σ.core_arithmetic_eq_lem_4396 K n f) < 1 → ∃ z, ∀ k, w (σ.core_arithmetic_eq_lem_4396 K n (γ z k)) < 1 := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le fun z : Z => (z.1.nat_deg_exists_lem f).toNat
  have key : ∀ ch : Z → κ, PolynomialRingsNs1928 σ t fun K _ n w => w (σ.core_arithmetic_eq_lem_4396 K n f) < 1 → ∃ z, w (σ.core_arithmetic_eq_lem_4396 K n (γ z (ch z))) < 1 := fun ch => by
    have hb : IsIntegral (Algebra.adjoin ArtinGaloisStruct462 {t}) ((∏ z, γ z (ch z)) ^ N * f⁻¹) := (artin_galois_mem_lem_652 ht _).2 fun v core_arithmetic_eq_lem_15176 => by
      have h2 := v.artin_galois_iff_lem_220 f⁻¹
      rw [Place.artin_galois_eq_lem_9850] at h2
      by_cases h_mem_hyp_1520 : v ∈ Z
      · have h3 := Place.ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (v := v) (s := Finset.univ) (u := fun z => γ z (ch z))
          (n := fun z : Z => if z = ⟨v, h_mem_hyp_1520⟩ then 1 else 0) fun z _ => by
            beta_reduce
            split_ifs with e
            · subst e
              exact h1 ⟨v, h_mem_hyp_1520⟩ _
            · exact h0 _ _ v core_arithmetic_eq_lem_15176
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
        have h4 : (v.nat_deg_exists_lem f).toNat ≤ N := hN ⟨v, h_mem_hyp_1520⟩
        exact ((h3.pow N).mul h2).mono (by omega)
      · have h3 := Place.ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (v := v) (s := Finset.univ) (u := fun z => γ z (ch z)) (n := fun _ => 0)
          fun z _ => h0 _ _ v core_arithmetic_eq_lem_15176
        have h4 := mt (v.artin_galois_iff_lem_16 hf).2 (mt (IsConvexMeasureExistsPred82 v) h_mem_hyp_1520)
        rw [Finset.sum_const_zero] at h3
        exact ((h3.pow N).mul h2).mono (by omega)
    refine ((tensor_liouville_le_lem_100 hb).core_arithmetic_eq_lem_264 (tensor_liouville_eq_of_mvpoly_poly_lem_2 (Sum.elim (fun z => γ z (ch z)) ![f, (∏ z, γ z (ch z)) ^ N * f⁻¹])
      ((∏ z : Z, X (.inl z)) ^ N) (X (.inr 1) * X (.inr 0)) (by simp [hf]))).mono fun K _ n w h hlt => ?_
    have e := congrArg w h.2
    simp only [map_pow, map_prod, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at e
    by_contra hno
    refine (mul_lt_one_of_nonneg_of_lt_one_right h.1 (apply_nonneg _ _) hlt).not_ge (e ▸ one_le_pow₀ ?_)
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun z _ => not_lt.1 fun h => hno ⟨z, h⟩
  refine (tensor_liouville_eq_of_fin_place_lem key).mono fun K _ n w h hlt => by_contra fun hno => ?_
  push Not at hno
  choose ch hch using hno
  obtain ⟨z, hz⟩ := h ch hlt
  exact hz.not_ge (hch z)

theorem tensor_liouville_le_lem_42 {f : Φ} (hf : f ≠ 0) (Z : Finset (Place ArtinGaloisStruct462 Φ)) (IsConvexMeasureExistsPred82 : ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 f 1 → v ∈ Z)
    (h_eq_hyp_2662 : ∀ v ∈ Z, v.ArtinGaloisNs3068 t 0) (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 g 0) :
    PolynomialRingsNs1928 σ t fun K _ n w => w (σ.core_arithmetic_eq_lem_4396 K n f) < 1 →
      ∃ v ∈ Z, ∀ g ∈ G, ∀ M : ℕ, v.ArtinGaloisNs3068 g M → w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ M := by
  have hτ : ∀ z : Z, ∃ τ, IsIntegral (Algebra.adjoin ArtinGaloisStruct462 {t}) τ ∧ z.1.ArtinGaloisNs3068 τ 1 ∧ ¬ z.1.ArtinGaloisNs3068 τ 2 := fun z => by
    have h1 : z.1.ArtinGaloisNs3068 z.1.deriv_norm_eventually_lem 1 := (z.1.artin_galois_iff_lem_16 z.1.artin_galois_ne_zero_lem_320).2 z.1.artin_galois_eq_zero_lem_734.ge
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.matrix_linear_eq_lem_4940 ht (h_eq_hyp_2662 _ z.2) (h1.mono zero_le_one)
    refine ⟨b, hb, e ▸ h1.mul ((artin_galois_mem_lem_652 ht s).1 hs _ (h_eq_hyp_2662 _ z.2)), fun h => ?_⟩
    have h2 := h.core_arithmetic_prop_lem_12 (h1.mul hs1)
    rw [← e, ← mul_sub, sub_sub_cancel, mul_one, z.1.artin_galois_iff_lem_16 z.1.artin_galois_ne_zero_lem_320, z.1.artin_galois_eq_zero_lem_734] at h2
    omega
  choose τ h_le_hyp_8702 hτ1 hτ2 using hτ
  have hfr : ∀ (z : Z) (g : G), ∃ b s, IsIntegral (Algebra.adjoin ArtinGaloisStruct462 {t}) b ∧ IsIntegral (Algebra.adjoin ArtinGaloisStruct462 {t}) s ∧
      z.1.ArtinGaloisNs3068 (s - 1) 1 ∧ g * s = b * τ z ^ (z.1.nat_deg_exists_lem g).toNat := fun z g => by
    have h0 : τ z ≠ 0 := fun e => hτ2 z (e ▸ z.1.matrix_linear_eq_lem_12404 _)
    have h1 : z.1.ArtinGaloisNs3068 (τ z)⁻¹ (-1) := (z.1.artin_galois_iff_lem_16 (inv_ne_zero h0)).2 (by
      have := mt (z.1.artin_galois_iff_lem_16 h0).2 (hτ2 z)
      rw [Place.artin_galois_eq_lem_9850]
      omega)
    have h2 : z.1.ArtinGaloisNs3068 g (z.1.nat_deg_exists_lem g).toNat := z.1.artin_galois_iff_lem_442.2 ((z.1.artin_galois_iff_lem_442.1 (hG g g.2 _ (h_eq_hyp_2662 _ z.2))).imp_right fun h => by
      omega)
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.matrix_linear_eq_lem_4940 ht (h_eq_hyp_2662 _ z.2) ((h2.mul (h1.pow (z.1.nat_deg_exists_lem g).toNat)).mono (by omega))
    refine ⟨b, s, hb, hs, hs1, ?_⟩
    rw [← e, mul_right_comm, mul_assoc g.1, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
  choose b s hb hs hs1 e using hfr
  refine (((polynomial_rings_iff_lem_318 (σ := σ) ht hf Z IsConvexMeasureExistsPred82 (fun z (o : Option G) => o.elim (τ z) fun g => s z g - 1) ?_ ?_).core_arithmetic_eq_lem_264
    (tensor_liouville_eq_of_mvpoly_poly_lem_2 ![(0 : Φ)] (X 0) 0 (by simp))).core_arithmetic_eq_lem_264 ((tensor_liouville_eq_of_fin_place_lem fun z => tensor_liouville_eq_of_fin_place_lem fun g => tensor_liouville_le_lem_100 (hb z g)).core_arithmetic_eq_lem_264
    (tensor_liouville_eq_of_fin_place_lem fun z => tensor_liouville_eq_of_fin_place_lem fun g : G => tensor_liouville_eq_of_mvpoly_poly_lem_2 ![g.1, s z g - 1, b z g, τ z] (X 0 * (X 1 + 1))
      (X 2 * X 3 ^ (z.1.nat_deg_exists_lem g).toNat) (by simpa using e z g)))).mono fun K _ n w h hlt => ?_
  · rintro z (_ | g) v core_arithmetic_eq_lem_15176
    exacts [(artin_galois_mem_lem_652 ht _).1 (h_le_hyp_8702 z) v core_arithmetic_eq_lem_15176, ((artin_galois_mem_lem_652 ht _).1 (hs z g) v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 v.matrix_linear_eq_lem_7612]
  · rintro z (_ | g)
    exacts [hτ1 z, hs1 z g]
  obtain ⟨z, hz⟩ := h.1.1 hlt
  have hN := prime_spectrum_fin_place_ideal_le_lem_2 w
  refine ⟨z, z.2, fun g hg M hM => ?_⟩
  rcases z.1.artin_galois_iff_lem_442.1 hM with rfl | hM
  · have : σ.core_arithmetic_eq_lem_4396 K n 0 = 0 := by simpa using h.1.2
    rw [this, map_zero]
    positivity
  have e1 := congrArg w (h.2.2 z ⟨g, hg⟩)
  simp only [map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val] at e1
  have e2 : 1 ≤ w (σ.core_arithmetic_eq_lem_4396 K n (s z ⟨g, hg⟩ - 1) + 1) := by
    have := w.add_le (σ.core_arithmetic_eq_lem_4396 K n (s z ⟨g, hg⟩ - 1) + 1) (-σ.core_arithmetic_eq_lem_4396 K n (s z ⟨g, hg⟩ - 1))
    rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at this
    exact (le_max_iff.1 this).resolve_right (hz (some ⟨g, hg⟩)).not_ge
  calc w (σ.core_arithmetic_eq_lem_4396 K n g) ≤ _ := le_mul_of_one_le_right (apply_nonneg _ _) e2
    _ = _ := e1
    _ ≤ w (σ.core_arithmetic_eq_lem_4396 K n (τ z)) ^ (z.1.nat_deg_exists_lem g).toNat := mul_le_of_le_one_left (by positivity) (h.2.1 z ⟨g, hg⟩)
    _ ≤ (norm_integral_eq_of_measurable_lem w)⁻¹ ^ (z.1.nat_deg_exists_lem g).toNat := pow_le_pow_left₀ (apply_nonneg _ _) (witt_subspace_le_of_fin_place_lem_28 w (hz none)) _
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN.le) (by omega)

omit [MatrixLinearNs232 ArtinGaloisStruct462 Φ] ht in
theorem log_height_sum_le_lem_28 {K κ : Type} [Field K] [NumberField K] [Fintype κ] (a : ℕ) (c : Fin (a + 1) × κ → K) :
    ∃ C : ℝ, ∀ (x : K) (ω : κ → K),
      logHeight₁ (∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2)) ≤ a * logHeight₁ x + ∑ j, logHeight₁ (ω j) + C := by
  obtain ⟨C₁, h1⟩ := logHeight_eval_le' (K := K) (N := a)
    (p := fun i : Fin (a + 1) => (X 0 ^ (i : ℕ) * X 1 ^ (a - i) : MvPolynomial (Fin 2) K)) fun i => by
      have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (a - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)] at this
  obtain ⟨C₂, h2⟩ := logHeight_eval_le' (K := K) (N := 1)
    (p := ![∑ p, C (c p) * X (p.1, some p.2), (X (0, none) : MvPolynomial (Fin (a + 1) × Option κ) K)])
    (Fin.forall_fin_two.2 ⟨IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _, isHomogeneous_X _ _⟩)
  refine ⟨C₁ + C₂, fun x ω => ?_⟩
  have e1 := h1 ![x, 1]
  have e2 := h2 fun p => x ^ (p.1 : ℕ) * p.2.elim 1 ω
  have matrix_linear_eq_lem_9940 := log_height_sum_le_lem_6 (fun o : Option κ => o.elim 1 ω) (j := none) one_ne_zero
  have matrix_linear_eq_lem_662 : (fun j => eval (fun p : Fin (a + 1) × Option κ => x ^ (p.1 : ℕ) * p.2.elim 1 ω)
      (![∑ p, C (c p) * X (p.1, some p.2), X (0, none)] j)) = ![∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2), 1] := by
    funext j
    fin_cases j <;> simp
  rw [matrix_linear_eq_lem_662, ← logHeight₁_eq_logHeight, logHeight_fun_mul_eq (x := fun i : Fin (a + 1) => x ^ (i : ℕ))
    (fun h => by simpa using congrFun h 0) (y := fun o : Option κ => o.elim 1 ω) fun h => by simpa using congrFun h none]
    at e2
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val, one_pow, mul_one, ← logHeight₁_eq_logHeight] at e1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, div_one, logHeight₁_one, zero_add] at matrix_linear_eq_lem_9940
  push_cast at e2
  linarith

theorem prime_exists_lem_6 : ∃ c : ℝ, ∀ (S : Finset (Place ArtinGaloisStruct462 Φ)) (M : ℕ), (∀ v ∈ S, v.ArtinGaloisNs3068 t 0) → ∃ (A : Φ) (G' : Finset Φ),
    (∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → v.ArtinGaloisNs3068 A 0) ∧ (∀ v ∈ S, v.ArtinGaloisNs3068 A M) ∧
    ∀ (K : Subfield ArtinGaloisStruct462) [NumberField K], (∀ g ∈ G', g ∈ σ.polynomialRingsDef_34 K) → ∃ C : ℝ, ∀ᶠ n in U, σ.core_arithmetic_eq_lem_4396 K n A ≠ 0 ∧
      logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n A) ≤ (M * (S.card / deg_ne_lem ArtinGaloisStruct462 t) + c) * logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t) + C := by
  classical
  obtain ⟨ω, hω, hli⟩ := matrix_linear_eq_of_lin_indep_lem_42 ht
  choose c G hc using fun j => σ.polynomial_rings_le_lem ht (ω j)
  refine ⟨∑ j, c j, fun S M hS => ?_⟩
  have hδ := matrix_linear_lt_lem_2 ht
  have hm : ∀ v : Place ArtinGaloisStruct462 Φ, v.ArtinGaloisNs3068 t 0 → ∀ p : Fin (M * S.card / deg_ne_lem ArtinGaloisStruct462 t + 1) × Fin (deg_ne_lem ArtinGaloisStruct462 t),
      v.ArtinGaloisNs3068 (t ^ (p.1 : ℕ) * ω p.2) 0 := fun v core_arithmetic_eq_lem_15176 p => by
    simpa using (core_arithmetic_eq_lem_15176.pow p.1).mul ((artin_galois_mem_lem_652 ht _).1 (hω p.2) v core_arithmetic_eq_lem_15176)
  obtain ⟨e, he0, he⟩ := sum_ne_zero_of_card_lem_4 _ S M (fun v core_arithmetic_eq_lem_15176 => hm v (hS v core_arithmetic_eq_lem_15176)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm _ (deg_ne_lem ArtinGaloisStruct462 t)]
    exact Nat.lt_mul_div_succ _ hδ)
  have ha : ((M * S.card / deg_ne_lem ArtinGaloisStruct462 t : ℕ) : ℝ) ≤ M * (S.card / deg_ne_lem ArtinGaloisStruct462 t) := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  generalize M * S.card / deg_ne_lem ArtinGaloisStruct462 t = a at hm e he0 he ha
  have h_ne_zero_hyp_1368 : ∑ p : Fin (a + 1) × Fin (deg_ne_lem ArtinGaloisStruct462 t), e p • (t ^ (p.1 : ℕ) * ω p.2) ≠ 0 := fun h =>
    he0 (funext (Fintype.linearIndependent_iff.1 (hli.comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)) e h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p : Fin (a + 1) × Fin (deg_ne_lem ArtinGaloisStruct462 t), e p • (t ^ (p.1 : ℕ) * ω p.2) := ⟨_, rfl⟩
  let y : (Fin (a + 1) × Fin (deg_ne_lem ArtinGaloisStruct462 t)) ⊕ Option (Fin (deg_ne_lem ArtinGaloisStruct462 t)) → Φ :=
    Sum.elim (fun p => algebraMap ArtinGaloisStruct462 Φ (e p)) fun o => o.elim t ω
  refine ⟨A, insert A (Finset.univ.image y ∪ Finset.univ.biUnion G),
    fun v core_arithmetic_eq_lem_15176 => hA ▸ Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun p _ => (hm v core_arithmetic_eq_lem_15176 p).smul _, hA ▸ he, fun K _ hK => ?_⟩
  obtain ⟨C, hC⟩ := log_height_sum_le_lem_28 a fun p => ideal_prime_eq_zero_lem K (e p)
  have h1 := σ.polynomial_rings_eventually_of_mvpoly_poly_lem_4 y (fun i => hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem y (Finset.mem_univ i)))))
    (∑ p, X (.inl p) * (X (.inr none) ^ (p.1 : ℕ) * X (.inr (some p.2))))
  have h2 := eventually_all.2 fun j => hc j K fun g hg => hK g (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hg⟩)))
  have h3 : ∀ᶠ n in U, σ.val n A ∈ K := hK A (Finset.mem_insert_self _ _)
  simp only [map_sum, map_mul, map_pow, aeval_X, y, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    ← Algebra.smul_def, ← hA] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, h3, σ.polynomial_rings_ne_zero_lem_4 (hA ▸ h_ne_zero_hyp_1368 : A ≠ 0), eventually_all.2 fun p => tensor_liouville_eventually_lem_68 σ K (e p)]
    with n e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308
  refine ⟨fun h => matrix_linear_eq_lem_662 ((polynomial_rings_eq_lem_5984 matrix_linear_eq_lem_9940).symm.trans (congrArg Subtype.val h)), ?_⟩
  have core_arithmetic_eq_lem_18972 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  have h_eq_hyp_5750 := mul_le_mul_of_nonneg_right ha (zero_le_logHeight₁ (σ.core_arithmetic_eq_lem_4396 K n t))
  have witt_subspace_eq_lem_2668 := hC (σ.core_arithmetic_eq_lem_4396 K n t) fun j => σ.core_arithmetic_eq_lem_4396 K n (ω j)
  rw [← Finset.sum_mul] at core_arithmetic_eq_lem_18972
  simp only [matrix_linear_eq_lem_8308] at e1
  rw [e1]
  linarith

end
end PolynomialRingsNs.SchemesCurvesNs116
