import Proofs.ArtinGalois.ArtinGaloisNs2428ArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042.ArtinGaloisNs2428
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : ArtinGaloisNs1976 k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem polynomial_rings_le_of_surj_lem {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem polynomial_rings_le_lem_1046 (h : S.ArtinGaloisNs2186 x) : mvpoly_poly_eq_lem_4 k (Set.range (S.matrix_linear_exists_lem_20 x)) = mvpoly_poly_eq_lem_4 k (Set.range x) := by
  have hle : S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 x) ≤ S.polynomialRingsDef_528 x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (complex_analytic_mem_of_ideal_lem x 1 i))
  have h1 : Algebra.IsAlgebraic (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.polynomial_rings_eq_lem_5718 h i).isAlgebraic).isIntegral
  exact artin_galois_eq_lem_5814 k (S.polynomialRingsDef_528 (S.matrix_linear_exists_lem_20 x)) (extendScalars hle)

theorem ideal_prime_lt_lem (S : ArtinGaloisNs1976 k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.ArtinGaloisNs28 D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := mvpoly_poly_ne_zero_lem_8 h1
    have := polynomial_rings_le_lem_1046 (S := S) (x := z) h2
    rw [← (mvpoly_poly_eq_lem_292 _).2, ← (mvpoly_poly_eq_lem_292 _).1, ← (mvpoly_poly_eq_lem_292 _).2, ← (mvpoly_poly_eq_lem_292 _).1, S.artin_galois_le_lem_2412, hd, hd] at this
    exact_mod_cast this
  · rw [ArtinGaloisNs1976.ArtinGaloisNs28, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := polynomial_rings_le_of_surj_lem (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem polynomial_rings_eq_lem_7296 (hS : S.ArtinGaloisNs2378) {π : ℕ} (hπ : 0 < π) : ∃ c : TensorLiouvilleNs46 S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.core_arithmetic_eq_lem_236 (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.PolynomialRingsStruct162 π hπ
  obtain ⟨dim, hd⟩ := ideal_prime_lt_lem S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (prime_iff_lem_46 h1 h2 l).1 (prime_iff_lem_46 h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.core_arithmetic_eq_lem_236 (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (artin_galois_le_of_prime_lem_26 hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.polynomial_rings_le_of_ideal_prime_lem hS h1 h2 h3 h4 (artin_galois_le_of_prime_lem_26 hS _ h1 h3).1 (artin_galois_le_of_prime_lem_26 hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, artin_galois_eq_lem_4696]
  · rw [zero_mul]; exact (artin_galois_eq_of_prime_lem_128 hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (artin_galois_eq_of_prime_lem_128 hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (artin_galois_le_of_prime_lem_26 hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.ideal_prime_le_lem_10 hS h1 h2 (artin_galois_le_of_prime_lem_26 hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => (artin_galois_le_of_prime_lem_26 hS _ mvpoly_poly_eq_lem_1986 (h2.trans polynomial_rings_eq_lem_4406)).2.2.2 _ (a2 D' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)⟩
  · rw [e]; exact hd' π D h1 h2
theorem polynomial_rings_eq_lem_3860 (h : S.ArtinGaloisNs28 D) (h' : S.ArtinGaloisNs28 D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := ideal_prime_lt_lem S
  by_contra coeff_ne_zero_of_val_lem
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem)
  omega
theorem polynomial_rings_ne_zero_lem_374 (hS : S.ArtinGaloisNs2378) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.prod_eq_zero_of_coeff_lem
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.polynomialRingsDef_528 w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (abs_eq_lem_478 (polynomial_rings_eq_lem_3632 hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n) 
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem polynomial_rings_eq_of_val_lem_16 [IsAlgClosed Ω] (hS : S.ArtinGaloisNs2378) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.GeneralPosition x) (l : ℕ)
    (hl : τ ∘ S.matrix_linear_exists_lem_20^[l] x = S.matrix_linear_exists_lem_20^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.polynomial_rings_iff_lem_516 (polynomial_rings_eq_lem_3632 h)).2 h
    have h1 := ih hg hl
    have hf := S.abs_eq_lem_744 1 (S.matrix_linear_exists_lem_20 x)
    have hc := S.ncard_abs_eq_lem_10 hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.matrix_linear_exists_lem_20 x = S.matrix_linear_exists_lem_20 x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, coeff_ne_zero_of_val_lem, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨matrix_linear_iff_of_ideal_lem_6 (polynomial_rings_eq_lem_3632 h) _, (abs_eq_lem_1366 _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha coeff_ne_zero_of_val_lem.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine artin_galois_eq_of_val_lem_8 hV τ hτ (polynomial_rings_ne_zero_lem_374 hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem polynomial_rings_exists_lem_832 (h : S.ArtinGaloisNs28 D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.prod_eq_zero_of_coeff_lem
  have h1 := h.2.2
  rw [← e, ← hw, (mvpoly_poly_eq_lem_292 w).1, (mvpoly_poly_eq_lem_292 w).2, (S.prime_iff_lem_2 (polynomial_rings_eq_lem_3632 hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem artin_galois_exists_lem_6 {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.ArtinGaloisNs28 D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := polynomial_rings_exists_lem_832 (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem abs_eq_lem_1064 (h : S.ArtinGaloisNs28 D) (l : ℕ) :
    {D' | S.ArtinGaloisNs28 D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.ArtinGaloisNs28 D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := polynomial_rings_exists_lem_832 h
    refine (S.abs_mem_lem_112 (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← artin_galois_eq_lem_4696 S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := mvpoly_poly_ne_zero_lem_8 h1.1
      obtain ⟨w, h3, rfl⟩ := S.combinatorics_graph_eq_lem_462 (z := z) h1.2.1
      rw [S.artin_galois_le_lem_2412] at h1 h2
      exact ⟨polyIdealPrimeDef k w, (S.polynomial_rings_iff_of_ideal_prime_lem (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem polynomial_rings_finite_lem_22 [IsAlgClosed Ω] (hS : S.ArtinGaloisNs2378) (h_step_hyp_61992 : S.WittSubspaceNs1056 Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.GeneralPosition x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : mvpoly_poly_eq_lem_4 E (Set.range x) = m) {u : Fin m → S.ι} (hu : IsMvpolyPolyCoeffLtPred6 V E (x ∘ u)) :
    (S.IsAbsExistsPred110 E V x).Finite := by
  have ha := artin_galois_prop_lem_2070 hu hm (h_step_hyp_61992 x h)
  have hg : ∀ w ∈ S.IsAbsExistsPred110 E V x, S.GeneralPosition w := fun w hw => (combinatorics_graph_eq_lem_760 le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.IsAbsExistsPred110 E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ deriv_eq_lem_6 k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := combinatorics_graph_mem_lem_38 E hw.1.symm (h_step_hyp_61992 x h) (h_step_hyp_61992 w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := artin_galois_eq_lem_3078 hV ha ρ (val_lt_lem_260 hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := val_exists_lem_130 hu (fun a => hx _) ha a
    have polynomial_rings_eq_lem_3516 : V.valuation θ ≠ 0 := by rw [← polynomial_rings_eq_lem_4406]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, polynomial_rings_eq_lem_4406, div_self polynomial_rings_eq_lem_3516]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) mvpoly_poly_eq_lem_1986), h1 θ mvpoly_poly_eq_lem_1986, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 polynomial_rings_eq_lem_3516), ← polynomial_rings_eq_lem_4406] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((polynomial_rings_exists_of_mvpoly_poly_lem_86 _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine polynomial_rings_eq_of_val_lem_16 hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have matrix_linear_eq_lem_4104 : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have mvpoly_poly_eq_lem_1986 := h1 w' hw' b matrix_linear_eq_lem_4104
    have := V.valuation.map_sub_lt (h1 w hw b matrix_linear_eq_lem_4104) mvpoly_poly_eq_lem_1986
    rw [V.valuation.map_eq_of_sub_lt mvpoly_poly_eq_lem_1986]
    simpa using this
  · rw [← abs_eq_lem_1366, e1, (artin_galois_subset_lem_36 (Nat.le_add_right l l') hl).2.1, (artin_galois_subset_lem_36 (Nat.le_add_left l' l) hl').2.1]
theorem matrix_linear_ne_zero_lem_412 [IsAlgClosed Ω] (hS : S.ArtinGaloisNs2378) (h : S.PolynomialRingsNs34 y y') {b : ℤ} (hc : IsMvpolyPolyPropPred34 O (y b) D) (hc' : IsMvpolyPolyPropPred34 O (y' b) D')
    (hD : S.ArtinGaloisNs28 D) (hD' : S.ArtinGaloisNs28 D') (hf : S.WittSubspaceNs64 S.CoreArithmeticNs3006 D') (hu : ∃ u, S.CoreArithmeticPointsNs (S.push^[u] D)) :
    ∃ u, S.CoreArithmeticPointsNs (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := exp_le_of_measurable_lem h b
  have h1 : ∀ t, S.core_arithmetic_eq_lem_236 t D' = 1 := fun t => by
    induction t with
    | zero => exact (artin_galois_eq_of_prime_lem_128 hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := prime_iff_lem_46 hD'.1 hD'.2.1 t
      rw [(artin_galois_eq_of_prime_lem_128 hS hD'.1 hD'.2.1 t 1).1, ih, (artin_galois_le_of_prime_lem_26 hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, -, matrix_linear_le_lem_512, -⟩ := S.val_exists_lem_134 hS (h.val_fld_2856.1 b) hD hc (artin_galois_le_of_prime_lem_26 hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, -, a, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ :=
    S.val_exists_lem_134 hS (h.val_fld_5460.1 b) hD' hc' (artin_galois_le_of_prime_lem_26 hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at core_arithmetic_eq_lem_8902
  rw [hl _ (by omega)] at polynomial_rings_eq_lem_2634
  obtain ⟨c, c1, c2⟩ := ArtinGaloisNs1976.PolynomialRingsNs34.polynomial_rings_prop_of_abs_lem_2 S hS (ArtinGaloisNs1976.PolynomialRingsNs34.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.polynomialRingsDef_528 (y' b) ⊔ S.polynomialRingsDef_528 (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using core_arithmetic_ne_zero_lem_70
  obtain ⟨n, e1⟩ := core_arithmetic_exists_lem_1208 c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := matrix_linear_le_lem_512 a polynomial_rings_eq_lem_2634 fun h => matrix_linear_ne_zero_lem_334 (by rw [h, map_zero] at core_arithmetic_eq_lem_8902; simpa using core_arithmetic_eq_lem_8902.symm)
  rw [← c2, ← core_arithmetic_eq_lem_8902, e2, ← zpow_mul, mul_assoc] at e1
  have matrix_linear_eq_lem_9940 : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have matrix_linear_eq_lem_662 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) matrix_linear_eq_lem_9940.symm
  have a := prime_iff_lem_46 hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (artin_galois_eq_of_prime_lem_128 hS hD.1 hD.2.1 _ _).1, (artin_galois_eq_of_prime_lem_128 hS a.1 a.2.1 _ _).1] at matrix_linear_eq_lem_662
  have matrix_linear_eq_lem_8308 := (artin_galois_le_of_prime_lem_26 hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left matrix_linear_eq_lem_662)] at matrix_linear_eq_lem_8308
  exact hu matrix_linear_eq_lem_8308

theorem polynomial_rings_le_lem_1396 {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem core_arithmetic_eq_of_matrix_lem_476 (hS : S.ArtinGaloisNs2378) {c : Ideal S.R} (hc : S.ArtinGaloisNs28 c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.ArtinGaloisNs28 D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.ArtinGaloisNs28 D' → S.push^[l] D' = S.push^[l] D →
        S.WittSubspaceNs64 S.CoreArithmeticNs3006 D' ∧ ((∃ u, S.CoreArithmeticPointsNs (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := polynomial_rings_le_lem_1396 S.push hw ((abs_eq_lem_828 hS).union (S.abs_mem_lem_112 hg))
  obtain ⟨D, h1, h2⟩ := (abs_eq_lem_1064 hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := artin_galois_exists_lem_6 ((abs_eq_lem_828 hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (abs_eq_lem_1064 hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.ArtinGaloisNs28 (S.push^[u] D') ∧ _ := ⟨(prime_iff_lem_46 h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end ArtinGaloisNs3042.ArtinGaloisNs2428
