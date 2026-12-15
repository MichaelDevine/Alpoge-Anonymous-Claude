import Proofs.PolynomialRings.PolynomialRingsNsPrimeExists48

namespace PolynomialRingsNs
open MvPolynomial Matrix
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {N : ℕ}

omit [CharZero k] in
theorem ArtinGaloisNs82.prime_dvd_lem_10 (f : ArtinGaloisNs82 k N) {A B : MatrixLinearNs2040 k N} (h : IsRelPrime A B) : IsRelPrime (f.pull A) (f.pull B) :=
  prime_prop_of_inj_lem f.pull.toRingHom f.inj_eq_lem_200 f.matrix_linear_eq_lem_13818 h

theorem ArtinGaloisNs82.artin_galois_dvd_of_prime_lem (f : ArtinGaloisNs82 k N) {ρ Q : MatrixLinearNs2040 k N} (hρ : Squarefree ρ) (hQ : Prime Q)
    (h : Q ^ 2 ∣ f.pull ρ) : Q ∣ f.matrix_linear_eq_lem_128 := by
  by_contra matrix_eq_zero_lem_168
  obtain ⟨p, hp, h_step_hyp_24210, hQp⟩ := prime_exists_lem_48 f.pull.toRingHom hQ hρ.ne_zero ((dvd_pow_self Q two_ne_zero).trans h)
  obtain ⟨c, hc⟩ := deriv_exists_of_mvpoly_poly_lem hp hρ h_step_hyp_24210
  refine hQ.not_unit (f.prime_dvd_lem_10 (hp.irreducible.isRelPrime_iff_not_dvd.2 hc) hQp ?_)
  set M : Matrix (Fin (N + 1)) (Fin (N + 1)) (MatrixLinearNs2040 k N) := Matrix.of fun i j => pderiv j (f.F i)
  have h1 : ∀ j, Q ∣ ((fun i => f.pull (pderiv i ρ)) ᵥ* M) j := fun j => by
    obtain ⟨t, ht⟩ := h
    have e : ((fun i => f.pull (pderiv i ρ)) ᵥ* M) j = pderiv j (f.pull ρ) := (f.deriv_sum_eq_lem_40 ρ j).symm
    rw [e, ht]
    exact ⟨Q * pderiv j t + 2 * t * pderiv j Q, by simp only [sq, Derivation.leibniz, smul_eq_mul]; ring⟩
  have h2 : Q ∣ (((fun i => f.pull (pderiv i ρ)) ᵥ* M) ᵥ* M.adjugate) c := by
    generalize (fun i => f.pull (pderiv i ρ)) ᵥ* M = w at h1
    simp only [vecMul, dotProduct]
    exact Finset.dvd_sum fun j _ => (h1 j).mul_right _
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at h2
  exact (hQ.dvd_or_dvd h2).resolve_left matrix_eq_zero_lem_168

theorem ArtinGaloisNs82.artin_galois_prop_of_prime_lem_42 (f : ArtinGaloisNs82 k N) {ρ : MatrixLinearNs2040 k N} (hρ : Squarefree ρ) (h : IsRelPrime (f.pull ρ) f.matrix_linear_eq_lem_128) :
    Squarefree (f.pull ρ) :=
  (squarefree_iff_no_irreducibles ((map_ne_zero_iff _ f.inj_eq_lem_200).2 hρ.ne_zero)).2 fun Q hQ hd =>
    hQ.not_isUnit (h ((dvd_mul_right Q Q).trans hd) (f.artin_galois_dvd_of_prime_lem hρ hQ.prime (by rwa [sq])))

omit [IsAlgClosed k] [CharZero k] in
theorem abs_eq_zero_of_prime_lem_2 {A B : MatrixLinearNs2040 k 2} (hA : PolynomialRingsNs232 A) (hB : PolynomialRingsNs232 B) (h : IsRelPrime A B) (b : Fin 3) :
    {x : Fin 3 → k | x b = 1 ∧ eval x A = 0 ∧ eval x B = 0}.Finite := by
  refine Set.forall_finite_image_eval_iff.1 fun j => ?_
  by_cases hj : b = j
  · exact (Set.finite_singleton 1).subset (by rintro _ ⟨x, hx, rfl⟩; exact hj ▸ hx.1)
  obtain ⟨ρ, U, V, h0, hρ⟩ := elim hA hB h b j hj
  refine (ρ.rootSet_finite k).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Polynomial.mem_rootSet.2 ⟨h0, (hρ k x hx.1).trans ?_⟩
  rw [aeval_eq_eval, hx.2.1, hx.2.2, mul_zero, mul_zero, add_zero]

theorem Over.polynomial_rings_dvd_of_prime_lem_6 {f : ArtinGaloisNs82 k 2} {P' P : ArtinGaloisNs1088 k 2} (o : Over f P' P) (h : P'.H ∣ f.matrix_linear_eq_lem_128) : P'.H ^ 2 ∣ f.pull P.H := by
  have hβ := f.matrix_linear_eq_lem_4342 P.prime_eq_lem_116.2
  refine matrix_linear_dvd_of_mvpoly_poly_lem P'.prime_eq_lem_242 o.polynomial_rings_le_lem_750 fun c => (P'.polynomial_rings_iff_lem_186 hβ.pderiv).1 ?_
  set D := deriv_sum_eq_of_coeff_lem k P'.Φ
  set M : Matrix (Fin 3) (Fin 3) P'.Φ := Matrix.of fun i j => aeval P'.y (pderiv j (f.F i)) with hM
  have diff_det_eq_of_matrix_lem_6 : M.det = 0 := by
    rw [← (P'.polynomial_rings_iff_lem_186 f.matrix_det_deriv_eq_lem_26).2 h, ArtinGaloisNs82.matrix_linear_eq_lem_128, AlgHom.map_det]; rfl
  obtain ⟨κ, hκ, h_eq_hyp_3132⟩ := exists_mulVec_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  have h0 : aeval P'.y (f.pull P.H) = 0 := (P'.polynomial_rings_iff_lem_186 hβ).2 o.polynomial_rings_le_lem_750
  set w : Fin 3 → P'.Φ := fun j => aeval P'.y (pderiv j (f.pull P.H)) with hw
  have h_mem_hyp_3364 : w = (fun i => aeval P'.y (f.pull (pderiv i P.H))) ᵥ* M := funext fun j => by
    simp only [hw, f.deriv_sum_eq_lem_40, map_sum, map_mul]; rfl
  by_contra hc
  have hB : (Matrix.of ![P'.y, fun j => D (P'.y j), κ]) *ᵥ w = 0 := funext fun i => by
    fin_cases i
    · exact (dotProduct_comm _ _).trans ((deriv_sum_eq_of_mvpoly_poly_lem_152 P'.y hβ).trans (by rw [h0, mul_zero]; rfl))
    · exact (dotProduct_comm _ _).trans ((deriv_sum_eq_of_mvpoly_poly_lem_2 D P'.y _).symm.trans (by rw [h0, map_zero]; rfl))
    · refine (dotProduct_comm _ _).trans ?_
      rw [h_mem_hyp_3364, ← dotProduct_mulVec]
      exact (congrArg _ h_eq_hyp_3132).trans (dotProduct_zero _)
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_54058⟩ := exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1 ⟨w, fun e => hc (congrFun e c), hB⟩)
  have h1 : v 0 • P'.y + v 1 • (fun j => D (P'.y j)) + v 2 • κ = 0 := funext fun j => by
    simpa [vecMul, dotProduct, Fin.sum_univ_three] using congrFun h_step_hyp_54058 j
  have h2 : ∀ i, v 0 * (f.d * f.matrix_linear_exists_lem_20 P'.y i) + v 1 * D (f.matrix_linear_exists_lem_20 P'.y i) = 0 := fun i => by
    have := congrFun (congrArg (M *ᵥ ·) h1) i
    simp only [mulVec_add, mulVec_smul, h_eq_hyp_3132, smul_zero, add_zero, mulVec_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at this
    have e1 : (M *ᵥ P'.y) i = f.d * f.matrix_linear_exists_lem_20 P'.y i := deriv_sum_eq_of_mvpoly_poly_lem_152 P'.y (f.hom i)
    have e2 : (M *ᵥ fun j => D (P'.y j)) i = D (f.matrix_linear_exists_lem_20 P'.y i) := (deriv_sum_eq_of_mvpoly_poly_lem_2 D P'.y _).symm
    rwa [e1, e2] at this
  have hb : o.c * f.matrix_linear_exists_lem_20 P'.y P.b = 1 := by rw [← o.eq, P.one, map_one]
  have hv1 : v 1 = 0 := by
    by_contra hv1
    obtain ⟨i, hi⟩ := P.polynomial_rings_exists_lem_450
    have hD : ∀ j, D (o.c * f.matrix_linear_exists_lem_20 P'.y j) = o.c * D (f.matrix_linear_exists_lem_20 P'.y j) + f.matrix_linear_exists_lem_20 P'.y j * D o.c := fun j => D.leibniz _ _
    have e0 := hD P.b
    rw [hb, D.map_one_eq_zero] at e0
    have : D (o.φ (P.y i)) = 0 := by
      refine mul_left_cancel₀ hv1 ?_
      rw [o.eq, hD]
      linear_combination o.c * h2 i - o.c ^ 2 * f.matrix_linear_exists_lem_20 P'.y i * h2 P.b - v 1 * o.c * f.matrix_linear_exists_lem_20 P'.y i * e0 +
        (o.c * v 0 * f.d * f.matrix_linear_exists_lem_20 P'.y i - v 1 * f.matrix_linear_exists_lem_20 P'.y i * D o.c) * hb
    obtain ⟨t, ht⟩ := (polynomial_rings_eq_lem_2034 polynomial_rings_iff_lem_322 _).1 this
    exact matrix_linear_ne_lem_2.1 hi t (o.φ.injective (ht.trans (o.φ.commutes t).symm))
  have abs_sum_le_lem_246 : v 0 = 0 := by
    haveI : CharZero P'.Φ := charZero_of_injective_algebraMap (algebraMap k P'.Φ).injective
    have := h2 P.b
    rw [hv1, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.2 f.d_pos.ne') (right_ne_zero_of_mul_eq_one hb))
  rw [abs_sum_le_lem_246, hv1, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at h1
  exact core_arithmetic_eq_lem_15176 (funext fun i => by fin_cases i; exacts [abs_sum_le_lem_246, hv1, h1.resolve_right hκ])

theorem artin_galois_eq_of_card_tot_deg_lem (g₁ : ArtinGaloisNs82 k 2) : ∃ u : ℕ, ∀ (g₂ : ArtinGaloisNs82 k 2) (β : MatrixLinearNs2040 k 2) (n : ℕ), PolynomialRingsNs232 β →
    g₁.d * g₂.d * g₁.matrix_linear_eq_lem_128.totalDegree < (n + 1) * β.totalDegree →
    ∃ γ : MatrixLinearNs2040 k 2, PolynomialRingsNs232 γ ∧ ¬ β ∣ γ ∧ ∀ p : Fin 3 → k, eval p γ ≠ 0 → ∃ Z : Finset (Fin 3 → k), Z.card ≤ n * u ∧
      ∀ x : Fin 3 → k, x ≠ 0 → eval x g₁.matrix_linear_eq_lem_128 = 0 → (∃ c : k, g₂.matrix_linear_exists_lem_20 (g₁.matrix_linear_exists_lem_20 x) = c • p) →
        ∃ z ∈ Z, ∃ c : k, g₁.matrix_linear_exists_lem_20 x = c • z := by
  classical
  have matrix_eq_zero_lem_168 : PolynomialRingsNs232 g₁.matrix_linear_eq_lem_128 := (PolynomialRingsNs232.tot_deg_eq_lem_24 g₁.matrix_det_deriv_eq_lem_26 g₁.matrix_linear_ne_zero_lem_274).1
  obtain ⟨U, hU, h_ideal_le_hyp_2⟩ := g₁.convex_measure_prop_lem_2 matrix_eq_zero_lem_168
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → k, eval q (U * X 2) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hU.1 (X_ne_zero 2) (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rw [map_mul, eval_X] at hq
  have norm_le_lem_540 : q 2 ≠ 0 := right_ne_zero_of_mul hq
  choose Z IsConvexMeasureExistsPred82 hZ' using polynomial_rings_eq_of_card_tot_deg_lem_2 hU (left_ne_zero_of_mul hq)
  refine ⟨U.totalDegree + 1, fun g₂ β n hβ hn => ?_⟩
  set b := β.totalDegree
  set m := g₁.matrix_linear_eq_lem_128.totalDegree * (g₁.d * n + g₁.d * g₂.d * b + 2) + 1 with hm
  obtain ⟨B, hB, hind⟩ := tot_deg_sum_eq_zero_lem_2 hβ m
  let ℓ : Fin 3 → MatrixLinearNs2040 k 2 := fun i => C (q 2) * X i - C (q i) * X 2
  have hℓ : ∀ i, (ℓ i).IsHomogeneous 1 := fun i => (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  obtain ⟨c, hc, hd⟩ := sum_ne_zero_of_card_tot_deg_lem_2 matrix_eq_zero_lem_168 (g₁.d * (g₂.d * (m + b) + n))
    (fun p : Fin (n + 1) × Fin (b * m) => g₁.pull (g₂.pull (B p.2) * (ℓ 1 ^ (p.1 : ℕ) * ℓ 0 ^ (n - p.1))))
    (fun p => g₁.matrix_linear_eq_lem_4342 ((g₂.matrix_linear_eq_lem_4342 (hB _)).mul (by
      have := ((hℓ 1).pow p.1).mul ((hℓ 0).pow (n - p.1))
      rwa [one_mul, one_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 p.1.2)] at this))) <| by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
      calc _ = g₁.d * g₂.d * g₁.matrix_linear_eq_lem_128.totalDegree * m + g₁.matrix_linear_eq_lem_128.totalDegree * (g₁.d * n + g₁.d * g₂.d * b + 2) := by ring
        _ < (g₁.d * g₂.d * g₁.matrix_linear_eq_lem_128.totalDegree).succ * m := by rw [Nat.succ_mul]; omega
        _ ≤ _ := by rwa [← mul_assoc]
  set γ : Fin (n + 1) → MatrixLinearNs2040 k 2 := fun i => ∑ j, c (i, j) • B j with hγ
  have h_step_hyp_54354 : ∀ i, (γ i).IsHomogeneous (m + b) := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by rw [smul_eq_C_mul]; exact (hB j).C_mul _
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.1 hc
  have hnd : ¬ β ∣ γ i₀ := fun h => hij (congrFun (hind _ h) j₀)
  refine ⟨γ i₀, (PolynomialRingsNs232.tot_deg_eq_lem_24 (h_step_hyp_54354 i₀) fun e => hnd (e ▸ dvd_zero β)).1, hnd, fun p hp => ?_⟩
  obtain ⟨Dir, h_step_hyp_7896, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := polynomial_rings_eq_of_card_sum_lem (fun i => eval p (γ i)) fun e => hp (congrFun e i₀)
  refine ⟨Dir.biUnion fun δ => Z ![δ.1, δ.2, 0], (Finset.card_biUnion_le_card_mul _ _ _ fun δ _ => IsConvexMeasureExistsPred82 _).trans
    (Nat.mul_le_mul_right _ h_step_hyp_7896), fun x hx hxJ ⟨t, ht⟩ => ?_⟩
  set z := g₁.matrix_linear_exists_lem_20 x with hz
  have h_step_hyp_21172 : z ≠ 0 := g₁.matrix_linear_ne_zero_lem_514 hx
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun e => g₂.matrix_linear_ne_zero_lem_514 h_step_hyp_21172 (by rw [ht, e, zero_smul])
  have h_mem_hyp_1406 : ∀ A, g₁.matrix_linear_eq_lem_128 ∣ A → aeval x A = 0 := by
    rintro _ ⟨A, rfl⟩
    rw [map_mul, aeval_eq_eval, hxJ, zero_mul]
  have h_eq_hyp_4974 : aeval z U = 0 := (g₁.matrix_linear_eq_lem_7390 x U).symm.trans (h_mem_hyp_1406 _ h_ideal_le_hyp_2)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, aeval z (ℓ i) = q 2 * z i - q i * z 2 := fun i => by simp [ℓ]
  have h_step_hyp_45128 : ∀ (δ : k × k) (s : k), (aeval z (ℓ 0), aeval z (ℓ 1)) = s • δ →
      z = (z 2 / q 2) • q + (s / q 2) • ![δ.1, δ.2, 0] := fun δ s h => funext fun i => by
    have e0 : q 2 * z 0 - q 0 * z 2 = s * δ.1 := (matrix_linear_eq_of_mvpoly_poly_lem_12 0).symm.trans (congrArg Prod.fst h)
    have e1 : q 2 * z 1 - q 1 * z 2 = s * δ.2 := (matrix_linear_eq_of_mvpoly_poly_lem_12 1).symm.trans (congrArg Prod.snd h)
    fin_cases i <;> simp <;> field_simp
    · linear_combination e0
    · linear_combination e1
  obtain ⟨δ, hδ, s, hs⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 (aeval z (ℓ 0), aeval z (ℓ 1)) (fun e => by
      have h1 := h_step_hyp_45128 0 0 (by rw [e, zero_smul])
      rw [zero_div, zero_smul, add_zero] at h1
      have h2 : z 2 / q 2 ≠ 0 := fun e => h_step_hyp_21172 (by rw [h1, e, zero_smul])
      rw [h1, matrix_linear_eq_lem_5798 hU.2] at h_eq_hyp_4974
      exact mul_ne_zero (pow_ne_zero _ h2) (left_ne_zero_of_mul hq) h_eq_hyp_4974) <| by
    refine mul_left_cancel₀ (pow_ne_zero (m + b) matrix_linear_exists_lem_1318) ?_
    rw [mul_zero, ← h_mem_hyp_1406 _ hd, Finset.mul_sum, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← aeval_eq_eval, ← matrix_linear_eq_lem_5798 (h_step_hyp_54354 i), ← ht]
    simp only [hγ, map_sum, map_smul, ArtinGaloisNs82.matrix_linear_eq_lem_7390, map_mul, map_pow, Finset.sum_mul, smul_mul_assoc, ← hz]
  have h1 := h_step_hyp_45128 δ s hs
  obtain ⟨y, hy, c', hc'⟩ := hZ' ![δ.1, δ.2, 0] _ _ (by rw [← h1]; exact h_eq_hyp_4974)
  exact ⟨y, Finset.mem_biUnion.2 ⟨δ, hδ, hy⟩, c', h1.trans hc'⟩

theorem Over.matrix_card_le_lem_14 {g : ArtinGaloisNs82 k N} {P' P : ArtinGaloisNs1088 k N} (o : Over g P' P) (s : Place k P.Φ)
    (Z : Finset (Fin (N + 1) → k)) (h : ∀ w, tensor_liouville_le_lem_2 o.φ w = s → ∃ z ∈ Z, w.CoreArithmeticNs2600 P'.y z ∧ eval z g.matrix_linear_eq_lem_128 ≠ 0) :
    artinGaloisDef_56 o.φ ≤ Z.card := by
  classical
  haveI := artin_galois_lt_lem_280 o.φ
  haveI : CharZero o.φ.fieldRange := charZero_of_injective_algebraMap (algebraMap k _).injective
  let Ω := AlgebraicClosure P'.Φ
  let ι : P.Φ →ₐ[k] Ω := (IsScalarTower.toAlgHom k P'.Φ Ω).comp o.φ
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.toRingHom.comp s.val.valuationSubring.subtype)
  have core_arithmetic_prop_lem_2620 : ∀ u, s.ArtinGaloisNs3068 u 0 → ι u ∈ V := fun u hu => hV ⟨u, s.artin_galois_iff_lem_30.1 hu⟩
  have hk : ∀ c : k, algebraMap k Ω c ∈ V := fun c => ι.commutes c ▸ core_arithmetic_prop_lem_2620 _ (s.artin_galois_eq_lem_1500 c)
  have hout : ι s.deriv_norm_eventually_lem⁻¹ ∉ V := fun hu => by
    have h1 : s.deriv_norm_eventually_lem ∈ s.val.valuationSubring := s.artin_galois_iff_lem_30.1 ((s.artin_galois_iff_lem_16 s.artin_galois_ne_zero_lem_320).2 (by simp))
    obtain ⟨t, ht⟩ := (hloc.map_nonunit ⟨_, h1⟩ (IsUnit.of_mul_eq_one ⟨_, hu⟩ (Subtype.ext (by
      change ι s.deriv_norm_eventually_lem * ι s.deriv_norm_eventually_lem⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ s.artin_galois_ne_zero_lem_320, map_one])))).exists_right_inv
    have h2 := (s.artin_galois_iff_lem_220 s.deriv_norm_eventually_lem).mul (s.artin_galois_iff_lem_30.2 t.2)
    rw [show s.deriv_norm_eventually_lem * t = 1 from congrArg Subtype.val ht, s.artin_galois_iff_lem_16 one_ne_zero] at h2
    simp at h2
  have hfix : ∀ (σ : P'.Φ →ₐ[o.φ.fieldRange] Ω) u, σ (o.φ u) = ι u := fun σ u => σ.commutes ⟨_, u, rfl⟩
  have h_le_hyp_8620 : ∀ (σ : P'.Φ →ₐ[o.φ.fieldRange] Ω) (c : k), σ (algebraMap k _ c) = algebraMap k Ω c := fun σ c =>
    (σ.restrictScalars k).commutes c
  have key : ∀ σ : P'.Φ →ₐ[o.φ.fieldRange] Ω, ∃ z ∈ Z, z ≠ 0 ∧ eval z g.matrix_linear_eq_lem_128 ≠ 0 ∧ ∀ b, z b ≠ 0 → P'.y b ≠ 0 ∧
      ∀ i, σ (P'.y i / P'.y b) - algebraMap k Ω (z i / z b) ∈ V.nonunits := fun σ => by
    obtain ⟨w, hw⟩ := polynomial_rings_eq_lem_5426 (k := k) (V.comap σ.toRingHom) (fun c => by
      change σ _ ∈ V; rw [h_le_hyp_8620]; exact hk c) fun e => hout (by
        rw [← hfix σ]; change o.φ _ ∈ V.comap σ.toRingHom; rw [e]; exact ValuationSubring.mem_top _)
    have hres : s = tensor_liouville_le_lem_2 o.φ w := Place.abs_le_lem_12 fun u hu => (artin_galois_iff_lem_328 o.φ w u 0).1 (by
      rw [mul_zero, ← hw]; change σ _ ∈ V; rw [hfix]; exact core_arithmetic_prop_lem_2620 u hu)
    obtain ⟨z, hz, ⟨h_step_hyp_21172, c, hc⟩, matrix_eq_zero_lem_168⟩ := h w hres.symm
    refine ⟨z, hz, h_step_hyp_21172, matrix_eq_zero_lem_168, fun b hb => ?_⟩
    have hnb : ¬ w.ArtinGaloisNs3068 (c * P'.y b) 1 := fun e => hb (w.artin_galois_iff_lem_154.1 (by simpa using e.core_arithmetic_prop_lem_12 (hc b)))
    have hyb : P'.y b ≠ 0 := fun e => hnb (by simp [e])
    refine ⟨hyb, fun i => ?_⟩
    have hzb : algebraMap k P'.Φ (z b) ≠ 0 := by simpa using hb
    have h1 : w.ArtinGaloisNs3068 (P'.y i / P'.y b - algebraMap k _ (z i / z b)) 1 := by
      refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (m := 0) (u := c * P'.y b) ?_ (by simpa using hnb)
      have := (hc i).core_arithmetic_prop_lem_12 ((hc b).smul (z i / z b))
      rw [zero_add]
      convert this using 1
      rw [Algebra.smul_def, map_div₀]
      field_simp
      ring
    rw [← h_le_hyp_8620 σ, ← map_sub, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, or_iff_not_imp_left, ← map_inv₀]
    intro h0 hm
    have h2 := (hw _).1 hm
    rw [w.artin_galois_iff_lem_16 (inv_ne_zero h0), Place.artin_galois_eq_lem_9850] at h2
    rw [w.artin_galois_iff_lem_16 h0] at h1
    omega
  choose ζ hζ prop_fld_972 h_step_hyp_61318 h_step_hyp_42392 using key
  rw [artinGaloisDef_56, ← AlgHom.card o.φ.fieldRange P'.Φ Ω, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn ζ (fun σ _ => hζ σ) fun σ _ σ' _ e => ?_
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (prop_fld_972 σ)
  obtain ⟨hyb, h1⟩ := h_step_hyp_42392 σ b hb
  have h2 := (h_step_hyp_42392 σ' b (e ▸ hb)).2
  rw [← e] at h2
  letI : Algebra k V := ((algebraMap k Ω).codRestrict V hk).toAlgebra
  let val : V →ₐ[k] Ω := { V.subtype with commutes' := fun _ => rfl }
  let r := Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal V)
  have lift : ∀ τ : P'.Φ →ₐ[o.φ.fieldRange] Ω,
      (∀ i, τ (P'.y i / P'.y b) - algebraMap k Ω (ζ σ i / ζ σ b) ∈ V.nonunits) → ∃ a : Fin (N + 1) → V,
        (∀ i, val (a i) = τ (P'.y i / P'.y b)) ∧ (∀ i, r (a i) = algebraMap k _ (ζ σ i / ζ σ b)) ∧ a b = 1 ∧
        ∃ t : Ω, ∀ i, ι (P.y i) = t * val (g.matrix_linear_exists_lem_20 a i) := fun τ hτ => by
    have hm : ∀ i, τ (P'.y i / P'.y b) ∈ V := fun i => by
      simpa using V.add_mem _ _ (V.nonunits_subset (hτ i)) (hk (ζ σ i / ζ σ b))
    refine ⟨fun i => ⟨_, hm i⟩, fun _ => rfl, fun i => ?_, Subtype.ext (by simp [div_self hyb]),
      τ (o.c * P'.y b ^ g.d), fun i => ?_⟩
    · rw [← r.commutes, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (ValuationSubring.coe_mem_nonunits_iff.1 (hτ i))
    · have e1 : P'.y = P'.y b • fun i => P'.y i / P'.y b := funext fun i => by simp [mul_div_cancel₀ _ hyb]
      have e2 : g.matrix_linear_exists_lem_20 P'.y i = P'.y b ^ g.d * g.matrix_linear_exists_lem_20 (fun i => P'.y i / P'.y b) i := by
        conv_lhs => rw [e1, g.artin_galois_eq_lem_66]
        rfl
      rw [← hfix τ, o.eq, e2, ← mul_assoc, map_mul]
      congr 1
      exact (comp_aeval_apply (fun i => P'.y i / P'.y b) (τ.restrictScalars k) (g.F i)).trans
        (comp_aeval_apply (fun i => (⟨_, hm i⟩ : V)) val (g.F i)).symm
  obtain ⟨a, ha, matrix_linear_eq_zero_lem_1486, hab, t, ht⟩ := lift σ h1
  obtain ⟨a', ha', h_step_hyp_29570, hab', t', ht'⟩ := lift σ' h2
  have one := (ht P.b).symm
  have one' := (ht' P.b).symm
  rw [P.one, map_one] at one one'
  have heq : a' = a := g.polynomial_rings_eq_lem_2296 r a a' (fun i => (h_step_hyp_29570 i).trans (matrix_linear_eq_zero_lem_1486 i).symm) hab hab' (p := g.matrix_linear_exists_lem_20 a P.b)
    (q := g.matrix_linear_exists_lem_20 a' P.b) (by
      rw [comp_aeval_apply, funext matrix_linear_eq_zero_lem_1486]
      refine (aeval_algebraMap_apply _ (fun i => ζ σ i / ζ σ b) g.matrix_linear_eq_lem_128).trans_ne ((map_ne_zero _).2 ?_)
      have e1 : (fun i => ζ σ i / ζ σ b) = (ζ σ b)⁻¹ • ζ σ := funext fun i => by simp [div_eq_inv_mul]
      rw [e1, matrix_linear_eq_lem_5798 g.matrix_det_deriv_eq_lem_26]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) (h_step_hyp_61318 σ))
    (fun e0 => by rw [e0, map_zero, mul_zero] at one; exact zero_ne_one one) fun i => Subtype.ext <| by
      change val (g.matrix_linear_exists_lem_20 a P.b * g.matrix_linear_exists_lem_20 a' i) = val (g.matrix_linear_exists_lem_20 a' P.b * g.matrix_linear_exists_lem_20 a i)
      rw [map_mul, map_mul]
      have := (ht i).symm.trans (ht' i)
      linear_combination val (g.matrix_linear_exists_lem_20 a' P.b) * val (g.matrix_linear_exists_lem_20 a i) * one - val (g.matrix_linear_exists_lem_20 a P.b) * val (g.matrix_linear_exists_lem_20 a' i) * one' -
        val (g.matrix_linear_exists_lem_20 a P.b) * val (g.matrix_linear_exists_lem_20 a' P.b) * this
  have h3 : ∀ i, σ (P'.y i / P'.y b) = σ' (P'.y i / P'.y b) := fun i => by rw [← ha, ← ha', heq]
  have h4 : ∀ i, σ (P'.y i) = σ' (P'.y i) := fun i => by
    have e1 : P'.y i = P'.y i / P'.y b / (P'.y P'.b / P'.y b) := by rw [P'.one]; field_simp
    rw [e1, map_div₀, map_div₀ σ', h3, h3]
  ext u
  have hu : u ∈ IntermediateField.adjoin k (Set.range P'.y) := P'.gen ▸ IntermediateField.mem_top
  induction hu using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h4 i
  | algebraMap c => rw [h_le_hyp_8620, h_le_hyp_8620]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

end PolynomialRingsNs
