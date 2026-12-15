import Proofs.ArtinGalois.BrodyClosedSchemeExists

noncomputable section

namespace Arithmetic2.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.PolynomialRingsNs966


namespace PolynomialRingsFiniteNs

open Polynomial in
theorem polynomial_rings_prop_of_coeff_lem_20 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have IsPolyCoeffNatDegLePred6 : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, IsPolyCoeffNatDegLePred6]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have h_step_hyp_18768 : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift h_step_hyp_18768
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem polynomial_rings_prop_lem_1386 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem det_card_mem_of_submodule_matrix_lem {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem tot_deg_val_le_of_mvpoly_poly_lem {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem artin_galois_le_of_mvpoly_poly_lem_74 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have IsPolyCoeffNatDegLePred6 := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← IsPolyCoeffNatDegLePred6, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev polynomialRingsDef_536 {M : ℕ} (X : ConvexMeasureIncNs M) : CoreArithmeticNs2252 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem matrix_det_val_iff_lem_2 {M : ℕ} (X : ConvexMeasureIncNs M) (u : Fin X.n → X.K) :
    X.combinatorics_graph_le_lem_16 u = MilnorWood.matrixLinearDef_1496 (⇑(polynomialRingsDef_536 X).D) u := by
  unfold ConvexMeasureIncNs.combinatorics_graph_le_lem_16 MilnorWood.matrixLinearDef_1496
  rw [← Matrix.det_transpose]
  rfl

theorem polynomial_rings_prop_lem_22 {M : ℕ} (X : ConvexMeasureIncNs M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have polynomial_rings_eq_lem_496 : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, polynomial_rings_eq_lem_496, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem val_le_lem_42 {K : Type} [Field K] (O : ValuationSubring K) (c f coreArithmeticDef_2134 V : K) (m i : ℕ)
    (hxb : coreArithmeticDef_2134 ≠ 0) (hV : V ≠ 0) (hF : f / (coreArithmeticDef_2134 ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * coreArithmeticDef_2134) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (coreArithmeticDef_2134 ^ i * V ^ m) * ((c * coreArithmeticDef_2134) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem artin_galois_prop_lem_3028 {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, hz⟩

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have IsSumExistsPred28 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have h_step_hyp_28920 : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (IsSumExistsPred28 _))
  have h_step_hyp_18768 : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := IsSumExistsPred28 g; omega))
  have h2 : e + 2 ≤ y := by
    have := IsSumExistsPred28 g
    have := IsSumExistsPred28 (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := h_step_hyp_28920 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (core_arithmetic_le_of_exp_norm_lem g))

section finite

variable {M : ℕ} (X : ConvexMeasureIncNs M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R matrixDetMatrixDef_18 : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ matrixDetMatrixDef_18 ↔ IsIntegral R x) (h_step_hyp_31994 : ∀ b ∈ matrixDetMatrixDef_18, v b ≤ 1)
include hq hind hR hB h_step_hyp_31994

theorem matrix_linear_mem_of_mvpoly_poly_lem_218 (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have h_le_hyp_8554 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    h_step_hyp_31994 x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (h_le_hyp_8554 _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (h_le_hyp_8554 _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem has_deriv_deriv_eq_of_analytic_cont_lem_2 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ matrixDetMatrixDef_18) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, matrix_linear_eq_lem_7668, hpa⟩ := (hB a).mp ha
  have matrix_linear_eq_lem_10524 : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using matrix_linear_eq_lem_10524
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with h_step_hyp_43226
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have h_step_hyp_31414 : aeval (X.x ∘ X.T) S ∈ A := artin_galois_mem_of_mvpoly_poly_lem_90 _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, h_step_hyp_43226, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 _ _)
        (artin_galois_mem_of_mvpoly_poly_lem_90 _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    polynomial_rings_prop_lem_1386 _ _ (polynomial_rings_prop_of_coeff_lem_20 R A a _ p matrix_linear_eq_lem_7668 hpa h_step_hyp_31414 hc)
  have h_step_hyp_8556 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    polynomial_rings_prop_lem_1386 _ _ (isIntegral_algebraMap (x := (⟨_, h_step_hyp_31414⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ h_step_hyp_8556
  obtain ⟨-, h_mem_hyp_918⟩ := matrix_linear_mem_of_mvpoly_poly_lem_218 X q v R matrixDetMatrixDef_18 hq hind hR hB h_step_hyp_31994 S
  have h_mem_hyp_918 := h_mem_hyp_918 hS
  have h_mem_hyp_1278 : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (h_step_hyp_31994 a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have h_le_hyp_11494 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_mem_hyp_918 (sub_mem h1 (mul_mem h_mem_hyp_1278 h2))

theorem val_mem_lem_4 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ matrixDetMatrixDef_18, ∃ b ∈ matrixDetMatrixDef_18, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have h_le_hyp_12640 : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have h_ideal_mem_hyp_32 : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := has_deriv_deriv_eq_of_analytic_cont_lem_2 X q v R matrixDetMatrixDef_18 hq hind hR hB h_step_hyp_31994 j hD a ha
  have h2 := has_deriv_deriv_eq_of_analytic_cont_lem_2 X q v R matrixDetMatrixDef_18 hq hind hR hB h_step_hyp_31994 j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem h_le_hyp_12640 (sub_mem h1 (mul_mem h_ideal_mem_hyp_32 h2))

theorem val_mem_lem_86
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ matrixDetMatrixDef_18, ∃ b ∈ matrixDetMatrixDef_18, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    MilnorWood.matrixLinearDef_1496 (⇑X.D) u ∈ v.valuationSubring := by
  apply det_card_mem_of_submodule_matrix_lem
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (val_mem_lem_4 X q v R matrixDetMatrixDef_18 hq hind hR hB h_step_hyp_31994 a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (ideal_zmod_eventually_lem : Fin r) (E : ℕ)
  (MatrixLinearNs2250 Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) MatrixLinearNs2250 * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B ideal_zmod_eventually_lem)

theorem polynomial_rings_eq_lem_62 (hE : (B ideal_zmod_eventually_lem).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B ideal_zmod_eventually_lem) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact artin_galois_le_of_mvpoly_poly_lem_74 _ hE _ _

theorem matrix_linear_prop_of_matrix_lem (hE : (B ideal_zmod_eventually_lem).IsHomogeneous E) (O : ValuationSubring X.K) (log_height_le_lem_26 : IsDivisorial X.n O)
    (W : O.ValueGroup) (h_le_hyp_12138 : O.valuation (aeval (X.x ∘ X.T) MatrixLinearNs2250) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (h_exp_le_hyp_16 : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.combinatorics_graph_le_lem_16 u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc * X.combinatorics_graph_le_lem_16 u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.AbelianHeightsNs520 B m i f) :
    O.valuation (den X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, polynomial_rings_eq_lem_496, hbO⟩ := polynomial_rings_prop_lem_22 X O
  obtain ⟨u, hu0, hF, h_step_hyp_7254⟩ := hf O b log_height_le_lem_26 polynomial_rings_eq_lem_496 hbO
  refine val_le_lem_42 O _ f (X.x b) (X.combinatorics_graph_le_lem_16 u) m i polynomial_rings_eq_lem_496 hu0 hF _ ?_ (h_exp_le_hyp_16 b u polynomial_rings_eq_lem_496 hbO hu0 h_step_hyp_7254)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem)) ≤ 1 := by
    have := tot_deg_val_le_of_mvpoly_poly_lem O (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc * X.x b = aeval (X.x ∘ X.T) MatrixLinearNs2250 *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) := by
    rw [den, polynomial_rings_eq_lem_62 X B ideal_zmod_eventually_lem E hE b polynomial_rings_eq_lem_496]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' h_le_hyp_12138 (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem polynomial_rings_eq_lem_422 (hE : (B ideal_zmod_eventually_lem).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc = aeval (X.x ∘ X.T) MatrixLinearNs2250 * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) := by
  rw [den, polynomial_rings_eq_lem_62 X B ideal_zmod_eventually_lem E hE b hb]
  ring

end core

end PolynomialRingsFiniteNs

theorem PolynomialRingsFiniteNs : IsArtinGaloisEqPred2216 := by
  intro pole divisor G G' hlift h_step_hyp_35174 bound clear g M r B e X h_step_hyp_17138 hX hB
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hB
  have hM : M ≤ g := by have := h_step_hyp_17138.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have h_step_hyp_62108 : CoreArithmeticNs2844 (g + 1) (PolynomialRingsFiniteNs.polynomialRingsDef_536 X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => PolynomialRingsFiniteNs.artin_galois_prop_lem_3028 (hX l) (by omega), X.top⟩
  obtain ⟨MatrixLinearNs2250, h_lt_hyp_266, h_step_hyp_49280, h_le_hyp_12138⟩ := (bound (g + 1) X.n (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) h_step_hyp_62108).1
  obtain ⟨Hc, h_le_hyp_8412, h_le_hyp_8350, -, h_ne_zero_hyp_124⟩ := clear (g + 1) X.n (by omega)
  have h_ne_zero_hyp_1232 : B ideal_zmod_eventually_lem ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (h_step_hyp_17138.2.1 ideal_zmod_eventually_lem).1
  have h_le_hyp_1616 : e ideal_zmod_eventually_lem ≤ g := by
    rw [← hE.totalDegree h_ne_zero_hyp_1232]
    exact (h_step_hyp_17138.2.1 ideal_zmod_eventually_lem).2.1
  set E := e ideal_zmod_eventually_lem with h_step_hyp_46612
  have h_ne_zero_hyp_1368 : aeval (X.x ∘ X.T) Hc ≠ 0 := PolynomialRingsFiniteNs.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind h_le_hyp_8412
  refine ⟨PolynomialRingsFiniteNs.den X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (PolynomialRingsFiniteNs.polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hind h_lt_hyp_266) (pow_ne_zero _ h_ne_zero_hyp_1368)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have h_le_hyp_12414 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (PolynomialRingsFiniteNs.polynomialRingsDef_536 X).fg
    obtain ⟨q, v, R, matrixDetMatrixDef_18, -, hq, h_val_lt_hyp_10, h_le_hyp_120, hR, hB1, -, h_step_hyp_31994, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) h_le_hyp_12414 _ (fun h => hni (PolynomialRingsFiniteNs.polynomial_rings_prop_lem_1386 _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with h_step_hyp_33100
    have h_step_hyp_55250 : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [h_step_hyp_33100, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ h_step_hyp_55250⟩
    set h_step_hyp_13224 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff h_step_hyp_13224).mp hq
    have h_step_hyp_23690 : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd h_step_hyp_13224.symm h
      rwa [show MvPolynomial.map ι q' = h_step_hyp_13224 q' from rfl, show MvPolynomial.map ι c = h_step_hyp_13224 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have matrix_linear_eq_lem_7668 := fun p => PolynomialRingsFiniteNs.matrix_linear_mem_of_mvpoly_poly_lem_218 X _ v R matrixDetMatrixDef_18 hq h_le_hyp_12414.1 hR hB1 h_step_hyp_31994 p
    set O := v.valuationSubring
    have h_step_hyp_63080 : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (matrix_linear_eq_lem_7668 (MvPolynomial.X k)).1
    have hcont : SchemesCurvesSchemeNs O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (matrix_linear_eq_lem_7668 (MvPolynomial.C (ι r'))).1, h_step_hyp_63080⟩
    have h_step_hyp_23774 : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_7668 (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [h_step_hyp_23690] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have h_val_hyp_308 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← h_step_hyp_23690]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨h_step_hyp_33722, h_step_hyp_9476⟩ := (divisor X.n (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) O).1 q' hq' hcont h_val_hyp_308 h_step_hyp_23774
    have h_eq_hyp_9556 := (divisor X.n (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) O).2.2
    have h_val_hyp_138 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (h_step_hyp_63080 k)
    have h_val_hyp_174 : O.valuation (aeval (X.x ∘ X.T) MatrixLinearNs2250) ≤ 1 := by
      simpa using PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O _ MatrixLinearNs2250 _ le_rfl 1 le_rfl h_val_hyp_138
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O _ Hc _ le_rfl 1 le_rfl h_val_hyp_138
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using h_ne_zero_hyp_124 (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) O (X.x k)
        (PolynomialRingsFiniteNs.artin_galois_prop_lem_3028 (hX k) (by omega)) 1 le_rfl h_val_hyp_138
    have key := PolynomialRingsFiniteNs.matrix_linear_prop_of_matrix_lem X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc hE O h_step_hyp_33722 1 h_val_hyp_174 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr h_val_lt_hyp_10)
    intro b u polynomial_rings_eq_lem_496 hbO hu0 h_step_hyp_7254
    rw [one_pow, PolynomialRingsFiniteNs.matrix_det_val_iff_lem_2]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem)) ≤ 1 := by
      simpa using PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := PolynomialRingsFiniteNs.polynomial_rings_eq_lem_422 X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc hE b polynomial_rings_eq_lem_496
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem)
    set V := MilnorWood.matrixLinearDef_1496 (⇑(PolynomialRingsFiniteNs.polynomialRingsDef_536 X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) MatrixLinearNs2250
    · obtain ⟨r', hr'⟩ := hdvd
      have h_step_hyp_61740 : aeval (X.x ∘ X.T) MatrixLinearNs2250 = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have h_mvpoly_poly_mem_hyp_2 : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← h_step_hyp_23690]
        exact (matrix_linear_eq_lem_7668 _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (h_step_hyp_9476 u)
      have : aeval (X.x ∘ X.T) MatrixLinearNs2250 * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [h_step_hyp_61740]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv h_mvpoly_poly_mem_hyp_2) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) MatrixLinearNs2250) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact h_step_hyp_23774 _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        h_le_hyp_12138 O hcont hu1 y hy j
      have hreg := PolynomialRingsFiniteNs.val_mem_lem_86 X _ v R matrixDetMatrixDef_18 hq h_le_hyp_12414.1 hR hB1 h_step_hyp_31994 hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have core_arithmetic_eq_lem_15176 : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (h_step_hyp_7254 hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_val_hyp_174 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) core_arithmetic_eq_lem_15176
          _ = 1 := by simp
      · push Not at hc
        have h_lt_hyp_2066 : O.valuation β < 1 := lt_of_le_of_ne hβ (hc ideal_zmod_eventually_lem)
        have nat_deg_lt_fld_2 : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B ideal_zmod_eventually_lem) := by
            rw [PolynomialRingsFiniteNs.polynomial_rings_eq_lem_62 X B ideal_zmod_eventually_lem E hE b polynomial_rings_eq_lem_496]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_1368) hj0
        have h_lt_hyp_1410 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact h_lt_hyp_2066
        obtain ⟨u₀, h_ne_zero_hyp_810, hle⟩ := h_eq_hyp_9556 _ nat_deg_lt_fld_2 h_step_hyp_33722 h_lt_hyp_1410
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ h_ne_zero_hyp_810)
        have : aeval (X.x ∘ X.T) MatrixLinearNs2250 * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) MatrixLinearNs2250 * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' h_val_hyp_174 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, h_log_height_finrank_le_hyp, -⟩ := hO 0
    have h_le_hyp_8702 : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have h_step_hyp_40974 : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at h_log_height_finrank_le_hyp
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr h_le_hyp_8702)).mp h_log_height_finrank_le_hyp
    have h_step_hyp_30222 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans h_step_hyp_40974.le
    obtain ⟨h_step_hyp_33722, h_step_hyp_29204⟩ := (divisor X.n (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) O).2.1 l hO
    set IsPolynomialRingsNeZeroPred10 := O.valuation ((X.x ∘ X.T) l) with h_step_hyp_2910
    set N := G (g + 1) with h_step_hyp_57466
    have h_le_hyp_13974 : 1 ≤ IsPolynomialRingsNeZeroPred10 := h_step_hyp_40974.le
    have h_val_hyp_82 : O.valuation (aeval (X.x ∘ X.T) MatrixLinearNs2250) ≤ IsPolynomialRingsNeZeroPred10 ^ N :=
      PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O _ MatrixLinearNs2250 N h_step_hyp_49280.1 IsPolynomialRingsNeZeroPred10 h_le_hyp_13974 h_step_hyp_30222
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ IsPolynomialRingsNeZeroPred10 ^ N :=
      PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O _ Hc N h_le_hyp_8350.1 IsPolynomialRingsNeZeroPred10 h_le_hyp_13974 h_step_hyp_30222
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ IsPolynomialRingsNeZeroPred10 ^ N := fun k =>
      h_ne_zero_hyp_124 (PolynomialRingsFiniteNs.polynomialRingsDef_536 X) O (X.x k) (PolynomialRingsFiniteNs.artin_galois_prop_lem_3028 (hX k) (by omega))
        IsPolynomialRingsNeZeroPred10 h_le_hyp_13974 h_step_hyp_30222
    have key := PolynomialRingsFiniteNs.matrix_linear_prop_of_matrix_lem X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc hE O h_step_hyp_33722 (IsPolynomialRingsNeZeroPred10 ^ N) h_val_hyp_82 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' h_le_hyp_13974 ?_
      have := PolynomialRingsFiniteNs.polynomial_rings_le_lem_68 hlift g E h_le_hyp_1616
      rw [← h_step_hyp_57466] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u polynomial_rings_eq_lem_496 hbO hu0 _
      have hvol : O.valuation (X.combinatorics_graph_le_lem_16 u) ≤ 1 := by
        rw [PolynomialRingsFiniteNs.matrix_det_val_iff_lem_2, O.valuation_le_one_iff]
        exact h_step_hyp_29204 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem)) ≤ 1 := by
        have := PolynomialRingsFiniteNs.tot_deg_val_le_of_mvpoly_poly_lem O (fun i => X.x i / X.x b) (B ideal_zmod_eventually_lem) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [PolynomialRingsFiniteNs.polynomial_rings_eq_lem_422 X B ideal_zmod_eventually_lem E MatrixLinearNs2250 Hc hE b polynomial_rings_eq_lem_496, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ IsPolynomialRingsNeZeroPred10 ^ N * IsPolynomialRingsNeZeroPred10 ^ N * (IsPolynomialRingsNeZeroPred10 ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h_val_hyp_82 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (IsPolynomialRingsNeZeroPred10 ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end Arithmetic2.Brody
