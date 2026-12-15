module
public import Proofs.MatrixLinear.CorollariesMatrixLinearExistsPart2
public import Proofs.AbelianHeights.CorollariesZmodNeZeroPart3
public import Proofs.PolynomialRings.CorollariesPolynomialRingsLtPart2
public import Proofs.AbelianHeights.CorollariesMvpolyPolyCoeff

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def mvpolyPolyDef_690 (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem abelian_heights_mem_lem_66 {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ mvpolyPolyDef_690 σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem mvpoly_poly_mem_lem_218 {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ mvpolyPolyDef_690 σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem abelian_heights_mem_of_mvpoly_poly_lem_4 {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ mvpolyPolyDef_690 τ) {P : MvPolynomial σ ℂ} (hP : P ∈ mvpolyPolyDef_690 σ) :
    bind₁ f P ∈ mvpolyPolyDef_690 τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (abelian_heights_mem_lem_66 (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem abelian_heights_eq_zero_lem_84 (l : ℕ) (b : Option (Fin l)) : matrixAbsDef_12 l b 1 0 = 0 := by
  cases b <;> simp [matrixAbsDef_12]

private theorem abelian_heights_eq_lem_2162 {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((mvpolyPolyAbsDef_84 l b τ : ℍ) : ℂ) =
      (((matrixAbsDef_12 l b 0 0 : ℤ) : ℂ) * τ + ((matrixAbsDef_12 l b 0 1 : ℤ) : ℂ)) /
        ((matrixAbsDef_12 l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have core_arithmetic_eq_of_has_deriv_lem : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [mvpolyPolyAbsDef_84, matrixAbsDef_12]
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    simp
  | some k =>
    have core_arithmetic_eq_of_has_deriv_lem : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [mvpolyPolyAbsDef_84, matrixAbsDef_12]
    rw [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem]
    simp

private theorem abelian_heights_eq_of_matrix_lem_8 {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (h_step_hyp_41906 : A = γ.1 * matrixAbsDef_12 l b) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀) :
    γ • mvpolyPolyAbsDef_84 l b τ₀ = τ₀ := by
  set w := mvpolyPolyAbsDef_84 l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
    have h_step_hyp_48100 : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [h_step_hyp_48100] at h
    have h_step_hyp_13094 : γ.1 1 1 = 0 := by simpa using h
    have diff_det_eq_of_matrix_lem_6 := γ.2
    rw [Matrix.det_fin_two, h_step_hyp_48100, h_step_hyp_13094] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  have hd : ((matrixAbsDef_12 l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [matrixAbsDef_12, hl.ne']
  obtain ⟨_, hc⟩ := h_mem_hyp_3518
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * matrixAbsDef_12 l b k j := fun i j => by
    rw [h_step_hyp_41906, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, abelian_heights_eq_zero_lem_84] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, abelian_heights_eq_lem_2162 hl]
  field_simp
  linear_combination hc

theorem val_zmod_ne_zero_of_prime_spectrum_ideal_lem (hT : AbelianHeightsStruct128) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (h_mem_hyp_1610 : 5 ≤ l) (combinatorics_graph_ne_zero_lem_98 : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (h_step_hyp_5074 : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_mem_hyp_3518 : CoreArithmeticNs3616 A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (h_step_hyp_60028 : ∀ v, v ≠ 0 → ιM (Ξ v) = abelianHeightsDef_274 k p * absZmodDef_24 k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, h_step_hyp_41906⟩ := matrix_linear_exists_of_matrix_det_lem_6 hl A hA
  have hj : IsIntegral ℤ (discrMatrixDef τ₀) := combinatorics_graph_prop_of_matrix_det_lem_2 hT hl hA h_mem_hyp_3518
  have h_log_le_hyp_1084 : γ • mvpolyPolyAbsDef_84 l b τ₀ = τ₀ := abelian_heights_eq_of_matrix_lem_8 hl.pos h_step_hyp_41906 h_mem_hyp_3518
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have h_lt_hyp_2278 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_det_le_hyp_4 : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact h_lt_hyp_2278
  have h_step_hyp_25874 : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v core_arithmetic_eq_lem_15176 h => core_arithmetic_eq_lem_15176 (eq_zero_of_mulVec_eq_zero h_det_le_hyp_4 h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v core_arithmetic_eq_lem_15176 => smul_ne_zero h_lt_hyp_2278 core_arithmetic_eq_lem_15176
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ₀ with hW
  have h_ne_zero_hyp_1952 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v core_arithmetic_eq_lem_15176 =>
    abelian_heights_prop_of_prime_zmod_lem_6 hT k p hj core_arithmetic_eq_lem_15176
  have h_ne_zero_hyp_1688 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v core_arithmetic_eq_lem_15176 => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [h_step_hyp_60028 v core_arithmetic_eq_lem_15176]; exact h_ne_zero_hyp_1952 v core_arithmetic_eq_lem_15176
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if core_arithmetic_eq_lem_15176 : v = 0 then 0 else ⟨Ξ v, h_ne_zero_hyp_1688 v core_arithmetic_eq_lem_15176⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v core_arithmetic_eq_lem_15176 => by simp [O, core_arithmetic_eq_lem_15176]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v core_arithmetic_eq_lem_15176 => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v core_arithmetic_eq_lem_15176, h_step_hyp_60028 v core_arithmetic_eq_lem_15176]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := ideal_mem_of_mvpoly_poly_lem_42 hl w' h_step_hyp_5074 s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have zmodDef_48 : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have h_mem_hyp_2002 : ∀ v, v ≠ 0 → v ∈ s := fun v core_arithmetic_eq_lem_15176 => Finset.mem_filter.2 ⟨Finset.mem_univ _, core_arithmetic_eq_lem_15176⟩
    rcases key with h | h
    · left
      intro v core_arithmetic_eq_lem_15176
      have := zmodDef_48 _ (h v (h_mem_hyp_2002 v core_arithmetic_eq_lem_15176))
      rwa [map_sub, map_pow, hO _ (h_step_hyp_25874 v core_arithmetic_eq_lem_15176), hO v core_arithmetic_eq_lem_15176] at this
    · right
      intro v core_arithmetic_eq_lem_15176
      have := zmodDef_48 _ (h v (h_mem_hyp_2002 v core_arithmetic_eq_lem_15176))
      rwa [map_sub, map_pow, hO _ (h_step_hyp_25874 v core_arithmetic_eq_lem_15176), hO _ (hlv v core_arithmetic_eq_lem_15176)] at this
  · intro m
    have h_le_hyp_9492 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with core_arithmetic_eq_lem_23628 | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) core_arithmetic_eq_lem_23628
        interval_cases l
        · omega
        · norm_num at hl
      · exact combinatorics_graph_ne_zero_lem_98 ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ mvpolyPolyDef_690 _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (mvpoly_poly_mem_lem_218 a)
          (abelian_heights_mem_lem_66 (h_ne_zero_hyp_1952 _ (h_step_hyp_25874 a (hmem a ha))))
      · exact mvpoly_poly_mem_lem_218 a
    have log_height_le_lem_26 : IsIntegral ℤ ((bind₁ f (mvpolyPolyZmodDef k p l τ₀)).coeff m / l) := by
      have h_ne_zero_hyp_608 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : mvpolyPolyZmodDef k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * mvpolyPolyZmodDef k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h_ne_zero_hyp_608, C_1, one_mul]
      have h_step_hyp_44744 : C (l : ℂ)⁻¹ * mvpolyPolyZmodDef k p l τ₀ ∈ mvpolyPolyDef_690 _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact coeff_prop_of_prime_zmod_lem hT k p l hl h_le_hyp_9492 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ h_ne_zero_hyp_608]
      exact abelian_heights_mem_of_mvpoly_poly_lem_4 hf h_step_hyp_44744 m
    have coreArithmeticDef_430 : bind₁ f (mvpolyPolyZmodDef k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [mvpolyPolyZmodDef]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have h_step_hyp_47346 : G = γ.1.map ((↑) : ℤ → ZMod p) * (matrixAbsDef_12 l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, h_step_hyp_41906]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.val_fld_6510 k p γ ((matrixAbsDef_12 l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (mvpolyPolyAbsDef_84 l b τ₀)
        rw [h_log_le_hyp_1084, Matrix.mulVec_mulVec, ← h_step_hyp_47346] at this
        change (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (mvpolyPolyZmodDef k p l τ₀)) := by
      rw [coreArithmeticDef_430]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (h_step_hyp_25874 a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have matrix_linear_eq_lem_9940 : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, matrix_linear_eq_lem_9940]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (mvpolyPolyZmodDef k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have h_ne_zero_hyp_608 : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (mvpolyPolyZmodDef k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact log_height_le_lem_26.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have polynomial_rings_eq_lem_148 : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [polynomial_rings_eq_lem_148]
    exact Ideal.mul_mem_right _ _ h_step_hyp_5074

end Corollaries
