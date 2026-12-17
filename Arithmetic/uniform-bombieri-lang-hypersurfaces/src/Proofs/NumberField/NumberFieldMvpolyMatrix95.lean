module
public import Proofs.NumberField.NumberFieldMatrixDetEq17
public import Proofs.NumberField.NumberFieldMatrixDetNeZero6
public import Proofs.NumberField.NumberFieldMvpolyMatrixLt3
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq29

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def mvpolySubringCoeffDef (σ : Type) : Subring (MvPolynomial σ ℂ) where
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

private theorem mem_of_complex_lem_104 {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ mvpolySubringCoeffDef σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem mvpoly_complex_mem_lem_5 {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ mvpolySubringCoeffDef σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem mem_of_mvpoly_complex_lem_5 {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ mvpolySubringCoeffDef τ) {P : MvPolynomial σ ℂ} (hP : P ∈ mvpolySubringCoeffDef σ) :
    bind₁ f P ∈ mvpolySubringCoeffDef τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (mem_of_complex_lem_104 (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem eq_zero_of_option_lem_5 (l : ℕ) (b : Option (Fin l)) : aux_sym_9933 l b 1 0 = 0 := by
  cases b <;> simp [aux_sym_9933]

private theorem complex_of_option_lem_2 {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((aux_sym_10341 l b τ : ℍ) : ℂ) =
      (((aux_sym_9933 l b 0 0 : ℤ) : ℂ) * τ + ((aux_sym_9933 l b 0 1 : ℤ) : ℂ)) /
        ((aux_sym_9933 l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [aux_sym_10341, aux_sym_9933]
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
    simp
  | some k =>
    have aux_sym_6739 : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [aux_sym_10341, aux_sym_9933]
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
    simp

private theorem eq_of_matrix_option_lem_2 {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (h_step_36980 : A = γ.1 * aux_sym_9933 l b) (h_step_45515 : aux_sym_9908 A τ₀ τ₀) :
    γ • aux_sym_10341 l b τ₀ = τ₀ := by
  set w := aux_sym_10341 l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have aux_sym_6739 := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at aux_sym_6739
    have h_step_42554 : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 aux_sym_6739
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [h_step_42554] at h
    have h_step_11541 : γ.1 1 1 = 0 := by simpa using h
    have aux_sym_6395 := γ.2
    rw [Matrix.det_fin_two, h_step_42554, h_step_11541] at aux_sym_6395
    simp at aux_sym_6395
  have hd : ((aux_sym_9933 l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [aux_sym_9933, hl.ne']
  obtain ⟨_, hc⟩ := h_step_45515
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * aux_sym_9933 l b k j := fun i j => by
    rw [h_step_36980, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, eq_zero_of_option_lem_5] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, complex_of_option_lem_2 hl]
  field_simp
  linear_combination hc

theorem aux_sym_8741 (hT : AuxStruct167) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (h_step_20083 : 5 ≤ l) (aux_sym_2101 : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (h_step_4469 : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_step_45515 : aux_sym_9908 A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (h_step_53136 : ∀ v, v ≠ 0 → ιM (Ξ v) = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, h_step_36980⟩ := option_eq_of_matrix_det_lem hl A hA
  have hj : IsIntegral ℤ (aux_sym_10519 τ₀) := of_matrix_det_lem_28 hT hl hA h_step_45515
  have h_step_49650 : γ • aux_sym_10341 l b τ₀ = τ₀ := eq_of_matrix_option_lem_2 hl.pos h_step_36980 h_step_45515
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have h_step_55512 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_step_23295 : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact h_step_55512
  have h_step_22868 : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v aux_sym_6589 h => aux_sym_6589 (eq_zero_of_mulVec_eq_zero h_step_23295 h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v aux_sym_6589 => smul_ne_zero h_step_55512 aux_sym_6589
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ₀ with hW
  have h_step_52374 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v aux_sym_6589 =>
    complex_of_zmod_prime_lem hT k p hj aux_sym_6589
  have h_step_45854 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v aux_sym_6589 => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [h_step_53136 v aux_sym_6589]; exact h_step_52374 v aux_sym_6589
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if aux_sym_6589 : v = 0 then 0 else ⟨Ξ v, h_step_45854 v aux_sym_6589⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v aux_sym_6589 => by simp [O, aux_sym_6589]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v aux_sym_6589 => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v aux_sym_6589, h_step_53136 v aux_sym_6589]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := mem_of_number_field_mvpoly_lem hl w' h_step_4469 s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have aux_sym_1515 : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have h_step_25680 : ∀ v, v ≠ 0 → v ∈ s := fun v aux_sym_6589 => Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_6589⟩
    rcases key with h | h
    · left
      intro v aux_sym_6589
      have := aux_sym_1515 _ (h v (h_step_25680 v aux_sym_6589))
      rwa [map_sub, map_pow, hO _ (h_step_22868 v aux_sym_6589), hO v aux_sym_6589] at this
    · right
      intro v aux_sym_6589
      have := aux_sym_1515 _ (h v (h_step_25680 v aux_sym_6589))
      rwa [map_sub, map_pow, hO _ (h_step_22868 v aux_sym_6589), hO _ (hlv v aux_sym_6589)] at this
  · intro m
    have h_step_33788 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with aux_sym_10106 | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) aux_sym_10106
        interval_cases l
        · omega
        · norm_num at hl
      · exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ mvpolySubringCoeffDef _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (mvpoly_complex_mem_lem_5 a)
          (mem_of_complex_lem_104 (h_step_52374 _ (h_step_22868 a (hmem a ha))))
      · exact mvpoly_complex_mem_lem_5 a
    have aux_sym_2075 : IsIntegral ℤ ((bind₁ f (mvpolyMatrixZmodDef_4 k p l τ₀)).coeff m / l) := by
      have h_step_17229 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : mvpolyMatrixZmodDef_4 k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * mvpolyMatrixZmodDef_4 k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h_step_17229, C_1, one_mul]
      have h_step_39502 : C (l : ℂ)⁻¹ * mvpolyMatrixZmodDef_4 k p l τ₀ ∈ mvpolySubringCoeffDef _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact coeff_of_zmod_prime_lem hT k p l hl h_step_33788 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ h_step_17229]
      exact mem_of_mvpoly_complex_lem_5 hf h_step_39502 m
    have aux_sym_1682 : bind₁ f (mvpolyMatrixZmodDef_4 k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [mvpolyMatrixZmodDef_4]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have h_step_41855 : G = γ.1.map ((↑) : ℤ → ZMod p) * (aux_sym_9933 l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, h_step_36980]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.fld_2885 k p γ ((aux_sym_9933 l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (aux_sym_10341 l b τ₀)
        rw [h_step_49650, Matrix.mulVec_mulVec, ← h_step_41855] at this
        change (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (mvpolyMatrixZmodDef_4 k p l τ₀)) := by
      rw [aux_sym_1682]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (h_step_22868 a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have aux_sym_7858 : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, aux_sym_7858]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (mvpolyMatrixZmodDef_4 k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have h_step_17229 : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (mvpolyMatrixZmodDef_4 k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact aux_sym_2075.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have aux_sym_446 : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [aux_sym_446]
    exact Ideal.mul_mem_right _ _ h_step_4469

end AuxNs3019
