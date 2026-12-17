module

public import Mathlib
public import Proofs.MvPolynomial.MvpolyPolyMatrix43

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs109

open MvPolynomial

private def aux_sym_8056 {σ K : Type} [Field K] (u : σ → Kˣ) :
    MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  AlgEquiv.ofAlgHom (aeval fun s => C (u s : K) * X s) (aeval fun s => C (↑(u s)⁻¹ : K) * X s)
    (by ext s : 1; simp [← mul_assoc, ← C_mul])
    (by ext s : 1; simp [← mul_assoc, ← C_mul])

private theorem coeff_prod_eq_of_mvpoly_lem {σ K : Type} [Field K] (u : σ → Kˣ)
    (p : MvPolynomial σ K) (d : σ →₀ ℕ) :
    (aux_sym_8056 u p).coeff d = (d.prod fun s n => (u s : K) ^ n) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e r =>
    have : aux_sym_8056 u (monomial e r) = monomial e (r * e.prod fun s n => (u s : K) ^ n) := by
      rw [monomial_eq, monomial_eq, C_mul, mul_assoc, map_finsuppProd C]
      simp only [aux_sym_8056, AlgEquiv.ofAlgHom_apply, map_mul, aeval_C, algebraMap_eq,
        map_finsuppProd, map_pow, aeval_X, mul_pow, Finsupp.prod_mul]
    rw [this, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

private theorem ne_zero_of_mvpoly_finset_lem {σ : Type} (s : Finset (MvPolynomial σ ℚ)) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ P ∈ s, C (D : ℚ) * P ∈ Set.range (map (Int.castRingHom ℚ)) := by
  classical
  obtain ⟨⟨D, hD⟩, h_step_51091⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ) (s.biUnion coeffs)
  refine ⟨D, nonZeroDivisors.ne_zero hD, fun P hP => mem_range_map_iff_coeffs_subset.mpr ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_C_mul]
  have aux_sym_8036 : P.coeff d ≠ 0 := by
    rw [mem_support_iff, coeff_C_mul] at hd
    exact right_ne_zero_of_mul hd
  obtain ⟨z, hz⟩ := h_step_51091 _ (Finset.mem_biUnion.mpr
    ⟨P, hP, mem_coeffs_iff.mpr ⟨d, mem_support_iff.mpr aux_sym_8036, rfl⟩⟩)
  exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩

theorem aux_lem_10722 : auxDef_1981 := by
  rintro g M ⟨η, _, _, wt, J, aux_sym_6132, value, aux_sym_5952, hhom, hint, hwt, aux_sym_1515, hframe, hclosed⟩
  classical
  choose q hqm h_step_43330 using hint
  obtain ⟨N, hN, h_step_39293⟩ := ne_zero_of_mvpoly_finset_lem
    (Finset.univ.biUnion fun y => (Finset.range ((q y).natDegree + 1)).image (q y).coeff)
  have h_step_3798 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  set u : aux_sym_10374 g M ⊕ η → ℚˣ := Sum.elim 1 fun _ => Units.mk0 (N : ℚ) h_step_3798 with hu
  set σ := aux_sym_8056 u with hσ
  set ψ : MvPolynomial (aux_sym_10374 g M ⊕ η) ℤ →+* MvPolynomial (aux_sym_10374 g M ⊕ η) ℚ :=
    σ.toRingEquiv.toRingHom.comp (map (Int.castRingHom ℚ)) with hψ
  have h_step_41002 : ∀ y, ψ (X (Sum.inr y)) = C (N : ℚ) * X (Sum.inr y) := by
    intro y; simp [hψ, hσ, hu, aux_sym_8056]
  have h_step_18336 : ψ.comp (rename Sum.inl).toRingHom =
      (rename Sum.inl).toRingHom.comp (map (Int.castRingHom ℚ)) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [hψ]) fun a => ?_
    simp [hψ, hσ, hu, aux_sym_8056]
  have hcoeff : ∀ G d, (ψ G).coeff d =
      (d.prod fun s n => (u s : ℚ) ^ n) *
        (G.coeff d : ℚ) := by
    intro G d
    simp [hψ, hσ, coeff_prod_eq_of_mvpoly_lem, coeff_map]
  have heval : ∀ τ G,
      aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => (N : ℂ) * value y τ) G =
      aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => value y τ) (ψ G) := by
    intro τ G
    have := MvPolynomial.ringHom_ext
      (f := (aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y =>
        (N : ℂ) * value y τ)).toRingHom)
      (g := (aeval (Sum.elim (fun a => matrixComplexDef_138 M τ a) fun y => value y τ)).toRingHom.comp ψ)
      (fun r => by simp [hψ]) (by rintro (a | y) <;> simp [hψ, hσ, hu, aux_sym_8056])
    exact DFunLike.congr_fun this G
  refine ⟨η, inferInstance, inferInstance, wt, J.comap ψ, fun f => X (Sum.inr (aux_sym_6132 f)),
    fun y τ => N * value y τ, N, Int.cast_ne_zero.mpr hN, Ideal.comap_isPrime ψ J, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro G hG m
    rw [Ideal.mem_comap] at hG ⊢
    convert hhom _ hG m using 1
    ext d
    rw [hcoeff, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent, hcoeff]
    split_ifs <;> simp
  · intro y
    have hlift : (q y).scaleRoots (C (N : ℚ)) ∈ Polynomial.lifts (map (Int.castRingHom ℚ)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      rw [Polynomial.coeff_scaleRoots]
      rcases lt_trichotomy i (q y).natDegree with hi | rfl | hi
      · obtain ⟨G, hG⟩ := h_step_39293 _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
        refine ⟨C (N ^ k) * G, ?_⟩
        rw [hk, show i + k + 1 - i = k + 1 by omega, map_mul, hG, map_C]
        simp only [eq_intCast, Int.cast_pow, C_pow, pow_succ]
        ring
      · exact ⟨1, by simp [(hqm y).coeff_natDegree]⟩
      · exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]⟩
    obtain ⟨q', h_step_5571, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
      ((Polynomial.monic_scaleRoots_iff _).mpr (hqm y))
    refine ⟨q', hq', ?_⟩
    rw [Ideal.mem_comap, Polynomial.hom_eval₂, h_step_18336, ← Polynomial.eval₂_map, h_step_5571, h_step_41002,
      show C (N : ℚ) * X (Sum.inr y) = (rename Sum.inl).toRingHom (C (N : ℚ)) * X (Sum.inr y) by
        simp, Polynomial.scaleRoots_eval₂_mul]
    exact J.mul_mem_left _ (h_step_43330 y)
  · intro f
    simpa [hwt] using isWeightedHomogeneous_X ℤ (Sum.elim (fun _ => 1) wt) (Sum.inr (aux_sym_6132 f))
  · intro G
    rw [Ideal.mem_comap, aux_sym_1515]
    refine forall_congr' fun τ => imp_congr_right fun _ => ?_
    rw [heval]
  · intro τ hτ f
    simp [hframe τ hτ]
  · have aux_sym_5060 : Ideal.map (map (Int.castRingHom ℚ)) (J.comap ψ) = J.comap σ := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun G hG => by simpa [hψ] using hG)
        fun P hP => ?_
      obtain ⟨D, hD, h_step_42762⟩ := ne_zero_of_mvpoly_finset_lem {P}
      obtain ⟨G, hG⟩ := h_step_42762 P (Finset.mem_singleton_self P)
      have h_step_37741 : G ∈ J.comap ψ := by
        rw [Ideal.mem_comap, hψ, RingHom.comp_apply, hG]
        simpa using J.mul_mem_left (C (D : ℚ)) hP
      have h_step_3513 : C (D : ℚ) * P ∈ Ideal.map (map (Int.castRingHom ℚ)) (J.comap ψ) := by
        rw [← hG]
        exact Ideal.mem_map_of_mem _ h_step_37741
      have := Ideal.mul_mem_left _ (C (D : ℚ)⁻¹) h_step_3513
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast hD), C_1, one_mul] at this
    rw [aux_sym_5060]
    have := hclosed
    exact IsIntegrallyClosed.of_equiv (Ideal.quotientEquiv (J.comap σ) J σ.toRingEquiv
      (Ideal.map_comap_of_surjective _ σ.surjective J).symm).symm

end aux_sym_5167.aux_sym_6953.AuxNs109
