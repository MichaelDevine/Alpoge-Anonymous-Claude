import Proofs.NumberField.NumberFieldMvpolyPoly7

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

open NumberFieldMvpolyNs3 in
theorem aux_sym_2704 : auxDef_132 → numberFieldFinrankExpDef_8 := by
  intro hC L _ ι _ G δ t H v ht hH aux_sym_6589
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((aux_sym_6589 i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((aux_sym_6589 i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (ringHomAlgHomDef_71 L)) :=
    MvPolynomial.map_injective _ aux_injective_lem_262
  have hrel : ∀ i, aux_sym_282 (v i) = (aux_sym_198 (w i)).map (MvPolynomial.map (ringHomAlgHomDef_71 L)) := by
    intro i
    rw [aux_lem_3786, eq_of_option_lem_32]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => aux_sym_198 (w i)
  have h_step_28935 : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (aux_sym_6589 i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have h_step_47915 : ∀ i, (P i).natDegree ≤ δ := fun i => poly_le_lem_7 _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (h_step_28935 i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have h_step_17229 : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    poly_ne_zero_of_mvpoly_lem _ (by rw [← hrel i]; exact (aux_sym_6589 i).1)
  have h_step_26462 : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have h_step_49572 : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [h_step_26462]; have := h_step_47915 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with h_step_49587
  have h_step_17208 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (h_step_17229 i) (hr0 i)
  have h_step_48488 : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    mvpoly_coeff_le_of_poly_lem _ (fun k => mvpoly_coeff_le_of_option_lem _ k) (h_step_47915 i) k
  have aux_sym_10487 : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact mvpoly_coeff_le_of_option_lem _ _
          · refine (mvpoly_poly_le_of_coeff_lem_5 _ _ _ _ (δ + δ * δ) (h_step_48488 i)
              (mvpoly_coeff_le_lem_27 _ _ (h_step_48488 i))).trans ?_
            have h1 := h_step_49572 i
            have h2 : (Φ i).natDegree ≤ δ := by rw [h_step_26462]; exact h_step_47915 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, h_step_22970, h_step_37183⟩ := aux_lem_593 Q h_step_17208 D aux_sym_10487
  have h_step_41325 : Fintype.card ι ≤ t := by omega
  have h_step_54808 : δ ≤ t := by omega
  have h_step_25335 : G ≤ t := by omega
  have h_step_14728 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have h_step_39252 : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul h_step_41325 (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (h_step_22970 j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (h_step_22970 j).2).trans h_step_39252
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have h_step_11703 : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have aux_sym_4735 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_step_11703)
  set H' : ℝ := M ^ 6 * (1 + H) with h_step_47210
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    aux_lem_19674 t δ G h_step_54808 h_step_25335 H (M ^ 5) hH hN1 le_rfl
  have h_step_13890 : ∀ i k, house (mvpolyRingHomAlgHomDef_9 L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    exp_coeff_le_of_alg_hom_lem u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have h_step_547 : ∀ i k, house (mvpolyRingHomAlgHomDef_9 L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    coeff_le_of_mvpoly_poly_lem u₀ _ B₀ h_step_11703 (h_step_13890 i) (h_step_28935 i) (h_step_47915 i) k
  have hl : ∀ i, house (mvpolyRingHomAlgHomDef_9 L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (h_step_28935 i).trans (h_step_47915 i)
    calc house (mvpolyRingHomAlgHomDef_9 L u₀ (l i)) ≤ B₀ := h_step_13890 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ h_step_11703 (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ aux_sym_4735 (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (mvpolyRingHomAlgHomDef_9 L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have h_step_31988 : (Φ i).natDegree ≤ δ := by rw [h_step_26462]; exact h_step_47915 i
    have e : mvpolyRingHomAlgHomDef_9 L u₀ (r i) = ((Φ i).map (mvpolyRingHomAlgHomDef_9 L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (mvpolyRingHomAlgHomDef_9 L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (poly_le_of_coeff_lem _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (h_step_547 i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (poly_coeff_le_of_mvpoly_lem_9 u₀ _ _ (by positivity) (h_step_547 i) h_step_31988 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := h_step_49572 i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ aux_sym_4735 hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => mvpolyRingHomAlgHomDef_9 L u₀ (l i)) (fun i => mvpolyRingHomAlgHomDef_9 L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have aux_sym_2871 : 0 ≤ H' := by positivity
  obtain ⟨n, aux_sym_1930, h_step_56121, h_step_37121⟩ := (hC L (ι ⊕ ι) y).2 H' aux_sym_2871 hy
  have aux_sym_8036 : ∀ i, mvpolyRingHomAlgHomDef_9 L u₀ (l i) ≠ 0 ∧ mvpolyRingHomAlgHomDef_9 L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [h_step_49587, map_prod] at h_step_37183) i (Finset.mem_univ _)
    rw [map_mul] at h
    have h_step_21043 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ h_step_21043).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ h_step_21043).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, aux_sym_1930, ?_, fun i => ?_⟩
  · refine h_step_56121.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast h_step_14728
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [h_step_47210]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (h_step_17229 i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [h_step_26462]; have := h_step_28935 i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨mvpoly_lem_154 _, fun k => by rw [Polynomial.coeff_map]; exact mvpoly_lem_154 _⟩, ?_,
      ⟨p.map (MvPolynomial.map (ringHomAlgHomDef_71 L)), q.map (MvPolynomial.map (ringHomAlgHomDef_71 L)),
        MvPolynomial.map (ringHomAlgHomDef_71 L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact h_step_47915 i)
    · rw [mvpoly_alg_hom_eq_lem_62]
      exact h_step_37121 (Sum.inl i) (aux_sym_8036 i).1
    · rw [Polynomial.coeff_map]; exact mvpoly_lem_154 _
    · rw [Polynomial.coeff_map]; exact mvpoly_lem_154 _
    · have := congrArg (Polynomial.map (MvPolynomial.map (ringHomAlgHomDef_71 L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [mvpoly_alg_hom_eq_lem_62]
      exact h_step_37121 (Sum.inr i) (aux_sym_8036 i).2

end AuxNs4304.AuxNs108
