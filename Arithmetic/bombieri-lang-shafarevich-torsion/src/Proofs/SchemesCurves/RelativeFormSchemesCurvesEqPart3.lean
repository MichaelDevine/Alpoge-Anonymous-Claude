import Proofs.CombinatoricsGraph.RelativeFormHouseMvpolyPoly6

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

open CombinatoricsGraphHouseNs in
theorem schemes_curves_eq_lem_934 : IsMvpolyPolyLogHeightExistsPred → IsFinrankLogExpExistsPred := by
  intro hC L _ ι _ G δ t H v ht hH core_arithmetic_eq_lem_15176
  classical
  let w : ι → (Fin δ → Option (Option (Fin G))) → 𝓞 L := fun i m => ⟨v i m, ((core_arithmetic_eq_lem_15176 i).2 m).1⟩
  have hw : ∀ i m, house (algebraMap (𝓞 L) L (w i m)) ≤ Real.exp H := fun i m => ((core_arithmetic_eq_lem_15176 i).2 m).2
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin G) (injDef_144 L)) :=
    MvPolynomial.map_injective _ mvpoly_poly_inj_eq_lem_22
  have hrel : ∀ i, mvpolyPolyAbsDef_2 (v i) = (sum_eq_lem_32 (w i)).map (MvPolynomial.map (injDef_144 L)) := by
    intro i
    rw [abelian_heights_eq_lem_336, combinatorics_graph_eq_lem_2678]
    rfl
  set P : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => sum_eq_lem_32 (w i)
  have h_eq_hyp_4996 : ∀ i, 1 ≤ (P i).natDegree := by
    intro i
    have := (core_arithmetic_eq_lem_15176 i).1.1
    rwa [hrel i, Polynomial.natDegree_map_eq_of_injective hinj] at this
  have h_step_hyp_54136 : ∀ i, (P i).natDegree ≤ δ := fun i => poly_nat_deg_sum_le_lem_2 _
  have hP0 : ∀ i, P i ≠ 0 := fun i => Polynomial.ne_zero_of_natDegree_gt (h_eq_hyp_4996 i)
  set l : ι → MvPolynomial (Fin G) (𝓞 L) := fun i => (P i).leadingCoeff
  set Φ : ι → (MvPolynomial (Fin G) (𝓞 L))[X] := fun i => (P i).integralNormalization
  set r : ι → MvPolynomial (Fin G) (𝓞 L) :=
    fun i => (Φ i).resultant (Polynomial.derivative (Φ i))
  have h_ne_zero_hyp_608 : ∀ i, l i ≠ 0 := fun i => Polynomial.leadingCoeff_ne_zero.mpr (hP0 i)
  have hr0 : ∀ i, r i ≠ 0 := fun i =>
    poly_deriv_ne_zero_of_mvpoly_lem_8 _ (by rw [← hrel i]; exact (core_arithmetic_eq_lem_15176 i).1)
  have h_step_hyp_29972 : ∀ i, (Φ i).natDegree = (P i).natDegree :=
    fun i => Polynomial.natDegree_integralNormalization
  have h_step_hyp_55978 : ∀ i, (Polynomial.derivative (Φ i)).natDegree ≤ δ :=
    fun i => (Polynomial.natDegree_derivative_le _).trans (by rw [h_step_hyp_29972]; have := h_step_hyp_54136 i; omega)
  set D : ℕ := Fintype.card ι * (δ + 2 * δ * (δ + δ * δ)) with hD
  set Q := ∏ i, l i * r i with h_step_hyp_55996
  have h_ne_zero_hyp_604 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (h_ne_zero_hyp_608 i) (hr0 i)
  have h_step_hyp_54754 : ∀ i k, ((Φ i).coeff k).totalDegree ≤ δ + δ * δ := fun i k =>
    coeff_tot_deg_le_of_mvpoly_poly_lem _ (fun k => coeff_tot_deg_le_lem_6 _ k) (h_step_hyp_54136 i) k
  have val_fld_6416 : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (l i * r i).totalDegree ≤ ∑ _i : ι, (δ + 2 * δ * (δ + δ * δ)) := by
          refine Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact coeff_tot_deg_le_lem_6 _ _
          · refine (tot_deg_le_of_mvpoly_poly_lem_330 _ _ _ _ (δ + δ * δ) (h_step_hyp_54754 i)
              (poly_deriv_le_of_mvpoly_lem_6 _ _ (h_step_hyp_54754 i))).trans ?_
            have h1 := h_step_hyp_55978 i
            have h2 : (Φ i).natDegree ≤ δ := by rw [h_step_hyp_29972]; exact h_step_hyp_54136 i
            have : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by omega
            calc _ ≤ 2 * δ * (δ + δ * δ) := Nat.mul_le_mul_right _ this
              _ = _ := rfl
      _ = D := by simp [hD]
  obtain ⟨u₀, h_ne_zero_hyp_810, h_step_hyp_42156⟩ := mvpoly_poly_ne_zero_lem_8 Q h_ne_zero_hyp_604 D val_fld_6416
  have h_card_le_hyp_328 : Fintype.card ι ≤ t := by omega
  have h_norm_lt_hyp_96 : δ ≤ t := by omega
  have h_le_hyp_7066 : G ≤ t := by omega
  have h_step_hyp_16722 : finrank ℚ L ≤ t := by omega
  set M : ℝ := (t : ℝ) + 2 with hM
  have h_step_hyp_44440 : (D : ℝ) ≤ M ^ 5 := by
    have : D ≤ t * (t + 2 * t * (t + t * t)) := by
      rw [hD]
      exact Nat.mul_le_mul h_card_le_hyp_328 (by gcongr)
    calc (D : ℝ) ≤ ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ M ^ 5 := by
        have : 0 ≤ M ^ 5 - ((t * (t + 2 * t * (t + t * t)) : ℕ) : ℝ) := by
          rw [hM]; push_cast; ring_nf; positivity
        linarith
  have hN1 : (1 : ℝ) ≤ M ^ 5 :=
    one_le_pow₀ (by rw [hM]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have hu : ∀ j, |(u₀ j : ℝ)| ≤ M ^ 5 := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (h_ne_zero_hyp_810 j).1)]
    exact (show ((u₀ j : ℤ) : ℝ) ≤ D by exact_mod_cast (h_ne_zero_hyp_810 j).2).trans h_step_hyp_44440
  set B₀ : ℝ := ((G : ℝ) + 2) ^ δ * Real.exp H * (M ^ 5) ^ δ
  have h_le_hyp_3196 : 1 ≤ B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (Real.one_le_exp hH)) (one_le_pow₀ hN1)
  set E : ℝ := ((δ : ℝ) + 1) * B₀ ^ δ
  have val_fld_2826 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_le_hyp_3196)
  set H' : ℝ := M ^ 6 * (1 + H) with h_lt_hyp_1960
  have hbound : ((2 * δ).factorial : ℝ) * E ^ (2 * δ) ≤ Real.exp H' :=
    exp_le_lem_402 t δ G h_norm_lt_hyp_96 h_le_hyp_7066 H (M ^ 5) hH hN1 le_rfl
  have h_mem_hyp_1110 : ∀ i k, house (mvpolyPolyDef_682 L u₀ ((P i).coeff k)) ≤ B₀ := fun i k =>
    exp_coeff_le_of_abs_lem u₀ (w i) H (M ^ 5) hN1 hu (hw i) k
  have h_step_hyp_674 : ∀ i k, house (mvpolyPolyDef_682 L u₀ ((Φ i).coeff k)) ≤ B₀ ^ δ := fun i k =>
    coeff_le_of_mvpoly_poly_lem_14 u₀ _ B₀ h_le_hyp_3196 (h_mem_hyp_1110 i) (h_eq_hyp_4996 i) (h_step_hyp_54136 i) k
  have hl : ∀ i, house (mvpolyPolyDef_682 L u₀ (l i)) ≤ Real.exp H' := by
    intro i
    have hδ1 : 1 ≤ δ := (h_eq_hyp_4996 i).trans (h_step_hyp_54136 i)
    calc house (mvpolyPolyDef_682 L u₀ (l i)) ≤ B₀ := h_mem_hyp_1110 i _
      _ ≤ B₀ ^ δ := le_self_pow₀ h_le_hyp_3196 (by omega)
      _ ≤ E := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ E ^ (2 * δ) := le_self_pow₀ val_fld_2826 (by omega)
      _ ≤ ((2 * δ).factorial : ℝ) * E ^ (2 * δ) :=
        le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      _ ≤ _ := hbound
  have hr : ∀ i, house (mvpolyPolyDef_682 L u₀ (r i)) ≤ Real.exp H' := by
    intro i
    have h_nat_deg_le_hyp_72 : (Φ i).natDegree ≤ δ := by rw [h_step_hyp_29972]; exact h_step_hyp_54136 i
    have e : mvpolyPolyDef_682 L u₀ (r i) = ((Φ i).map (mvpolyPolyDef_682 L u₀)).resultant
        ((Polynomial.derivative (Φ i)).map (mvpolyPolyDef_682 L u₀)) (Φ i).natDegree
        (Polynomial.derivative (Φ i)).natDegree := by
      rw [Polynomial.resultant_map_map]
    rw [e]
    refine (combinatorics_graph_le_of_coeff_lem _ _ _ _ E (by linarith) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [Polynomial.coeff_map]
      exact (h_step_hyp_674 i k).trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [Polynomial.coeff_map]
      refine (poly_deriv_le_of_mvpoly_lem_4 u₀ _ _ (by positivity) (h_step_hyp_674 i) h_nat_deg_le_hyp_72 k).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine le_trans ?_ hbound
      have hs : (Φ i).natDegree + (Polynomial.derivative (Φ i)).natDegree ≤ 2 * δ := by
        have := h_step_hyp_55978 i; omega
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hs) (pow_le_pow_right₀ val_fld_2826 hs)
        (by positivity) (by positivity)
  let y : ι ⊕ ι → L := Sum.elim (fun i => mvpolyPolyDef_682 L u₀ (l i)) (fun i => mvpolyPolyDef_682 L u₀ (r i))
  have hy : ∀ k, IsIntegral ℤ (y k) ∧ house (y k) ≤ Real.exp H' := by
    rintro (i | i)
    · exact ⟨RingOfIntegers.isIntegral_coe _, hl i⟩
    · exact ⟨RingOfIntegers.isIntegral_coe _, hr i⟩
  have prop_fld_520 : 0 ≤ H' := by positivity
  obtain ⟨n, core_arithmetic_le_lem_1142, h_step_hyp_63368, h_step_hyp_42086⟩ := (hC L (ι ⊕ ι) y).2 H' prop_fld_520 hy
  have coeff_ne_zero_of_val_lem : ∀ i, mvpolyPolyDef_682 L u₀ (l i) ≠ 0 ∧ mvpolyPolyDef_682 L u₀ (r i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (by rwa [h_step_hyp_55996, map_prod] at h_step_hyp_42156) i (Finset.mem_univ _)
    rw [map_mul] at h
    have h_eq_hyp_3710 := IsFractionRing.injective (𝓞 L) L
    exact ⟨(map_ne_zero_iff _ h_eq_hyp_3710).mpr (left_ne_zero_of_mul h),
      (map_ne_zero_iff _ h_eq_hyp_3710).mpr (right_ne_zero_of_mul h)⟩
  refine ⟨u₀, n, core_arithmetic_le_lem_1142, ?_, fun i => ?_⟩
  · refine h_step_hyp_63368.trans ?_
    rw [Fintype.card_sum]
    have h1 : ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) ≤ 2 * t := by
      exact_mod_cast (by omega : Fintype.card ι + Fintype.card ι ≤ 2 * t)
    have h2 : (finrank ℚ L : ℝ) ≤ t := by exact_mod_cast h_step_hyp_16722
    have h3 : 2 * (t : ℝ) * t ≤ M ^ 3 := by
      have : 0 ≤ M ^ 3 - 2 * (t : ℝ) * t := by rw [hM]; ring_nf; positivity
      linarith
    calc ((Fintype.card ι + Fintype.card ι : ℕ) : ℝ) * (finrank ℚ L * H')
        ≤ (2 * t) * (t * H') := by gcongr
      _ = (2 * t * t) * M ^ 6 * (1 + H) := by rw [h_lt_hyp_1960]; ring
      _ ≤ M ^ 3 * M ^ 6 * (1 + H) := by gcongr
      _ = (t + 2) ^ 9 * (1 + H) := by rw [hM]; ring
  · rw [hrel i, Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.integralNormalization_map _ _ ((map_ne_zero_iff _ hinj).mpr (h_ne_zero_hyp_608 i))]
    obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Φ i)
      (Polynomial.derivative (Φ i)) le_rfl le_rfl (Or.inl (by rw [h_step_hyp_29972]; have := h_eq_hyp_4996 i; omega))
    refine ⟨(Polynomial.monic_integralNormalization (hP0 i)).map _, ?_,
      ⟨mvpoly_poly_prop_lem_196 _, fun k => by rw [Polynomial.coeff_map]; exact mvpoly_poly_prop_lem_196 _⟩, ?_,
      ⟨p.map (MvPolynomial.map (injDef_144 L)), q.map (MvPolynomial.map (injDef_144 L)),
        MvPolynomial.map (injDef_144 L) (r i), fun k => ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact Polynomial.natDegree_map_le.trans
        (by rw [Polynomial.natDegree_integralNormalization]; exact h_step_hyp_54136 i)
    · rw [mvpoly_poly_eq_lem_2230]
      exact h_step_hyp_42086 (Sum.inl i) (coeff_ne_zero_of_val_lem i).1
    · rw [Polynomial.coeff_map]; exact mvpoly_poly_prop_lem_196 _
    · rw [Polynomial.coeff_map]; exact mvpoly_poly_prop_lem_196 _
    · have := congrArg (Polynomial.map (MvPolynomial.map (injDef_144 L))) e
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at this
      rw [Polynomial.derivative_map, ← this]
      ring
    · rw [mvpoly_poly_eq_lem_2230]
      exact h_step_hyp_42086 (Sum.inr i) (coeff_ne_zero_of_val_lem i).2

end CoreArithmeticNs2522.RelativeForm
