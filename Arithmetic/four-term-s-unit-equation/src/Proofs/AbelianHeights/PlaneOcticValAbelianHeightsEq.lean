import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace AbelianHeightsValNs

theorem abelian_heights_eq_lem_1788 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    abelianHeightsDef_30 (c • u) = c ^ 8 * abelianHeightsDef_30 u := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Pi.smul_apply, smul_eq_mul]
  ring

theorem log_height_abs_eq_zero_lem (j : Fin 3) : derivDef_2 j 0 = 0 := by
  fin_cases j <;> decide

theorem core_arithmetic_eq_lem_9868 (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem abs_eq_zero_lem_42 (F : Type) [Field F] [CharZero F] (hD : PolynomialRingsNs70) (hC : (polynomial_rings_eq_lem_5214 F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ IsPolynomialRingsPropPred2 a ∧ abelianHeightsDef_30 (a ∘ derivDef_2 j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (derivDef_2 j 3)) • (a ∘ derivDef_2 j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image matrix_linear_eq_of_matrix_lem_4)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ matrix_linear_eq_of_matrix_lem_4 '' polynomial_rings_eq_lem_5214 F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (derivDef_2 j 3) * a (derivDef_2 j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (derivDef_2 j 3) * a (derivDef_2 j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (derivDef_2 j) a, hP.1, mul_zero]
      · simp only [φ, abelian_heights_eq_lem_1788, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, log_height_abs_eq_zero_lem, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (derivDef_2 j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((derivDef_2 j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : PrimeSpectrumLogHeightDiscrStruct) (hD : PolynomialRingsNs70) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ IsPolynomialRingsPropPred2 a ∧ Full S a}.Infinite) : (polynomial_rings_eq_lem_5214 F).Infinite := by
  intro hC
  apply h
  refine ((core_arithmetic_eq_lem_9868 F (ack 13 28 * count_2 (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => abs_eq_zero_lem_42 F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem poly_abs_mem_lem_4 {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem abs_mem_lem_36 {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ polynomial_rings_eq_lem_5214 F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (poly_abs_mem_lem_4 (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem poly_abs_eq_lem_8 {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def schemes_curves_prop_lem_1272 {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem fin_place_ne_of_inj_lem {F : Type} [Field F] [CharZero F] : {x : F | schemes_curves_prop_lem_1272 x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x, q.eval x = schemes_curves_prop_lem_1272 x := by intro x; simp [q, schemes_curves_prop_lem_1272]
  refine (Arithmetic2.LevelSeven.Field.WittSubspaceNs1092.abs_eq_zero_of_poly_lem_4 q ?_).subset ?_
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; norm_num [schemes_curves_prop_lem_1272]
  · intro x hx
    show q.eval x = 0
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem val_le_lem_298 (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem val_mem_lem_38 (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem val_exists_lem_116 (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := val_le_lem_298 v h2
  have h4 := val_mem_lem_38 v h2
  have mvpoly_poly_tot_deg_le_lem_206 : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [mvpoly_poly_tot_deg_le_lem_206, h]; ring)
  have h_val_hyp_66 : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨card_le_lem_444, hkx⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hx0
    have hk : 0 < card_le_lem_444 := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have h_step_hyp_8388 : v.valuation F (x + 1) = WithZero.exp card_le_lem_444 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * card_le_lem_444) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * card_le_lem_444) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have h_step_hyp_7434 : v.valuation F (y ^ 2) = WithZero.exp (3 * card_le_lem_444) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at h_step_hyp_7434; exact WithZero.exp_ne_zero h_step_hyp_7434.symm
    obtain ⟨matrix_linear_eventually_of_submodule_lem_4, h_mvpoly_poly_hyp_4⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hy0
    have hyk : 2 * matrix_linear_eventually_of_submodule_lem_4 = 3 * card_le_lem_444 := by
      rw [map_pow, h_mvpoly_poly_hyp_4, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at h_step_hyp_7434
      push_cast at h_step_hyp_7434
      exact h_step_hyp_7434
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * card_le_lem_444) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have h_eq_hyp_4868 : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [h_val_hyp_66, h_mvpoly_poly_hyp_4, hsq, WithZero.exp_lt_exp]; omega
    have h_val_hyp_272 : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨card_le_lem_444 / 2, ?_⟩, ⟨card_le_lem_444 / 2, ?_⟩, ⟨card_le_lem_444 / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ h_val_hyp_272, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ h_eq_hyp_4868, hsq, WithZero.exp_inj]; omega
    · rw [h_step_hyp_8388, WithZero.exp_inj]; omega
  · have h_val_hyp_234 : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have h_step_hyp_37882 : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨matrix_linear_eventually_of_submodule_lem_4, h_mvpoly_poly_hyp_4⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hy0
      have hk : 0 < matrix_linear_eventually_of_submodule_lem_4 := by rw [h_mvpoly_poly_hyp_4, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, h_mvpoly_poly_hyp_4, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le h_val_hyp_234 with hX1 | hX1
    · obtain ⟨kX, h_step_hyp_880⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hX
      have hk : kX < 0 := by rw [h_step_hyp_880, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, h_step_hyp_880, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have h_subset_hyp_160 : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (h_subset_hyp_160 _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, h_step_hyp_880]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨matrix_linear_eventually_of_submodule_lem_4, h_mvpoly_poly_hyp_4⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hy0
      have hyk : 2 * matrix_linear_eventually_of_submodule_lem_4 = kX := by
        rw [map_pow, h_mvpoly_poly_hyp_4, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [h_val_hyp_66, h_mvpoly_poly_hyp_4, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (h_subset_hyp_160 _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨matrix_linear_eventually_of_submodule_lem_4, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [h_step_hyp_880, WithZero.exp_inj]; omega
    · have h_step_hyp_3412 : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have h_step_hyp_34698 : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact h_step_hyp_3412 _ (by rw [Valuation.map_neg, h_val_hyp_66]; exact h_step_hyp_37882)
      have h_step_hyp_55770 : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := h_step_hyp_3412 _ (by rw [h_val_hyp_66]; exact h_step_hyp_37882)
      obtain ⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hx1
      have deriv_coeff_nat_deg_le_lem_6 : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * linear_recurrence_eq_lem_486) := by
        rw [← Valuation.map_mul, mvpoly_poly_tot_deg_le_lem_206, map_pow, schemes_curves_mem_lem_272, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have matrix_linear_le_lem_796 : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have h_lt_hyp_2224 := lt_of_le_of_ne h_step_hyp_55770 hc.1
        have h_lt_hyp_2150 := lt_of_le_of_ne h_step_hyp_34698 hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ h_lt_hyp_2224 h_lt_hyp_2150
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have h_le_hyp_3308 : linear_recurrence_eq_lem_486 < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' h_step_hyp_55770) h_lt_hyp_2150
          rw [deriv_coeff_nat_deg_le_lem_6, e0, WithZero.exp_lt_exp] at this
          omega
        have h_step_hyp_57098 : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, schemes_curves_mem_lem_272, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have matrixLinearDef_1242 : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, schemes_curves_mem_lem_272, e0, WithZero.exp_lt_exp]; exact h_le_hyp_3308
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ h_step_hyp_57098 matrixLinearDef_1242), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases matrix_linear_le_lem_796 with h1 | h1
      · refine ⟨⟨linear_recurrence_eq_lem_486, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at deriv_coeff_nat_deg_le_lem_6
        exact deriv_coeff_nat_deg_le_lem_6
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨linear_recurrence_eq_lem_486, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at deriv_coeff_nat_deg_le_lem_6
        exact deriv_coeff_nat_deg_le_lem_6

end Val

theorem abelian_heights_prop_lem_378 {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : IsPolynomialRingsPropPred2 s) :
    IsPolynomialRingsPropPred2 (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem artin_galois_prop_lem_1100 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (h_dvd_hyp_98 : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : Full S (c • u) := by
  intro v core_arithmetic_eq_lem_15176 k hk i
  obtain ⟨core_arithmetic_eq_lem_18448, hni⟩ := h_dvd_hyp_98 v core_arithmetic_eq_lem_15176 i
  obtain ⟨matrix_eq_lem_630, hnk⟩ := h_dvd_hyp_98 v core_arithmetic_eq_lem_15176 k
  obtain ⟨IsNormNormLePred, h_cont_hyp_248⟩ := WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, h_cont_hyp_248, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show core_arithmetic_eq_lem_18448 ≤ matrix_eq_lem_630 by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem IsMatrixLinearPropPred {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : schemes_curves_prop_lem_1272 x ≠ 0) : IsPolynomialRingsPropPred2 (matrix_linear_eq_of_matrix_lem_4 (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (matrix_linear_eq_of_matrix_lem_4 (x, y) i) = WithZero.exp (8 * n) := by
  simp only [schemes_curves_prop_lem_1272, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : matrix_linear_eq_of_matrix_lem_4 (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : matrix_linear_eq_of_matrix_lem_4 (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : matrix_linear_eq_of_matrix_lem_4 (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have matrix_linear_eq_lem_9940 : matrix_linear_eq_of_matrix_lem_4 (x, y) 3 = -32 := rfl
  have mvpoly_poly_tot_deg_le_lem_206 : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← mvpoly_poly_tot_deg_le_lem_206, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← mvpoly_poly_tot_deg_le_lem_206, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, matrix_linear_eq_lem_9940]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have matrix_linear_le_lem_662 : matrix_linear_eq_of_matrix_lem_4 (x, y) 0 + matrix_linear_eq_of_matrix_lem_4 (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : matrix_linear_eq_of_matrix_lem_4 (x, y) 2 + matrix_linear_eq_of_matrix_lem_4 (x, y) 3 ≠ 0 := by
      rw [e2, matrix_linear_eq_lem_9940]; intro h; apply h3; linear_combination (-1 / 2) * h
    have h_ne_hyp_266 : matrix_linear_eq_of_matrix_lem_4 (x, y) 0 + matrix_linear_eq_of_matrix_lem_4 (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : matrix_linear_eq_of_matrix_lem_4 (x, y) 1 + matrix_linear_eq_of_matrix_lem_4 (x, y) 3 ≠ 0 := by
      rw [e1, matrix_linear_eq_lem_9940]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have h_ne_zero_hyp_410 : matrix_linear_eq_of_matrix_lem_4 (x, y) 0 + matrix_linear_eq_of_matrix_lem_4 (x, y) 3 ≠ 0 := by
      rw [e0, matrix_linear_eq_lem_9940]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : matrix_linear_eq_of_matrix_lem_4 (x, y) 1 + matrix_linear_eq_of_matrix_lem_4 (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact matrix_linear_le_lem_662 | exact h23 | exact h_ne_hyp_266 | exact h13 | exact h_ne_zero_hyp_410 | exact h12
      | exact (add_comm _ _).trans_ne matrix_linear_le_lem_662 | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne h_ne_hyp_266 | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne h_ne_zero_hyp_410 | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := val_exists_lem_116 v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (polynomial_rings_eq_lem_5214 F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ IsPolynomialRingsPropPred2 a ∧ Full S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ polynomial_rings_eq_lem_5214 F ∧ schemes_curves_prop_lem_1272 P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (abs_mem_lem_36 _ fin_place_ne_of_inj_lem)).subset ?_
    intro P hP
    by_cases hb : schemes_curves_prop_lem_1272 P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (matrix_linear_eq_of_matrix_lem_4 P 0)⁻¹ • matrix_linear_eq_of_matrix_lem_4 P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ IsPolynomialRingsPropPred2 a ∧ Full S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, h_dvd_hyp_98⟩ := IsMatrixLinearPropPred x y hP hb
    have hc : (matrix_linear_eq_of_matrix_lem_4 (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, abelian_heights_prop_lem_378 hc hpr, artin_galois_prop_lem_1100 S _ (fun v core_arithmetic_eq_lem_15176 => h_dvd_hyp_98 v (hS2 v core_arithmetic_eq_lem_15176)) hc⟩
    show (matrix_linear_eq_of_matrix_lem_4 (x, y) 0)⁻¹ * matrix_linear_eq_of_matrix_lem_4 (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have h_step_hyp_26934 : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (abs_mem_lem_36 _ (poly_abs_eq_lem_8 (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := IsMatrixLinearPropPred x y hP hb
    have hc : (matrix_linear_eq_of_matrix_lem_4 (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((matrix_linear_eq_of_matrix_lem_4 (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((matrix_linear_eq_of_matrix_lem_4 (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have h_step_hyp_6472 : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (h_step_hyp_6472.biUnion fun a _ => h_step_hyp_26934 a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end AbelianHeightsValNs

theorem AbelianHeightsValNs : IsAbelianHeightsEqPred258 := by
  intro hA hD F _ _ S hS hS2
  exact ⟨AbelianHeightsValNs.forward hA hD F S hS, AbelianHeightsValNs.backward F S hS2⟩

end Arithmetic2.PlaneOctic
