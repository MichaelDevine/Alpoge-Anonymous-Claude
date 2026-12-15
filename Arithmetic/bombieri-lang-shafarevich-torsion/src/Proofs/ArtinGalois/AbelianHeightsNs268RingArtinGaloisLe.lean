module
public import Proofs.AbelianHeights.AbelianHeightsNs268MvpolyPolyPrime
public import Proofs.LinearRecurrence.AbelianHeightsNs268AbelianHeightsMvpoly
public import Proofs.PolynomialRings.AbelianHeightsNs268SuppEq16

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268
open NumberField IsDedekindDomain
open scoped Polynomial

theorem artin_galois_le_lem_166 {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem artin_galois_mem_of_poly_coeff_lem_6 {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
    {θ : K} (hθ : Polynomial.aeval θ g = 0) : θ ∈ O := by
  have hlifts : g.map (algebraMap F K) ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, (O.valuation_le_one_iff _).1 (hc k)⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts (hg.map _)
  have hI : IsIntegral O θ := ⟨q, hqm, by
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def, hθ]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hI
  rw [← hy]
  exact y.2

theorem coeff_val_le_lem_4 {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem poly_deriv_le_of_val_lem {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem artin_galois_eq_lem_7778 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem schemes_curves_mem_lem_314 (hG : MvpolyPolyPrimeSpectrumStruct2) (hS : PolyDerivCoeffStruct2) (hR : PolyDerivCoeffStruct4) :
    AbelianHeightsNs268 := by
  intro L K _ _ _ _ n u θ w f A B D O hadj h_step_hyp_18768 witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_22856 hf hB h_prod_le_hyp_10 h_step_hyp_5912 h_eq_hyp_7290 h_step_hyp_48764 hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let IsMvpolyPolyMatrixExistsPred80 : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval IsMvpolyPolyMatrixExistsPred80
  have hψ : ∀ P, algebraMap F K (ψ P) = MvPolynomial.aeval u P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, ψ, MvPolynomial.aeval_X]; rfl
  have hcmp : ∀ a b : L, O.valuation (algebraMap L K a) ≤ O.valuation (algebraMap L K b) ↔
      w.valuation L a ≤ w.valuation L b := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : 0 < O.valuation (algebraMap L K b) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hb
    have h2 : 0 < w.valuation L b := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hb
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
      O.valuation_le_one_iff, h_step_hyp_48764]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have h_step_hyp_25874 := hG L K n u w O h_eq_hyp_7290 h_step_hyp_48764 fun q polynomial_rings_eq_lem_1442 hq x hx hxi => (hrank q polynomial_rings_eq_lem_1442 hq).2 x hx hxi
  have h_step_hyp_44286 : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
    intro y
    obtain ⟨r, hr, s, hs, hy⟩ := IntermediateField.mem_adjoin_iff_div.1 y.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    have hy' : algebraMap F K y = MvPolynomial.aeval u P / MvPolynomial.aeval u Q := hy
    rw [hy']
    rcases eq_or_ne P 0 with rfl | hP
    · exact ⟨0, by simp⟩
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact ⟨0, by simp⟩
    obtain ⟨d, -, -, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_25874 P hP
    obtain ⟨d', -, -, hv'⟩ := h_step_hyp_25874 Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, core_arithmetic_eq_lem_15176, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have h_dvd_hyp_206 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set matrixLinearDef_738 : F := algebraMap L F π with h_mem_hyp_1174
  have h_step_hyp_26380 : algebraMap F K matrixLinearDef_738 = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have h_ne_zero_hyp_582 : matrixLinearDef_738 ≠ 0 := (map_ne_zero _).2 nat_deg_lt_fld_2
  have h_val_ne_zero_hyp_6 : O.valuation (algebraMap F K matrixLinearDef_738) < 1 := by rw [h_step_hyp_26380]; exact (hlt π).2 h_dvd_hyp_206
  have h_lt_hyp_1732 : O.valuation (algebraMap F K matrixLinearDef_738) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 h_ne_zero_hyp_582
  have h_step_hyp_15410 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K matrixLinearDef_738) := by
    intro y hy
    obtain ⟨c, hc⟩ := h_step_hyp_44286 y
    rw [hc] at hy ⊢
    rw [h_step_hyp_26380, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact artin_galois_le_lem_166 ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K matrixLinearDef_738) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π nat_deg_lt_fld_2 h_dvd_hyp_206).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [h_step_hyp_26380]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have matrix_linear_mem_lem_2216 : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_eq_hyp_7290 (f.coeff i)).2 (hf i)
  have hgm : g.Monic := h_step_hyp_18768.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have h_poly_hyp_2 : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_mem_hyp_3204 : θ ∈ O := artin_galois_mem_of_poly_coeff_lem_6 O hgm matrix_linear_mem_lem_2216 h_poly_hyp_2
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := h_step_hyp_5912
    rintro rfl
    simp at hd
  have h_step_hyp_36800 : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_25874 D hD0
    obtain ⟨d₀, hd₀⟩ := h_step_hyp_5912
    have h_deriv_hyp_20 : w.valuation L (D.coeff d) = 1 := le_antisymm (h_prod_le_hyp_10 d) (hd₀ ▸ hmax d₀)
    rw [core_arithmetic_eq_lem_15176]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [h_deriv_hyp_20, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [h_deriv_hyp_20, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have h_val_hyp_114 : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_eq_hyp_7290 (B.coeff i)).2 (hB i)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) h_step_hyp_22856
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', h_poly_hyp_2, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine artin_galois_eq_lem_7778 ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O h_val_hyp_114 h_mem_hyp_3204))
      ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O (poly_deriv_le_of_val_lem O matrix_linear_mem_lem_2216) h_mem_hyp_3204)) ?_
    rw [← map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_36800]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have h_step_hyp_23456 : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact h_poly_hyp_2⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_23456.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have core_arithmetic_exists_lem_630 := hS F K O matrixLinearDef_738 θ g h_ne_zero_hyp_582 h_step_hyp_15410 hgm matrix_linear_mem_lem_2216 h_poly_hyp_2 hunit
  have h_eq_hyp_5626 : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K matrixLinearDef_738) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K matrixLinearDef_738) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hI h_mem_hyp_3204)) hle
    | succ N ih =>
      intro h hI coeff_ne_zero_of_val_lem hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have h_lt_hyp_516 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O hI h_mem_hyp_3204)) h1
      obtain ⟨t, r, -, hr, htv, h_zmod_eq_hyp_14⟩ := core_arithmetic_exists_lem_630 h hI h_lt_hyp_516
      have h_step_hyp_868 : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K matrixLinearDef_738) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation h_zmod_eq_hyp_14
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at h_step_hyp_868
        exact coeff_ne_zero_of_val_lem ((Valuation.zero_iff _).1 h_step_hyp_868)
      have hle' : O.valuation (algebraMap F K matrixLinearDef_738) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [h_step_hyp_868, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 h_lt_hyp_1732)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [h_step_hyp_868, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (matrixLinearDef_738 ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI h_zmod_eq_hyp_14
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← h_zmod_eq_hyp_14]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI h_zmod_eq_hyp_14
      have deriv_coeff_nat_deg_le_lem_6 : O.valuation (algebraMap F K (matrixLinearDef_738 ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' h_val_ne_zero_hyp_6 (Nat.succ_ne_zero m)
      have h_lt_hyp_516 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← h_zmod_eq_hyp_14, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt deriv_coeff_nat_deg_le_lem_6
      obtain ⟨t₁, r, ht₁, hr, h_step_hyp_52548, h_step_hyp_26834⟩ := core_arithmetic_exists_lem_630 h hI h_lt_hyp_516
      have h_step_hyp_30932 : algebraMap F K matrixLinearDef_738 ≠ 0 := (map_ne_zero _).2 h_ne_zero_hyp_582
      have h_step_hyp_828 : algebraMap F K (matrixLinearDef_738 ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ h_step_hyp_30932
        rw [← h_step_hyp_26834, ← h_zmod_eq_hyp_14, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (artin_galois_mem_of_mvpoly_poly_lem_90 O ht₁ h_mem_hyp_3204)
      obtain ⟨h', t, hh', ht, htv, h_step_hyp_30080⟩ := ih _ hx' r hr h_step_hyp_828
      refine ⟨h', t₁ * t, hh', coeff_val_le_lem_4 O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, h_step_hyp_52548, htv, one_mul]
      · rw [map_mul, ← mul_assoc, h_step_hyp_30080]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (matrixLinearDef_738 ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have h_step_hyp_17542 : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero h_step_hyp_17542)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact h_step_hyp_17542
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K matrixLinearDef_738) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have h_exists_hyp_274 : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (matrixLinearDef_738 ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' h_val_ne_zero_hyp_6.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K matrixLinearDef_738) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, h_zmod_eq_hyp_14⟩ := h_exists_hyp_274 y hy
      have core_arithmetic_eq_lem_15176 : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← h_zmod_eq_hyp_14, map_mul, htv, mul_one]
      have infPlaceFinPlaceDiscrDef : Polynomial.aeval θ h ≠ 0 := by
        rw [← h_zmod_eq_hyp_14]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ infPlaceFinPlaceDiscrDef
      obtain ⟨k, hk⟩ := h_eq_hyp_5626 N h hI infPlaceFinPlaceDiscrDef hN
      exact ⟨k, core_arithmetic_eq_lem_15176.trans hk⟩
    by_cases h_eq_hyp_5250 : x ∈ O
    · obtain ⟨k, hk⟩ := key x h_eq_hyp_5250 hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, h_step_hyp_26380]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_eq_hyp_5250
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← h_step_hyp_26380, ← hk, inv_inv]
  · obtain ⟨q, hq, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hR F K O θ g hgm matrix_linear_mem_lem_2216 h_poly_hyp_2 hunit h_exists_hyp_274 x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact polynomial_rings_eq_lem_774
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact norm_le_lem_540

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268

namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50

public theorem artin_galois_eq_lem_8464 : AbelianHeightsNs268 :=
  AbelianHeightsNs268.schemes_curves_mem_lem_314 AbelianHeightsNs268.supp_eq_lem_16 AbelianHeightsNs268.linear_recurrence_eq_lem_342
    AbelianHeightsNs268.linear_recurrence_eq_lem_218

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50
