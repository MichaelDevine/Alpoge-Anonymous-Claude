module

public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart5
public import Proofs.SchemesCurves.AbelianHeightsSchemesCurvesEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain KaehlerDifferential

theorem polynomial_rings_finite_lem_6 (L' K' : Type) [Field L'] [Field K']
    [Algebra L' K'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) :
    FiniteDimensional (IntermediateField.adjoin L' (Set.range x)) K' := by
  classical
  have halg := hx.isAlgebraic_field
  obtain ⟨S, h_finite_hyp_166, hS⟩ := IntermediateField.fg_def.1 hfg
  have htop : IntermediateField.adjoin (IntermediateField.adjoin L' (Set.range x)) S = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top L' hS
  have : Finite S := h_finite_hyp_166.to_subtype
  have hfd : FiniteDimensional (IntermediateField.adjoin L' (Set.range x))
      (IntermediateField.adjoin (IntermediateField.adjoin L' (Set.range x)) S) :=
    IntermediateField.finiteDimensional_adjoin fun s _ =>
      (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private theorem sum_eq_lem_1608 (L' K' : Type) [Field L'] [Field K'] [Algebra L' K']
    [CharZero L'] {g : ℕ} (x : Fin g → K') (hx : IsTranscendenceBasis L' x) :
    ∃ δ : Fin g → Derivation L' K' K', (∀ i j, δ i (x j) = if i = j then 1 else 0) ∧
      ∀ w, D L' K' w = ∑ j, δ j w • D L' K' (x j) := by
  classical
  set E := IntermediateField.adjoin L' (Set.range x)
  let y : Fin g → E := fun j => ⟨x j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hy : AlgebraicIndependent L' y := AlgebraicIndependent.of_comp E.val hx.1
  have h_step_hyp_60118 : IntermediateField.adjoin L' (Set.range y) = ⊤ := by
    apply IntermediateField.map_injective E.val
    have hc : (⇑E.val ∘ y) = x := rfl
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hc]
    ext z
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    constructor
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  obtain ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩ := schemes_curves_eq_lem_186 L' E g y hy h_step_hyp_60118
  have : Algebra.IsAlgebraic E K' := hx.isAlgebraic_field
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  obtain ⟨h_lin_indep_hyp_58, h_step_hyp_37802⟩ := schemes_curves_eq_lem_3186 L' E K' g y hli mvpoly_poly_submodule_exists_lem_6
  let b : Module.Basis (Fin g) K' Ω[K'⁄L'] := Module.Basis.mk h_lin_indep_hyp_58 (by rw [h_step_hyp_37802])
  have hb : ∀ j, b j = D L' K' (x j) := fun j => by
    simp only [b, Module.Basis.mk_apply]
    rfl
  let δ : Fin g → Derivation L' K' K' := fun j => (b.coord j).compDer (D L' K')
  have hδ : ∀ j w, δ j w = b.repr (D L' K' w) j := fun j w => rfl
  refine ⟨δ, fun i j => ?_, fun w => ?_⟩
  · rw [hδ, ← hb, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  · conv_lhs => rw [← b.sum_repr (D L' K' w)]
    simp only [hδ, hb]

private theorem mvpoly_poly_deriv_eq_lem_50 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (x : Fin g → K') (δ : Derivation L' K' K') (i : Fin g)
    (hδ : ∀ j, δ (x j) = if i = j then 1 else 0) (P : MvPolynomial (Fin g) L') :
    δ (MvPolynomial.aeval x P) = MvPolynomial.aeval x (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.aeval_X, hδ]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, smul_eq_mul, Pi.single_apply]
    by_cases h : i = j
    · subst h
      simp [mul_comm]
    · simp [h, Ne.symm h, mul_comm]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_546 {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] {g : ℕ} (x : Fin g → K') (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K')
    (h_step_hyp_43754 : ∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hunit : ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O)
    (δ : Derivation L' K' K') (i : Fin g) (hδ : ∀ j, δ (x j) = if i = j then 1 else 0)
    (f : K') (h_mem_hyp_1680 : f ∈ IntermediateField.adjoin L' (Set.range x)) (h_mem_hyp_1946 : f ∈ O) : δ f ∈ O := by
  classical
  have hpd : ∀ P : MvPolynomial (Fin g) L', MvPolynomial.aeval x P ∈ O →
      δ (MvPolynomial.aeval x P) ∈ O := by
    intro P hP
    rw [mvpoly_poly_deriv_eq_lem_50 x δ i hδ, h_step_hyp_43754]
    intro d
    rw [MvPolynomial.coeff_pderiv, map_mul]
    have hn : w'.valuation L' ((d i + 1 : ℕ) : L') ≤ 1 := by
      have := w'.valuation_le_one (K := L') ((d i + 1 : ℕ) : 𝓞 L')
      simpa using this
    push_cast at hn
    exact mul_le_one' ((h_step_hyp_43754 P).1 hP _) hn
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L' x f).1 h_mem_hyp_1680
  by_cases hs : MvPolynomial.aeval x s = 0
  · rw [hs, div_zero, map_zero]
    exact O.zero_mem
  have hsF : MvPolynomial.aeval x s ∈ IntermediateField.adjoin L' (Set.range x) :=
    (IntermediateField.mem_adjoin_range_iff L' x _).2 ⟨s, 1, by simp⟩
  obtain ⟨c, hc0, hc1, norm_le_lem_26⟩ := hunit _ hsF hs
  have h_le_hyp_10988 : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
  set r' := MvPolynomial.C c⁻¹ * r
  set s' := MvPolynomial.C c⁻¹ * s
  have hr' : MvPolynomial.aeval x r' = MvPolynomial.aeval x r / algebraMap L' K' c := by
    simp [r', div_eq_inv_mul]
  have hs' : MvPolynomial.aeval x s' = MvPolynomial.aeval x s / algebraMap L' K' c := by
    simp [s', div_eq_inv_mul]
  have h_mvpoly_poly_ne_zero_hyp_22 : MvPolynomial.aeval x s' ≠ 0 := by
    rw [hs']
    exact div_ne_zero hs h_le_hyp_10988
  have hquot : MvPolynomial.aeval x r / MvPolynomial.aeval x s =
      MvPolynomial.aeval x r' / MvPolynomial.aeval x s' := by
    rw [hr', hs']
    field_simp
  have h_mvpoly_poly_mem_hyp_12 : MvPolynomial.aeval x s' ∈ O := by rw [hs']; exact hc1
  have h_mvpoly_poly_mem_hyp_10 : (MvPolynomial.aeval x s')⁻¹ ∈ O := by
    rw [hs', inv_div]; exact norm_le_lem_26
  have h_mvpoly_poly_mem_hyp_2 : MvPolynomial.aeval x r' ∈ O := by
    have : MvPolynomial.aeval x r' =
        MvPolynomial.aeval x r / MvPolynomial.aeval x s * MvPolynomial.aeval x s' := by
      rw [hquot]
      field_simp
    rw [this]
    exact mul_mem h_mem_hyp_1946 h_mvpoly_poly_mem_hyp_12
  rw [hquot, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine mul_mem (pow_mem h_mvpoly_poly_mem_hyp_10 2) (sub_mem (mul_mem h_mvpoly_poly_mem_hyp_12 (hpd _ h_mvpoly_poly_mem_hyp_2))
    (mul_mem h_mvpoly_poly_mem_hyp_2 (hpd _ h_mvpoly_poly_mem_hyp_12)))


private theorem polynomial_rings_mem_of_poly_coeff_lem_2 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') (b : K')
    (hb : ∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
      Polynomial.aeval b p = 0) : b ∈ O := by
  by_contra hbO
  obtain ⟨p, h_step_hyp_18768, hcoeff, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => hbO (h ▸ O.zero_mem)
  have hinv : b⁻¹ ∈ O := (O.mem_or_inv_mem b).resolve_left hbO
  set n := p.natDegree with h_step_hyp_60768
  have hn : 0 < n := by
    by_contra h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_step_hyp_18768 (by omega)
    simp [this] at witt_subspace_prop_of_mvpoly_poly_lem_138
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_step_hyp_18768.coeff_natDegree, one_smul]
    at witt_subspace_prop_of_mvpoly_poly_lem_138
  apply hbO
  have h' : b ^ n = -∑ k ∈ Finset.range n, p.coeff k • b ^ k := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138
  have core_arithmetic_prop_lem_3428 : b = b ^ n * b⁻¹ ^ (n - 1) := by
    rw [show b ^ n = b ^ (n - 1) * b by rw [← pow_succ, Nat.sub_add_cancel hn], mul_comm _ b,
      mul_assoc, ← mul_pow, mul_inv_cancel₀ polynomial_rings_eq_lem_496, one_pow, mul_one]
  rw [core_arithmetic_prop_lem_3428, h', neg_mul, Finset.sum_mul]
  refine neg_mem (sum_mem fun k hk => ?_)
  have hk' : k ≤ n - 1 := by
    simp only [Finset.mem_range] at hk
    omega
  have e : b ^ k * (b⁻¹ ^ (n - 1 - k) * b⁻¹ ^ k) = b⁻¹ ^ (n - 1 - k) := by
    rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ polynomial_rings_eq_lem_496, one_pow, mul_one]
  rw [Algebra.smul_def, mul_assoc, ← pow_sub_mul_pow b⁻¹ hk', e]
  exact mul_mem (hcoeff k) (pow_mem hinv _)


private theorem sum_mem_lem_1950 {K' : Type} [Field K'] (R : Subring K') (w : K') (hw : w ≠ 0)
    (m : ℕ) (a : ℕ → K') (ha : ∀ k, a k ∈ R)
    (hrel : ∑ k ∈ Finset.range (m + 1), a k * w ^ k = 0) (j : ℕ) (hj : j ≤ m) :
    IsIntegral R (∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j)) := by
  classical
  rcases hj.eq_or_lt with rfl | hjm
  · simp only [Finset.Ico_self, Finset.sum_empty]
    exact isIntegral_zero
  set t := ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j) with ht
  have h_step_hyp_18114 : t = ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ ((k : ℤ) - j) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : j ≤ k := by simp at hk; omega
    rw [← zpow_natCast, Nat.cast_sub hk']
  have hneg : t = -∑ k ∈ Finset.range (j + 1), a k * w ^ ((k : ℤ) - j) := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k => a k * w ^ ((k : ℤ) - j))
      (show j + 1 ≤ m + 1 by omega)
    have core_arithmetic_eq_lem_7230 : ∑ k ∈ Finset.range (m + 1), a k * w ^ ((k : ℤ) - j) = 0 := by
      have : ∑ k ∈ Finset.range (m + 1), a k * w ^ ((k : ℤ) - j) =
          (∑ k ∈ Finset.range (m + 1), a k * w ^ k) * w ^ (-(j : ℤ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sub_eq_add_neg, zpow_add₀ hw, zpow_natCast, mul_assoc]
      rw [this, hrel, zero_mul]
    rw [h_step_hyp_18114]
    linear_combination hsplit + core_arithmetic_eq_lem_7230
  let N : Submodule R K' :=
    Submodule.span R ((fun e : ℤ => w ^ e) '' Set.Icc (-(j : ℤ)) ((m : ℤ) - j - 1))
  have hgen : ∀ e : ℤ, -(j : ℤ) ≤ e → e ≤ (m : ℤ) - j - 1 → w ^ e ∈ N := fun e h1 h2 =>
    Submodule.subset_span ⟨e, ⟨h1, h2⟩, rfl⟩
  have h_abs_hyp_36 : ∀ k (e : ℤ), -(j : ℤ) ≤ e → e ≤ (m : ℤ) - j - 1 → a k * w ^ e ∈ N := by
    intro k e h1 h2
    have := N.smul_mem (⟨a k, ha k⟩ : R) (hgen e h1 h2)
    simpa [Subring.smul_def] using this
  apply isIntegral_of_smul_mem_submodule N
  · intro hN
    have h0 := hgen (-(j : ℤ)) le_rfl (by omega)
    rw [hN, Submodule.mem_bot] at h0
    exact zpow_ne_zero _ hw h0
  · exact Submodule.fg_span ((Set.finite_Icc _ _).image _)
  · intro n hn
    induction hn using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx
    | mem x hx =>
      obtain ⟨e, ⟨he1, matrix_linear_eq_lem_6442⟩, rfl⟩ := hx
      rw [smul_eq_mul]
      rcases le_or_gt 0 e with he | he
      · rw [hneg, neg_mul, Finset.sum_mul]
        refine N.neg_mem (N.sum_mem fun k hk => ?_)
        have hk : k ≤ j := by simp at hk; omega
        rw [mul_assoc, ← zpow_add₀ hw]
        exact h_abs_hyp_36 k _ (by omega) (by omega)
      · rw [h_step_hyp_18114, Finset.sum_mul]
        refine N.sum_mem fun k hk => ?_
        have hk : j + 1 ≤ k ∧ k ≤ m := by simp at hk; omega
        rw [mul_assoc, ← zpow_add₀ hw]
        exact h_abs_hyp_36 k _ (by omega) (by omega)

private theorem poly_coeff_eq_zero_lem_22 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') (b : K')
    (hb : IsIntegral (F.toSubalgebra.toSubring ⊓ O.toSubring : Subring K') b) :
    ∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
      Polynomial.aeval b p = 0 := by
  obtain ⟨q, hqm, hq⟩ := hb
  let φ : (F.toSubalgebra.toSubring ⊓ O.toSubring : Subring K') →+* F :=
    { toFun := fun r => ⟨r, (Subring.mem_inf.1 r.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨q.map φ, hqm.map φ, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (Subring.mem_inf.1 (q.coeff k).2).2
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq

private theorem poly_coeff_exists_lem_2 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K'] (w : K')
    (hw : w ∈ O) : ∃ b s : K',
      (∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
        Polynomial.aeval b p = 0) ∧
      (∃ p : Polynomial F, p.Monic ∧ (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧
        Polynomial.aeval s p = 0) ∧ s⁻¹ ∈ O ∧ w = b / s := by
  classical
  set R : Subring K' := F.toSubalgebra.toSubring ⊓ O.toSubring with hR
  by_cases hw0 : w = 0
  · exact ⟨0, 1, poly_coeff_eq_zero_lem_22 O F 0 isIntegral_zero,
      poly_coeff_eq_zero_lem_22 O F 1 isIntegral_one, by simp, by simp [hw0]⟩
  have hint : IsIntegral F w := IsIntegral.of_finite F w
  set Q := minpoly F w with hQ
  set m := Q.natDegree with hm
  set q : ℕ → K' := fun k => algebraMap F K' (Q.coeff k) with hq
  set v := O.valuation with core_arithmetic_eq_lem_15176
  obtain ⟨linear_recurrence_eq_lem_476, h_step_hyp_13278, core_arithmetic_exists_lem_758⟩ := Finset.exists_max_image (Finset.range (m + 1)) (fun k => v (q k))
    ⟨0, by simp⟩
  set T := (Finset.range (m + 1)).filter (fun k => v (q k) = v (q linear_recurrence_eq_lem_476)) with h_step_hyp_60652
  have hT : T.Nonempty := ⟨linear_recurrence_eq_lem_476, Finset.mem_filter.2 ⟨h_step_hyp_13278, rfl⟩⟩
  set r := T.max' hT with h_step_hyp_22344
  have h_mem_hyp_1330 : r ∈ T := T.max'_mem hT
  have hrm : r < m + 1 := Finset.mem_range.1 (Finset.mem_filter.1 h_mem_hyp_1330).1
  have h_step_hyp_868 : v (q r) = v (q linear_recurrence_eq_lem_476) := (Finset.mem_filter.1 h_mem_hyp_1330).2
  have h_lt_hyp_1006 : ∀ k, ¬ k < m + 1 → q k = 0 := by
    intro k hk
    have : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [q, this]
  have hmax : ∀ k, v (q k) ≤ v (q r) := by
    intro k
    by_cases hk : k < m + 1
    · rw [h_step_hyp_868]; exact core_arithmetic_exists_lem_758 k (Finset.mem_range.2 hk)
    · rw [h_lt_hyp_1006 k hk, map_zero]; exact zero_le
  have hlead : q m = 1 := by
    simp only [q, m, Q, (minpoly.monic hint).coeff_natDegree, map_one]
  have h_le_hyp_4250 : 1 ≤ v (q r) := by
    have := hmax m
    rwa [hlead, map_one] at this
  have h_ne_zero_hyp_764 : q r ≠ 0 := by
    intro h
    rw [h, map_zero] at h_le_hyp_4250
    exact absurd h_le_hyp_4250 (not_le.2 zero_lt_one)
  have h_lt_hyp_1680 : 0 < v (q r) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_ne_zero_hyp_764)
  have hgt : ∀ k, r < k → v (q k) < v (q r) := by
    intro k hk
    by_cases artin_galois_eq_lem_8704 : k < m + 1
    · rcases (hmax k).lt_or_eq with h | h
      · exact h
      · have h_mem_hyp_2636 : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 artin_galois_eq_lem_8704, h.trans h_step_hyp_868⟩
        exact absurd (T.le_max' k h_mem_hyp_2636) (by omega)
    · rw [h_lt_hyp_1006 k artin_galois_eq_lem_8704, map_zero]; exact h_lt_hyp_1680
  set a : ℕ → K' := fun k => q k / q r with ha
  have h_mem_hyp_1580 : ∀ k, a k ∈ R := by
    intro k
    refine Subring.mem_inf.2 ⟨?_, ?_⟩
    · show q k / q r ∈ F
      exact F.div_mem (Q.coeff k).2 (Q.coeff r).2
    · show q k / q r ∈ O
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax k) zero_le
  have h_sum_mem_hyp_86 : ∑ k ∈ Finset.range (m + 1), q k * w ^ k = 0 := by
    have := minpoly.aeval F w
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [Algebra.smul_def, q] using this
  have hrel : ∑ k ∈ Finset.range (m + 1), a k * w ^ k = 0 := by
    simp only [a, div_mul_eq_mul_div, ← Finset.sum_div, h_sum_mem_hyp_86, zero_div]
  set t : ℕ → K' := fun j => ∑ k ∈ Finset.Ico (j + 1) (m + 1), a k * w ^ (k - j) with h_step_hyp_45322
  have h_step_hyp_21872 : a r = 1 := div_self h_ne_zero_hyp_764
  have matrix_linear_mem_lem_1702 : v (t r) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hk' : r < k := by simp at hk; omega
    have hak : v (a k) < 1 := by
      rw [ha, map_div₀]
      exact (div_lt_one₀ h_lt_hyp_1680).2 (hgt k hk')
    have hwk : v (w ^ (k - r)) ≤ 1 := (O.valuation_le_one_iff _).2 (pow_mem hw _)
    rw [map_mul]
    calc v (a k) * v (w ^ (k - r)) ≤ v (a k) * 1 := by gcongr
      _ = v (a k) := mul_one _
      _ < 1 := hak
  set s := 1 + t r with h_step_hyp_2560
  have hvs : v s = 1 := Valuation.map_one_add_of_lt _ matrix_linear_mem_lem_1702
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, map_zero] at hvs
    exact zero_ne_one hvs
  have h_mem_hyp_2552 : s⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hvs, inv_one]
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    apply hs0
    rw [← hrel, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1),
      h_step_hyp_2560, h_step_hyp_45322]
    simp only [hr0] at h_step_hyp_21872 ⊢
    simp [h_step_hyp_21872]
  have hb : t (r - 1) = w * s := by
    simp only [h_step_hyp_45322, h_step_hyp_2560]
    rw [show r - 1 + 1 = r by omega, Finset.sum_eq_sum_Ico_succ_bot hrm, h_step_hyp_21872, mul_add,
      Finset.mul_sum]
    congr 1
    · rw [show r - (r - 1) = 1 by omega, pow_one, one_mul, mul_one]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : r + 1 ≤ k := by simp at hk; omega
      rw [show k - (r - 1) = (k - r) + 1 by omega, pow_succ]
      ring
  refine ⟨t (r - 1), s,
    poly_coeff_eq_zero_lem_22 O F _ (sum_mem_lem_1950 R w hw0 m a h_mem_hyp_1580 hrel (r - 1) (by omega)),
    poly_coeff_eq_zero_lem_22 O F _
      (IsIntegral.add isIntegral_one (sum_mem_lem_1950 R w hw0 m a h_mem_hyp_1580 hrel r (by omega))),
    h_mem_hyp_2552, ?_⟩
  rw [hb, mul_div_cancel_right₀ _ hs0]

private theorem poly_mem_lem_28 {K' R : Type} [Field K'] [CommRing R] [Algebra R K']
    (O : ValuationSubring K') (y : K') (hy : y ∈ O) (hR : ∀ a : R, algebraMap R K' a ∈ O)
    (q : Polynomial R) : Polynomial.aeval y q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [Polynomial.aeval_monomial]; exact mul_mem (hR a) (pow_mem hy n)

private theorem poly_deriv_exists_lem {L' K' R : Type} [Field L'] [Field K'] [Algebra L' K']
    [CommRing R] [Algebra R K'] (O : ValuationSubring K') (δ : Derivation L' K' K') (y : K')
    (hy : y ∈ O) (hR : ∀ a : R, δ (algebraMap R K' a) ∈ O) (q : Polynomial R) :
    ∃ r ∈ O, δ (Polynomial.aeval y q) =
      r + Polynomial.aeval y (Polynomial.derivative q) * δ y := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r1, hr1, h1⟩ := hp
    obtain ⟨r2, norm_le_lem_480, h2⟩ := hq
    refine ⟨r1 + r2, add_mem hr1 norm_le_lem_480, ?_⟩
    rw [map_add, map_add, h1, h2, Polynomial.derivative_add, map_add]
    ring
  | monomial n a =>
    refine ⟨y ^ n * δ (algebraMap R K' a), mul_mem (pow_mem hy n) (hR a), ?_⟩
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      Polynomial.derivative_monomial, Polynomial.aeval_monomial, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private theorem poly_coeff_exists_lem_10 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [CharZero K'] (O : ValuationSubring K') (F : IntermediateField L' K') [FiniteDimensional F K']
    {g : ℕ} (δ : Fin g → Derivation L' K' K') (hδ : ∀ i, ∀ f ∈ F, f ∈ O → δ i f ∈ O) :
    ∃ β : K', β ≠ 0 ∧ ∀ i b, (∃ p : Polynomial F, p.Monic ∧
      (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧ Polynomial.aeval b p = 0) →
        ∃ c ∈ O, δ i b = β * c := by
  classical
  let A : ValuationSubring F := O.comap (algebraMap F K')
  let _ : Algebra A K' := ((algebraMap F K').comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_18290 : ∀ a : A, algebraMap A K' a ∈ O := fun a => a.2
  have h_step_hyp_37186 : ∀ i (a : A), δ i (algebraMap A K' a) ∈ O := fun i a =>
    hδ i _ (a : F).2 (h_step_hyp_18290 a)
  have hint : ∀ b : K', (∃ p : Polynomial F, p.Monic ∧
      (∀ k, algebraMap F K' (p.coeff k) ∈ O) ∧ Polynomial.aeval b p = 0) → IsIntegral A b := by
    rintro b ⟨p, matrix_linear_eq_lem_7668, h_step_hyp_11210, hpb⟩
    have hl : p ∈ Polynomial.lifts (algebraMap A F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨p.coeff n, h_step_hyp_11210 n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl matrix_linear_eq_lem_7668
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, hpb]
  have h_step_hyp_55358 : ∀ z : K', IsIntegral A z → z ∈ O := by
    rintro z ⟨q, hqm, hq⟩
    refine polynomial_rings_mem_of_poly_coeff_lem_2 O F z ⟨q.map (algebraMap A F), hqm.map _, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact h_step_hyp_18290 _
    · rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]
      exact hq
  have : CharZero F := ⟨fun m n h => by
    have := congrArg (algebraMap F K') h
    simpa using this⟩
  have : Algebra.IsSeparable F K' := Algebra.IsSeparable.of_integral F K'
  let matrix_linear_eq_zero_of_diff_lem := Field.powerBasisOfFiniteOfSeparable F K'
  have h_step_hyp_5852 : IsAlgebraic A matrix_linear_eq_zero_of_diff_lem.gen :=
    (IsFractionRing.isAlgebraic_iff A F K').2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨a, ha0, hya⟩ := h_step_hyp_5852.exists_integral_multiple
  obtain ⟨y, h_step_hyp_12596⟩ : ∃ y : K', y = a • matrix_linear_eq_zero_of_diff_lem.gen := ⟨_, rfl⟩
  rw [← h_step_hyp_12596] at hya
  have polynomial_rings_eq_lem_5492 : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have haF : (a : F) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hgen : matrix_linear_eq_zero_of_diff_lem.gen = ((a : F)⁻¹) • y := by
    rw [h_step_hyp_12596, Algebra.smul_def, Algebra.smul_def, ← mul_assoc]
    change matrix_linear_eq_zero_of_diff_lem.gen = (algebraMap F K' (a : F)⁻¹ * algebraMap F K' (a : F)) * matrix_linear_eq_zero_of_diff_lem.gen
    rw [← map_mul, inv_mul_cancel₀ haF, map_one, one_mul]
  have hadj : Algebra.adjoin F {y} = ⊤ := by
    rw [eq_top_iff, ← matrix_linear_eq_zero_of_diff_lem.adjoin_gen_eq_top, Algebra.adjoin_le_iff, Set.singleton_subset_iff,
      hgen]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_singleton y)) _
  let pb := PowerBasis.ofAdjoinEqTop polynomial_rings_eq_lem_5492 hadj
  have h_step_hyp_55680 : pb.gen = y := PowerBasis.ofAdjoinEqTop_gen polynomial_rings_eq_lem_5492 hadj
  have h_mem_hyp_2612 : y ∈ O := h_step_hyp_55358 y hya
  set Δ := Algebra.discr F pb.basis with h_step_hyp_61278
  have h_le_hyp_10234 : Δ ≠ 0 := Algebra.discr_not_zero_of_basis F pb.basis
  have h_step_hyp_52450 : IsIntegral A Δ := Algebra.discr_isIntegral F fun i => by
    rw [pb.basis_eq_pow, h_step_hyp_55680]
    exact hya.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_step_hyp_52450
  have h_mem_hyp_48 : algebraMap F K' Δ ∈ O := by rw [← hd]; exact h_step_hyp_18290 d
  have h_step_hyp_39218 : ∀ i, δ i (algebraMap F K' Δ) ∈ O := fun i => by rw [← hd]; exact h_step_hyp_37186 i d
  set P := minpoly A y
  have h_step_hyp_56518 : minpoly F y = P.map (algebraMap A F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hya
  have h_poly_hyp_96 : Polynomial.aeval y (Polynomial.derivative P) ≠ 0 := by
    have hsep : (minpoly F y).Separable := Algebra.IsSeparable.isSeparable F y
    have := hsep.aeval_derivative_ne_zero (minpoly.aeval F y)
    rwa [h_step_hyp_56518, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at this
  have h_poly_hyp_36 : Polynomial.aeval y (Polynomial.derivative P) ∈ O :=
    poly_mem_lem_28 O y h_mem_hyp_2612 h_step_hyp_18290 _
  have h_le_hyp_4066 : algebraMap F K' Δ ≠ 0 := (map_ne_zero _).2 h_le_hyp_10234
  refine ⟨(Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ)⁻¹,
    inv_ne_zero (mul_ne_zero h_poly_hyp_96 h_le_hyp_4066), fun i b hb => ?_⟩
  have h_eq_hyp_5670 := hint b hb
  have hbO := h_step_hyp_55358 b h_eq_hyp_5670
  obtain ⟨abelianHeightsDef_526, hr0, hP⟩ := poly_deriv_exists_lem O (δ i) y h_mem_hyp_2612 (h_step_hyp_37186 i) P
  rw [minpoly.aeval, map_zero] at hP
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin F (B := pb) (by rw [h_step_hyp_55680]; exact hya) h_eq_hyp_5670
  rw [Algebra.adjoin_singleton_eq_range_aeval, h_step_hyp_55680] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hq' : Polynomial.aeval y q = algebraMap F K' Δ * b := by
    rw [← Algebra.smul_def]
    exact hq
  obtain ⟨r, hr, hD⟩ := poly_deriv_exists_lem O (δ i) y h_mem_hyp_2612 (h_step_hyp_37186 i) q
  rw [hq', Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have h_poly_hyp_98 : Polynomial.aeval y (Polynomial.derivative q) ∈ O := poly_mem_lem_28 O y h_mem_hyp_2612 h_step_hyp_18290 _
  refine ⟨Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ * δ i b, ?_, ?_⟩
  · have h_eq_hyp_322 : Polynomial.aeval y (Polynomial.derivative P) * algebraMap F K' Δ * δ i b =
        Polynomial.aeval y (Polynomial.derivative P) * r +
          Polynomial.aeval y (Polynomial.derivative q) * (-abelianHeightsDef_526) -
            Polynomial.aeval y (Polynomial.derivative P) * (b * δ i (algebraMap F K' Δ)) := by
      have h_poly_hyp_34 : Polynomial.aeval y (Polynomial.derivative P) * δ i y = -abelianHeightsDef_526 := by
        linear_combination -hP
      linear_combination (Polynomial.aeval y (Polynomial.derivative P)) * hD +
        (Polynomial.aeval y (Polynomial.derivative q)) * h_poly_hyp_34
    rw [h_eq_hyp_322]
    exact sub_mem (add_mem (mul_mem h_poly_hyp_36 hr) (mul_mem h_poly_hyp_98 (neg_mem hr0)))
      (mul_mem h_poly_hyp_36 (mul_mem hbO (h_step_hyp_39218 i)))
  · field_simp
private theorem polynomial_rings_exists_lem_732 {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [CharZero K'] (O : ValuationSubring K') (F : IntermediateField L' K')
    [FiniteDimensional F K'] {g : ℕ} (δ : Fin g → Derivation L' K' K')
    (hδ : ∀ i, ∀ f ∈ F, f ∈ O → δ i f ∈ O) :
    ∃ β : K', β ≠ 0 ∧ ∀ i, ∀ w ∈ O, ∃ c ∈ O, δ i w = β * c := by
  obtain ⟨β, hβ, hb⟩ := poly_coeff_exists_lem_10 O F δ hδ
  refine ⟨β, hβ, fun i w hw => ?_⟩
  obtain ⟨b, s, h_eq_hyp_5670, h_step_hyp_59778, h_mem_hyp_2552, rfl⟩ := poly_coeff_exists_lem_2 O F w hw
  have hbO := polynomial_rings_mem_of_poly_coeff_lem_2 O F b h_eq_hyp_5670
  have h_eq_hyp_2826 := polynomial_rings_mem_of_poly_coeff_lem_2 O F s h_step_hyp_59778
  obtain ⟨c1, hc1, h1⟩ := hb i b h_eq_hyp_5670
  obtain ⟨c2, norm_le_lem_26, h2⟩ := hb i s h_step_hyp_59778
  refine ⟨s⁻¹ ^ 2 * (s * c1 - b * c2),
    mul_mem (pow_mem h_mem_hyp_2552 2) (sub_mem (mul_mem h_eq_hyp_2826 hc1) (mul_mem hbO norm_le_lem_26)), ?_⟩
  rw [Derivation.leibniz_div, h1, h2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_518 (L' K' : Type) [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] (g : ℕ) (x : Fin g → K') (hx : IsTranscendenceBasis L' x)
    (hfg : (⊤ : IntermediateField L' K').FG) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K')
    (h_step_hyp_43754 : ∀ P : MvPolynomial (Fin g) L',
        MvPolynomial.aeval x P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hunit : ∀ f ∈ IntermediateField.adjoin L' (Set.range x), f ≠ 0 → ∃ c : L', c ≠ 0 ∧
        f / algebraMap L' K' c ∈ O ∧ algebraMap L' K' c / f ∈ O) :

    ∃ β : K', β ≠ 0 ∧ ∀ w ∈ O, ∃ c : Fin g → K', (∀ j, c j ∈ O) ∧
      D L' K' w = ∑ j, (β * c j) • D L' K' (x j) := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have := polynomial_rings_finite_lem_6 L' K' x hx hfg
  obtain ⟨δ, h_step_hyp_14206, hD⟩ := sum_eq_lem_1608 L' K' x hx
  obtain ⟨β, hβ, hb⟩ := polynomial_rings_exists_lem_732 O
    (IntermediateField.adjoin L' (Set.range x)) δ
    (fun i f hf h_mem_hyp_1946 => polynomial_rings_prop_of_mvpoly_poly_lem_546 x w' O h_step_hyp_43754 hunit (δ i) i (fun j => h_step_hyp_14206 i j) f hf h_mem_hyp_1946)
  refine ⟨β, hβ, fun w hw => ?_⟩
  choose c hc h_step_hyp_22396 using fun i => hb i w hw
  exact ⟨c, hc, by rw [hD]; simp only [h_step_hyp_22396]⟩



end Arithmetic2.AbelianHeights
