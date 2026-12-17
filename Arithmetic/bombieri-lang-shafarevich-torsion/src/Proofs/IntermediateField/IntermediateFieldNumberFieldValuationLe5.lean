module
public import Proofs.NumberField.NumberFieldMvpolyPoly9
public import Proofs.Polynomial.PolyLocalRingRingHomIff
public import Proofs.NumberField.NumberFieldValuationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764.AuxNs3141
open NumberField IsDedekindDomain
open scoped Polynomial

theorem exp_le_lem_15 {x : WithZero (Multiplicative ℤ)} (hx0 : x ≠ 0) (hx : x < 1) :
    x ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log hx0] at hx ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  rw [WithZero.exp_le_exp]
  omega

section Ring
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring K)

theorem aux_sym_8037 {q : F[X]} (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) {x : K}
    (hx : x ∈ O) : Polynomial.aeval x q ∈ O := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hq i)) (pow_mem hx i)

theorem mem_of_poly_lem_8 {g : F[X]} (hg : g.Monic) (hc : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1)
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

theorem coeff_le_of_poly_lem_34 {p q : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (hq : ∀ i, O.valuation (algebraMap F K (q.coeff i)) ≤ 1) (i : ℕ) :
    O.valuation (algebraMap F K ((p * q).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_mul, map_sum]
  exact sum_mem fun x _ => by
    rw [map_mul]
    exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) ((O.valuation_le_one_iff _).1 (hq _))

theorem poly_alg_hom_le_lem_2 {p : F[X]} (hp : ∀ i, O.valuation (algebraMap F K (p.coeff i)) ≤ 1)
    (i : ℕ) : O.valuation (algebraMap F K ((Polynomial.derivative p).coeff i)) ≤ 1 := by
  rw [O.valuation_le_one_iff, Polynomial.coeff_derivative, map_mul]
  exact mul_mem ((O.valuation_le_one_iff _).1 (hp _)) (by simpa using natCast_mem O (i + 1))

end Ring

theorem aux_eq_lem_12369 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : b = 1 :=
  le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)

theorem aux_lem_24034 (hG : numberFieldMvpolyAlgHomDef_9) (hS : algHomDef_132) (hR : polyAlgHomCoeffDef_4) :
    AuxNs3141 := by
  intro L K _ _ _ _ n u θ w f A B D O hadj h_step_16576 aux_sym_5102 h_step_20222 hf hB h_step_19628 h_step_5181 h_step_41784 h_step_43160 hrank
  set F := IntermediateField.adjoin L (Set.range u) with hF
  let aux_sym_6147 : Fin n → F := fun i => ⟨u i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial (Fin n) L →ₐ[L] F := MvPolynomial.aeval aux_sym_6147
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
      O.valuation_le_one_iff, h_step_43160]
  have hlt : ∀ c : L, O.valuation (algebraMap L K c) < 1 ↔ w.valuation L c < 1 := by
    intro c
    have h := hcmp 1 c
    simp only [map_one] at h
    exact lt_iff_lt_of_le_iff_le h
  have h_step_22868 := hG L K n u w O h_step_41784 h_step_43160 fun q aux_sym_2439 hq x hx hxi => (hrank q aux_sym_2439 hq).2 x hx hxi
  have h_step_39130 : ∀ y : F, ∃ c : L, O.valuation (algebraMap F K y) = O.valuation (algebraMap L K c) := by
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
    obtain ⟨d, -, -, aux_sym_6589⟩ := h_step_22868 P hP
    obtain ⟨d', -, -, hv'⟩ := h_step_22868 Q hQ
    exact ⟨P.coeff d / Q.coeff d', by rw [map_div₀, map_div₀, map_div₀, aux_sym_6589, hv']⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    exact WithZero.exp_ne_zero (hπ.symm.trans (map_zero _))
  have h_step_42874 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  set aux_sym_5333 : F := algebraMap L F π with h_step_14575
  have h_step_23332 : algebraMap F K aux_sym_5333 = algebraMap L K π := (IsScalarTower.algebraMap_apply L F K π).symm
  have h_step_16683 : aux_sym_5333 ≠ 0 := (map_ne_zero _).2 aux_sym_5293
  have h_step_13236 : O.valuation (algebraMap F K aux_sym_5333) < 1 := by rw [h_step_23332]; exact (hlt π).2 h_step_42874
  have h_step_41597 : O.valuation (algebraMap F K aux_sym_5333) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 h_step_16683
  have h_step_13613 : ∀ y : F, O.valuation (algebraMap F K y) < 1 →
      O.valuation (algebraMap F K y) ≤ O.valuation (algebraMap F K aux_sym_5333) := by
    intro y hy
    obtain ⟨c, hc⟩ := h_step_39130 y
    rw [hc] at hy ⊢
    rw [h_step_23332, hcmp]
    have hw := (hlt c).1 hy
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    rw [hπ]
    exact exp_le_lem_15 ((Valuation.ne_zero_iff _).2 hc0) hw
  have hrk : ∀ x : K, x ≠ 0 → ∃ m : ℕ, O.valuation (algebraMap F K aux_sym_5333) ^ m ≤ O.valuation x := by
    intro x hx
    obtain ⟨k, hk⟩ := (hrank π aux_sym_5293 h_step_42874).1 x⁻¹
    refine ⟨k, ?_⟩
    have h := (O.valuation_le_one_iff _).2 hk
    have hx0 : 0 < O.valuation x := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hx
    simp only [map_mul, map_pow, map_inv₀] at h
    rw [← div_eq_mul_inv, div_le_one₀ hx0] at h
    rw [h_step_23332]
    exact h
  set g : F[X] := f.map (ψ : MvPolynomial (Fin n) L →+* F) with hg
  have aux_sym_8786 : ∀ i, O.valuation (algebraMap F K (g.coeff i)) ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (f.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_step_41784 (f.coeff i)).2 (hf i)
  have hgm : g.Monic := h_step_16576.map _
  have hcomp : (algebraMap F K).comp (ψ : MvPolynomial (Fin n) L →+* F) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hψ
  have h_step_435 : Polynomial.aeval θ g = 0 := by
    rw [Polynomial.aeval_def, hg, Polynomial.eval₂_map, hcomp]
    exact aux_sym_5102
  have h_step_41524 : θ ∈ O := mem_of_poly_lem_8 O hgm aux_sym_8786 h_step_435
  have hD0 : D ≠ 0 := by
    obtain ⟨d, hd⟩ := h_step_5181
    rintro rfl
    simp at hd
  have h_step_32482 : O.valuation (MvPolynomial.aeval u D) = 1 := by
    obtain ⟨d, -, hmax, aux_sym_6589⟩ := h_step_22868 D hD0
    obtain ⟨d₀, hd₀⟩ := h_step_5181
    have h_step_40688 : w.valuation L (D.coeff d) = 1 := le_antisymm (h_step_19628 d) (hd₀ ▸ hmax d₀)
    rw [aux_sym_6589]
    refine le_antisymm ?_ ?_
    · have h := (hcmp (D.coeff d) 1).2 (by rw [h_step_40688, map_one])
      simpa using h
    · have h := (hcmp 1 (D.coeff d)).2 (by rw [h_step_40688, map_one])
      simpa using h
  set B' : F[X] := B.map (ψ : MvPolynomial (Fin n) L →+* F) with hB'
  have h_step_19327 : ∀ i, O.valuation (algebraMap F K (B'.coeff i)) ≤ 1 := by
    intro i
    rw [hB', Polynomial.coeff_map]
    show O.valuation (algebraMap F K (ψ (B.coeff i))) ≤ 1
    rw [hψ, O.valuation_le_one_iff]
    exact (h_step_41784 (B.coeff i)).2 (hB i)
  have aux_sym_398 : Polynomial.aeval θ B' * Polynomial.aeval θ (Polynomial.derivative g) = MvPolynomial.aeval u D := by
    have h := congrArg (fun p => Polynomial.aeval θ (p.map (ψ : MvPolynomial (Fin n) L →+* F))) h_step_20222
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      map_add, map_mul, Polynomial.aeval_C] at h
    rw [← hg, ← hB', h_step_435, mul_zero, zero_add] at h
    rw [h]
    exact hψ D
  have hunit : O.valuation (Polynomial.aeval θ (Polynomial.derivative g)) = 1 := by
    refine aux_eq_lem_12369 ((O.valuation_le_one_iff _).2 (aux_sym_8037 O h_step_19327 h_step_41524))
      ((O.valuation_le_one_iff _).2 (aux_sym_8037 O (poly_alg_hom_le_lem_2 O aux_sym_8786) h_step_41524)) ?_
    rw [← map_mul, aux_sym_398, h_step_32482]
  have hgen : ∀ x : K, ∃ h : F[X], x = Polynomial.aeval θ h := by
    have h_step_20762 : IsIntegral F θ := ⟨g, hgm, by rw [← Polynomial.aeval_def]; exact h_step_435⟩
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [← IntermediateField.restrictScalars_eq_top_iff (K := L), hF,
        IntermediateField.adjoin_adjoin_left]
      exact hadj
    intro x
    have hx : x ∈ (IntermediateField.adjoin F {θ}).toSubalgebra := by rw [htop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_20762.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨h, hh⟩ := hx
    exact ⟨h, hh.symm⟩
  have aux_sym_5024 := hS F K O aux_sym_5333 θ g h_step_16683 h_step_13613 hgm aux_sym_8786 h_step_435 hunit
  have h_step_32359 : ∀ N : ℕ, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      Polynomial.aeval θ h ≠ 0 → O.valuation (algebraMap F K aux_sym_5333) ^ N ≤ O.valuation (Polynomial.aeval θ h) →
      ∃ k : ℕ, O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K aux_sym_5333) ^ k := by
    intro N
    induction N with
    | zero =>
      intro h hI _ hle
      refine ⟨0, ?_⟩
      rw [pow_zero] at hle ⊢
      exact le_antisymm ((O.valuation_le_one_iff _).2 (aux_sym_8037 O hI h_step_41524)) hle
    | succ N ih =>
      intro h hI aux_sym_8036 hle
      by_cases h1 : O.valuation (Polynomial.aeval θ h) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have h_step_13577 : O.valuation (Polynomial.aeval θ h) < 1 :=
        lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aux_sym_8037 O hI h_step_41524)) h1
      obtain ⟨t, r, -, hr, htv, h_step_12015⟩ := aux_sym_5024 h hI h_step_13577
      have h_step_714 : O.valuation (Polynomial.aeval θ h) = O.valuation (algebraMap F K aux_sym_5333) * O.valuation (Polynomial.aeval θ r) := by
        have h' := congrArg O.valuation h_step_12015
        rw [map_mul, map_mul, htv, one_mul] at h'
        exact h'
      have hr0 : Polynomial.aeval θ r ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at h_step_714
        exact aux_sym_8036 ((Valuation.zero_iff _).1 h_step_714)
      have hle' : O.valuation (algebraMap F K aux_sym_5333) ^ N ≤ O.valuation (Polynomial.aeval θ r) := by
        rw [h_step_714, pow_succ, mul_comm] at hle
        exact (mul_le_mul_iff_right₀ (zero_lt_iff.2 h_step_41597)).1 hle
      obtain ⟨k, hk⟩ := ih r hr hr0 hle'
      exact ⟨k + 1, by rw [h_step_714, hk, pow_succ, mul_comm]⟩
  have hpres : ∀ m : ℕ, ∀ x ∈ O, ∀ h : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) →
      algebraMap F K (aux_sym_5333 ^ m) * x = Polynomial.aeval θ h →
      ∃ h' t : F[X], (∀ i, O.valuation (algebraMap F K (h'.coeff i)) ≤ 1) ∧
        (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
        O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h' := by
    intro m
    induction m with
    | zero =>
      intro x _ h hI h_step_12015
      refine ⟨h, 1, hI, fun i => ?_, by simp, by rw [← h_step_12015]; simp⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
    | succ m ih =>
      intro x hx h hI h_step_12015
      have aux_sym_5406 : O.valuation (algebraMap F K (aux_sym_5333 ^ (m + 1))) < 1 := by
        rw [map_pow, map_pow]
        exact pow_lt_one₀ zero_le' h_step_13236 (Nat.succ_ne_zero m)
      have h_step_13577 : O.valuation (Polynomial.aeval θ h) < 1 := by
        rw [← h_step_12015, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hx)).trans_lt aux_sym_5406
      obtain ⟨t₁, r, ht₁, hr, h_step_46512, h_step_23724⟩ := aux_sym_5024 h hI h_step_13577
      have h_step_27302 : algebraMap F K aux_sym_5333 ≠ 0 := (map_ne_zero _).2 h_step_16683
      have h_step_682 : algebraMap F K (aux_sym_5333 ^ m) * (x * Polynomial.aeval θ t₁) = Polynomial.aeval θ r := by
        apply mul_left_cancel₀ h_step_27302
        rw [← h_step_23724, ← h_step_12015, pow_succ, map_mul]
        ring
      have hx' : x * Polynomial.aeval θ t₁ ∈ O := mul_mem hx (aux_sym_8037 O ht₁ h_step_41524)
      obtain ⟨h', t, hh', ht, htv, h_step_26562⟩ := ih _ hx' r hr h_step_682
      refine ⟨h', t₁ * t, hh', coeff_le_of_poly_lem_34 O ht₁ ht, ?_, ?_⟩
      · rw [map_mul, map_mul, h_step_46512, htv, one_mul]
      · rw [map_mul, ← mul_assoc, h_step_26562]
  have hden : ∀ y : F, ∃ k : ℕ, O.valuation (algebraMap F K (aux_sym_5333 ^ k * y)) ≤ 1 := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have h_step_15471 : algebraMap F K y ≠ 0 := (map_ne_zero _).2 hy
    obtain ⟨k, hk⟩ := hrk (algebraMap F K y)⁻¹ (inv_ne_zero h_step_15471)
    refine ⟨k, ?_⟩
    have hy0 : O.valuation (algebraMap F K y) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact h_step_15471
    rw [map_inv₀] at hk
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (algebraMap F K aux_sym_5333) ^ k * O.valuation (algebraMap F K y)
        ≤ (O.valuation (algebraMap F K y))⁻¹ * O.valuation (algebraMap F K y) :=
          mul_le_mul_of_nonneg_right hk zero_le'
      _ = 1 := inv_mul_cancel₀ hy0
  choose kf hkf using hden
  have h_step_32106 : ∀ x ∈ O, ∃ h t : F[X], (∀ i, O.valuation (algebraMap F K (h.coeff i)) ≤ 1) ∧
      (∀ i, O.valuation (algebraMap F K (t.coeff i)) ≤ 1) ∧
      O.valuation (Polynomial.aeval θ t) = 1 ∧ x * Polynomial.aeval θ t = Polynomial.aeval θ h := by
    intro x hx
    obtain ⟨h₀, hh₀⟩ := hgen x
    set m := h₀.support.sup fun i => kf (h₀.coeff i)
    have hI₀ : ∀ i, O.valuation (algebraMap F K ((Polynomial.C (aux_sym_5333 ^ m) * h₀).coeff i)) ≤ 1 := by
      intro i
      rw [Polynomial.coeff_C_mul]
      by_cases hi : i ∈ h₀.support
      · have hle : kf (h₀.coeff i) ≤ m := Finset.le_sup (f := fun i => kf (h₀.coeff i)) hi
        rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, map_mul, map_mul]
        refine mul_le_one' ?_ (hkf _)
        rw [map_pow, map_pow]
        exact pow_le_one' h_step_13236.le _
      · rw [Polynomial.notMem_support_iff.1 hi, mul_zero, map_zero, map_zero]
        exact zero_le'
    exact hpres m x hx _ hI₀ (by rw [map_mul, Polynomial.aeval_C, ← hh₀])
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    have key : ∀ y ∈ O, y ≠ 0 → ∃ k : ℕ, O.valuation y = O.valuation (algebraMap F K aux_sym_5333) ^ k := by
      intro y hy hy0
      obtain ⟨h, t, hI, -, htv, h_step_12015⟩ := h_step_32106 y hy
      have aux_sym_6589 : O.valuation y = O.valuation (Polynomial.aeval θ h) := by rw [← h_step_12015, map_mul, htv, mul_one]
      have aux_sym_8602 : Polynomial.aeval θ h ≠ 0 := by
        rw [← h_step_12015]
        refine mul_ne_zero hy0 fun h0 => ?_
        rw [h0, map_zero] at htv
        exact zero_ne_one htv
      obtain ⟨N, hN⟩ := hrk _ aux_sym_8602
      obtain ⟨k, hk⟩ := h_step_32359 N h hI aux_sym_8602 hN
      exact ⟨k, aux_sym_6589.trans hk⟩
    by_cases h_step_30374 : x ∈ O
    · obtain ⟨k, hk⟩ := key x h_step_30374 hx0
      exact ⟨π ^ k, by rw [hk, map_pow, map_pow, h_step_23332]⟩
    · have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_step_30374
      obtain ⟨k, hk⟩ := key x⁻¹ hxi (inv_ne_zero hx0)
      refine ⟨(π ^ k)⁻¹, ?_⟩
      rw [map_inv₀] at hk
      rw [map_inv₀, map_inv₀, map_pow, map_pow, ← h_step_23332, ← hk, inv_inv]
  · obtain ⟨q, hq, aux_sym_1386, aux_sym_5010⟩ := hR F K O θ g hgm aux_sym_8786 h_step_435 hunit h_step_32106 x hx
    refine ⟨q.map (algebraMap F K), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Polynomial.coeff_map, ← O.valuation_le_one_iff]
      exact hq i
    · rw [Polynomial.coeff_map]
      exact (q.coeff i).2
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact aux_sym_1386
    · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact aux_sym_5010

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764.AuxNs3141

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764

public theorem aux_lem_26764 : AuxNs3141 :=
  AuxNs3141.aux_lem_24034 AuxNs3141.aux_decl_535 AuxNs3141.aux_sym_3835
    AuxNs3141.aux_lem_7181

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764
