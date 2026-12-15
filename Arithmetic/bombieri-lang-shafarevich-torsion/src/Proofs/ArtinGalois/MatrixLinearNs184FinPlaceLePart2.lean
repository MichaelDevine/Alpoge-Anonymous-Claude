import Mathlib
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
import Proofs.WittSubspace.MatrixLinearNs184FinPlaceIdeal
import Proofs.MatrixLinear.MatrixLinearNs184ZmodPrime34

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184
open NumberField Module

namespace P

theorem fin_place_le_lem_18 : MatrixLinearNs184.AbelianHeightsNs16.AbelianHeightsNs278 := fun K _ _ => AbelianHeightsNs278 K

theorem artin_galois_le_of_fin_place_lem_14 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using MatrixLinearNs184.P.fin_place_le_lem_28 w (n : 𝓞 L)

theorem artin_galois_le_of_fin_place_lem_16 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using MatrixLinearNs184.P.fin_place_le_lem_28 w (n : 𝓞 L)

theorem artin_galois_eq_of_fin_place_prime_lem {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra coeff_ne_zero_of_val_lem
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr coeff_ne_zero_of_val_lem
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := artin_galois_le_of_fin_place_lem_16 w (Nat.gcdA p q)
  have hb := artin_galois_le_of_fin_place_lem_16 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem fin_place_iff_lem_6 {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (artin_galois_le_of_fin_place_lem_14 w p) h⟩, fun h => h.2.ne⟩

theorem finrank_log_mem_of_fin_place_prime_lem {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have mvpoly_poly_tot_deg_le_lem_206 := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (artin_galois_le_of_fin_place_lem_14 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at mvpoly_poly_tot_deg_le_lem_206
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at mvpoly_poly_tot_deg_le_lem_206
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at mvpoly_poly_tot_deg_le_lem_206
      have coeff_ne_zero_of_val_lem : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast coeff_ne_zero_of_val_lem
      exact this (by exact_mod_cast mvpoly_poly_tot_deg_le_lem_206.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), mvpoly_poly_tot_deg_le_lem_206]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem log_sum_le_of_prime_lem_6 (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem finrank_exists_lem_30 (h5 : MatrixLinearNs184.AbelianHeightsNs16.PolynomialRingsNs612) (h7 : MatrixLinearNs184.AbelianHeightsNs16.AbelianHeightsNs278) : MatrixLinearNs184.AbelianHeightsNs16.DiscrFinrankLogStruct46 := by
  intro K _ _ p₀ θ hθ h_step_hyp_14172
  classical
  have hY : ∀ q : (K →+* AlgebraicNumbers) × (K →+* AlgebraicNumbers), ∃ Y : Finset AlgebraicNumbers, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicNumbers) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : CoreArithmeticNs2200 s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (h_step_hyp_14172 q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose IsCoreArithmeticEqPred2136 h_finite_hyp_36 using hY
  let b := Module.finBasis ℚ K
  let T : Finset AlgebraicNumbers := Finset.univ.biUnion IsCoreArithmeticEqPred2136 ∪
    Finset.univ.biUnion (fun σ : K →+* AlgebraicNumbers => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ AlgebraicNumbers := IntermediateField.adjoin ℚ (T : Set AlgebraicNumbers)
  haveI : Algebra.IsAlgebraic ℚ AlgebraicNumbers := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have h_mem_hyp_4026 : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have h_le_hyp_18 : ∀ (σ : K →+* AlgebraicNumbers) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (h_mem_hyp_4026 _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* AlgebraicNumbers := algebraMap F AlgebraicNumbers
  let submoduleMatrixSubmoduleDef : (K →+* AlgebraicNumbers) → (K →+* F) := fun σ => σ.codRestrict F (h_le_hyp_18 σ)
  have hj : ∀ σ, j.comp (submoduleMatrixSubmoduleDef σ) = σ := fun σ => RingHom.ext fun x => rfl
  have h_inj_hyp_82 : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* AlgebraicNumbers, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨submoduleMatrixSubmoduleDef σ, hj σ⟩
  have hwt : ∀ q : (K →+* AlgebraicNumbers) × (K →+* AlgebraicNumbers), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : CoreArithmeticNs2200 s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra IsSumExistsPred28
    push Not at IsSumExistsPred28
    exact h_finite_hyp_36 q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, h_mem_hyp_4026 y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, IsSumExistsPred28⟩
  set d := finrank ℚ K with hd
  let h_step_hyp_11122 : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ h_step_hyp_11122, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have h_ideal_dvd_hyp_2 : ∀ p ∈ h_step_hyp_11122, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have h_lt_hyp_1414 : ∀ p ∈ h_step_hyp_11122, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => fin_place_iff_lem_6 p
  choose MatrixLinearNs258 hWp using hWp
  let W : Finset (FinitePlace F) := h_step_hyp_11122.biUnion MatrixLinearNs258
  have h_step_hyp_818 : ∀ w ∈ W, ∃ p ∈ h_step_hyp_11122, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ h_step_hyp_11122, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ h_step_hyp_11122, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ h_step_hyp_11122, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact artin_galois_eq_of_fin_place_prime_lem w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* AlgebraicNumbers) := inferInstance
  have h_step_hyp_18170 : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ h_step_hyp_11122, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ h_step_hyp_11122, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', coeff_ne_zero_of_val_lem, h_step_hyp_28838⟩ := h5 K F j hsurj w p (h_ideal_dvd_hyp_2 p hp) hw
      exact ⟨(s, s'), fun _ => ⟨coeff_ne_zero_of_val_lem, h_step_hyp_28838⟩⟩
    · exact ⟨(submoduleMatrixSubmoduleDef σ₀, submoduleMatrixSubmoduleDef σ₀), fun h' => absurd h' h⟩
  choose matrixMatrixDef_250 hqf using h_step_hyp_18170
  let polynomialRingsDef_1072 : FinitePlace F → (K →+* AlgebraicNumbers) × (K →+* AlgebraicNumbers) := fun w => (j.comp (matrixMatrixDef_250 w).1, j.comp (matrixMatrixDef_250 w).2)
  let absDef_100 : Finset ((K →+* AlgebraicNumbers) × (K →+* AlgebraicNumbers)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, polynomialRingsDef_1072 w ∈ absDef_100 := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (h_step_hyp_818 w hw)).1 (h_inj_hyp_82 _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have h_step_hyp_61474 : ∀ q ∈ absDef_100, ∑ w ∈ W with polynomialRingsDef_1072 w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => polynomialRingsDef_1072 w = q), ∃ p ∈ h_step_hyp_11122, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := h_step_hyp_818 w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have h_step_hyp_50286 : ∀ w ∈ W.filter (fun w => polynomialRingsDef_1072 w = q), matrixMatrixDef_250 w = (submoduleMatrixSubmoduleDef q.1, submoduleMatrixSubmoduleDef q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (matrixMatrixDef_250 w).1 = j.comp (submoduleMatrixSubmoduleDef q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (matrixMatrixDef_250 w).2 = j.comp (submoduleMatrixSubmoduleDef q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (h_inj_hyp_82 _ _ h1) (h_inj_hyp_82 _ _ h2)
      let Λ : CoreArithmeticNs2200 (submoduleMatrixSubmoduleDef q.1) (submoduleMatrixSubmoduleDef q.2) p₀ :=
        { S := W.filter (fun w => polynomialRingsDef_1072 w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          matrix_linear_mem_of_mvpoly_poly_lem_134 := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact h_lt_hyp_1414 p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have h_step_hyp_28838 := (hqf w (h_step_hyp_818 w (Finset.mem_filter.mp hw).1)).2
            rw [h_step_hyp_50286 w hw] at h_step_hyp_28838
            exact h_step_hyp_28838 a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ absDef_100, ∑ w ∈ W with polynomialRingsDef_1072 w = q, l w
        ≤ ∑ q ∈ absDef_100, θ * finrank ℚ F := Finset.sum_le_sum h_step_hyp_61474
      _ = absDef_100.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : absDef_100.card ≤ d ^ 2 := by
            calc absDef_100.card ≤ (Finset.univ : Finset ((K →+* AlgebraicNumbers) × (K →+* AlgebraicNumbers))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K AlgebraicNumbers, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ h_step_hyp_11122, Real.log (p : ℝ) := by
    have hdisj : (h_step_hyp_11122 : Set ℕ).PairwiseDisjoint MatrixLinearNs258 := by
      intro p hp p' hp' coeff_ne_zero_of_val_lem
      show Disjoint (MatrixLinearNs258 p) (MatrixLinearNs258 p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => coeff_ne_zero_of_val_lem ?_
      exact artin_galois_eq_of_fin_place_prime_lem w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ MatrixLinearNs258 p, l w = ∑ w ∈ MatrixLinearNs258 p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact finrank_log_mem_of_fin_place_prime_lem p (hPprime p hp) (MatrixLinearNs258 p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have h_ne_zero_hyp_980 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_eq_hyp_6426 : ∑ p ∈ h_step_hyp_11122, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ h_step_hyp_11122, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' h_ne_zero_hyp_980
  have h_step_hyp_47216 : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    log_sum_le_of_prime_lem_6 p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have h_eq_hyp_9276 := h7 K
  have has_deriv_eq_lem_62 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := h_eq_hyp_9276
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ has_deriv_eq_lem_62
        rw [← hsplit]
        exact add_le_add h_eq_hyp_6426 h_step_hyp_47216

theorem inj_eq_lem_46 : MatrixLinearNs184.AbelianHeightsNs16.PolynomialRingsNs612 := by
  intro K L _ _ _ _ j hj w p h_nat_deg_hyp hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K AlgebraicNumbers]
  exact _root_.MatrixLinearNs184.PolynomialRingsNs612 hL p h_nat_deg_hyp w hw

theorem artin_galois_eq_lem_8084 : MatrixLinearNs184.AbelianHeightsNs16.DiscrFinrankLogStruct46 := finrank_exists_lem_30 inj_eq_lem_46 fin_place_le_lem_18

end P

end MatrixLinearNs184
