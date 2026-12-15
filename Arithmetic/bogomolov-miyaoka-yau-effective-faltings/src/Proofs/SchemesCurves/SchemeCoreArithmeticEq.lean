import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs784

variable {K : Type} [Field K] {B : Subring K}

abbrev core_arithmetic_eq_lem_236 [IsFractionRing B K] (p : Ideal B) [p.IsPrime] : Subalgebra B K :=
  Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors

instance h_step_hyp_28274 [IsFractionRing B K] (p : Ideal B) [p.IsPrime] :
    IsLocalRing (core_arithmetic_eq_lem_236 (K := K) p) :=
  IsLocalization.AtPrime.isLocalRing _ p

theorem val_iff_lem_444 [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (f : K) :
    f ∈ core_arithmetic_eq_lem_236 (K := K) p ↔ ∃ a s : B, s ∉ p ∧ f = a / s := by
  show (∃ (a s : B) (_ : s ∈ p.primeCompl), f = algebraMap B K a * (algebraMap B K s)⁻¹) ↔ _
  simp only [Ideal.mem_primeCompl_iff, div_eq_mul_inv, exists_prop]
  rfl

theorem ideal_prime_ne_zero_lem (p : Ideal B) {s : B} (hs : s ∉ p) : (s : K) ≠ 0 := by
  intro h
  exact hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)


theorem ideal_prop_of_prime_lem [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B)
    (h_integral_hyp_2 : (Ideal.span {π}).IsRadical) (hp : p ∈ (Ideal.span {π}).minimalPrimes) :
    IsLocalRing.maximalIdeal (core_arithmetic_eq_lem_236 (K := K) p) = Ideal.span {algebraMap B (core_arithmetic_eq_lem_236 (K := K) p) π} := by
  set S := core_arithmetic_eq_lem_236 (K := K) p
  have hπp : π ∈ p := hp.1.2 (Ideal.mem_span_singleton_self π)
  apply le_antisymm
  · intro x hx
    have hxr : x ∈ (Ideal.span {algebraMap B S π}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro J ⟨matrix_eq_zero_lem_168, h_step_hyp_17242⟩
      have hc : Ideal.comap (algebraMap B S) J = p := by
        apply le_antisymm
        · rw [← IsLocalization.AtPrime.under_maximalIdeal S p]
          exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal h_step_hyp_17242.ne_top)
        · refine hp.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            exact matrix_eq_zero_lem_168 (Ideal.mem_span_singleton_self _)
          · rw [← IsLocalization.AtPrime.under_maximalIdeal S p]
            exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal h_step_hyp_17242.ne_top)
      have hJ' : J = IsLocalRing.maximalIdeal S := by
        rw [← IsLocalization.map_under p.primeCompl S J]
        change Ideal.map _ (Ideal.comap (algebraMap B S) J) = _
        rw [hc, IsLocalization.AtPrime.map_eq_maximalIdeal]
      exact hJ' ▸ hx
    obtain ⟨n, hn⟩ := hxr
    have hn1 : x ^ (n + 1) ∈ Ideal.span {algebraMap B S π} := by
      rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hn1
    obtain ⟨a, s, hs, hxa⟩ := (val_iff_lem_444 p (x : K)).mp x.2
    obtain ⟨b, t, ht, hyb⟩ := (val_iff_lem_444 p (y : K)).mp y.2
    have hs0 := ideal_prime_ne_zero_lem (K := K) p hs
    have matrix_linear_exists_lem_1318 := ideal_prime_ne_zero_lem (K := K) p ht
    have h_step_hyp_17542 : (x : K) ^ (n + 1) = (y : K) * algebraMap B K π := by
      have := congrArg (fun z : S => (z : K)) hy
      simpa using this.symm
    rw [show algebraMap B K π = (π : K) from rfl] at h_step_hyp_17542
    rw [hxa, hyb] at h_step_hyp_17542
    have hB : (a * t) ^ (n + 1) = π * (b * s ^ (n + 1) * t ^ n) := by
      apply Subtype.ext
      push_cast
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hs0)] at h_step_hyp_17542
      have h2 : (a : K) ^ (n + 1) * t = b * π * s ^ (n + 1) := by
        rw [h_step_hyp_17542]; field_simp
      linear_combination (t : K) ^ n * h2
    have hat : a * t ∈ Ideal.span {π} := h_integral_hyp_2 ⟨n + 1, hB ▸ Ideal.mul_mem_right _ _
      (Ideal.mem_span_singleton_self π)⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hat
    have hst : s * t ∉ p := fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs ht
    refine Ideal.mem_span_singleton'.mpr ⟨⟨(c : K) / ((s * t : B) : K),
      (val_iff_lem_444 p _).mpr ⟨c, s * t, hst, rfl⟩⟩, Subtype.ext ?_⟩
    have h_le_hyp_15204 : (a : K) * t = c * π := by
      have := congrArg (fun z : B => (z : K)) hc
      push_cast at this; exact this.symm
    simp only [Subalgebra.coe_mul, hxa]
    show (c : K) / ((s * t : B) : K) * π = a / s
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hs0 matrix_linear_exists_lem_1318) hs0]
    linear_combination -(s : K) * h_le_hyp_15204
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p π).mpr hπp

theorem val_exists_of_mvpoly_poly_lem [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B) (hB : IsNoetherianRing B)
    (hπ : π ≠ 0) (h_integral_hyp_2 : (Ideal.span {π}).IsRadical) (hp : p ∈ (Ideal.span {π}).minimalPrimes) :
    IsDiscreteValuationRing (core_arithmetic_eq_lem_236 (K := K) p) := by
  set S := core_arithmetic_eq_lem_236 (K := K) p
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing p.primeCompl S hB
  have hϖ : algebraMap B S π ≠ 0 := by
    intro h
    apply hπ
    have := congrArg (fun z : S => (z : K)) h
    exact Subtype.ext (by simpa using this)
  have submodule_le_lem_172 : ¬ IsField S := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ideal_prop_of_prime_lem p π h_integral_hyp_2 hp]
    simpa using hϖ
  have h_eq_hyp_2918 : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨⟨_, ideal_prop_of_prime_lem p π h_integral_hyp_2 hp⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S submodule_le_lem_172).out 1 5).mpr h_eq_hyp_2918

theorem schemes_curves_mem_of_ideal_prime_lem [IsFractionRing B K] (p : Ideal B) [p.IsPrime] (π : B)
    (hB : IsNoetherianRing B) (hπ : π ≠ 0) (h_integral_hyp_2 : (Ideal.span {π}).IsRadical)
    (hp : p ∈ (Ideal.span {π}).minimalPrimes) (f : K) (hf : f ≠ 0) :
    ∃ k : ℤ, f / (π : K) ^ k ∈ core_arithmetic_eq_lem_236 (K := K) p ∧ (f / (π : K) ^ k)⁻¹ ∈ core_arithmetic_eq_lem_236 (K := K) p := by
  set S := core_arithmetic_eq_lem_236 (K := K) p
  have := val_exists_of_mvpoly_poly_lem p π hB hπ h_integral_hyp_2 hp
  have hirr : Irreducible (algebraMap B S π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (ideal_prop_of_prime_lem p π h_integral_hyp_2 hp)
  have h_step_hyp_30932 : (π : K) ≠ 0 := fun h => hπ (Subtype.ext h)
  have key : ∀ a : B, a ≠ 0 → ∃ (n : ℕ) (u : S) (w : S),
      (a : K) = (u : K) * (π : K) ^ n ∧ (u : K) * (w : K) = 1 := by
    intro a ha
    have ha' : algebraMap B S a ≠ 0 := by
      intro h
      apply ha
      have := congrArg (fun z : S => (z : K)) h
      exact Subtype.ext (by simpa using this)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    refine ⟨n, (u : S), ((u⁻¹ : Sˣ) : S), ?_, ?_⟩
    · have := congrArg (fun z : S => (z : K)) hu
      simp at this
      rw [show algebraMap B K a = (a : K) from rfl,
        show algebraMap B K π = (π : K) from rfl] at this
      exact this
    · have := congrArg (fun z : S => (z : K)) u.mul_inv
      push_cast at this
      exact this
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) f
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨m, u, u', hu, hu1⟩ := key a ha0
  obtain ⟨n, w, w', hw, hw1⟩ := key b polynomial_rings_eq_lem_496
  have hwK : (w : K) ≠ 0 := left_ne_zero_of_mul_eq_one hw1
  have h_step_hyp_31588 : (u : K) ≠ 0 := left_ne_zero_of_mul_eq_one hu1
  have hw' : (w' : K) = (w : K)⁻¹ := eq_inv_of_mul_eq_one_right hw1
  have hu' : (u' : K) = (u : K)⁻¹ := eq_inv_of_mul_eq_one_right hu1
  have e1 : algebraMap B K a / algebraMap B K b / (π : K) ^ ((m : ℤ) - n) = ((u * w' : S) : K) := by
    rw [show algebraMap B K a = (a : K) from rfl, show algebraMap B K b = (b : K) from rfl,
      hu, hw, zpow_sub₀ h_step_hyp_30932, zpow_natCast, zpow_natCast, Subalgebra.coe_mul, hw']
    field_simp
  refine ⟨(m : ℤ) - n, ?_, ?_⟩
  · rw [e1]; exact Subtype.mem _
  · rw [e1]
    have e2 : ((u * w' : S) : K)⁻¹ = ((w * u' : S) : K) := by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hw', hu']
      field_simp
    rw [e2]; exact Subtype.mem _

end SchemesCurvesNs784

theorem SchemesCurvesNs784 : IsSchemesCurvesEqPred348 := by
  intro K _ B π p hB hK hπ h_integral_hyp_2 hp
  have : p.IsPrime := hp.1.1
  set S := SchemesCurvesNs784.core_arithmetic_eq_lem_236 (K := K) p
  have : IsDiscreteValuationRing S := SchemesCurvesNs784.val_exists_of_mvpoly_poly_lem p π hB hπ h_integral_hyp_2 hp
  let W : ValuationSubring K :=
    { S.toSubring with
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger S x with ⟨y, hy⟩ | ⟨y, hy⟩
        · left; rw [← hy]; exact y.2
        · right; rw [← hy]; exact y.2 }
  have hmem : ∀ f, f ∈ W ↔ f ∈ S := fun f => Iff.rfl
  have hπp : π ∈ p := hp.1.2 (Ideal.mem_span_singleton_self π)
  have h_step_hyp_30932 : (π : K) ≠ 0 := fun h => hπ (Subtype.ext h)
  have hnon : ∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p := by
    intro a
    rw [ValuationSubring.mem_nonunits_iff_or]
    constructor
    · rintro (h | h)
      · have : a = 0 := Subtype.ext h
        rw [this]; exact p.zero_mem
      · by_contra hap
        apply h
        rw [hmem, SchemesCurvesNs784.val_iff_lem_444]
        exact ⟨1, a, hap, by rw [OneMemClass.coe_one, one_div]⟩
    · intro hap
      by_cases ha : (a : K) = 0
      · left; exact ha
      · right
        intro hinv
        rw [hmem, SchemesCurvesNs784.val_iff_lem_444] at hinv
        obtain ⟨c, s, hs, hcs⟩ := hinv
        apply hs
        have hs0 := SchemesCurvesNs784.ideal_prime_ne_zero_lem (K := K) p hs
        rw [eq_div_iff hs0] at hcs
        have : s = a * c := Subtype.ext (by
          push_cast
          rw [← hcs, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])
        rw [this]; exact p.mul_mem_right c hap
  have zmodDef_48 : ∀ f : K, f ≠ 0 → ∃ k : ℤ, f / (π : K) ^ k ∈ W ∧ (f / (π : K) ^ k)⁻¹ ∈ W :=
    fun f hf => SchemesCurvesNs784.schemes_curves_mem_of_ideal_prime_lem p π hB hπ h_integral_hyp_2 hp f hf
  have h_step_hyp_21306 : (π : K) ∈ W := (hmem _).mpr (S.algebraMap_mem π)
  refine ⟨W, fun f => (hmem f).trans (SchemesCurvesNs784.val_iff_lem_444 p f), hnon, ?_, ?_⟩
  · intro f hf
    obtain ⟨k, h1, h2⟩ := zmodDef_48 f hf
    have hx0 : f / (π : K) ^ k ≠ 0 := div_ne_zero hf (zpow_ne_zero _ h_step_hyp_30932)
    have hu : IsUnit (⟨_, h1⟩ : W) :=
      isUnit_iff_exists_inv.mpr ⟨⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
    exact ⟨k, (W.valuation_eq_one_iff _).mp hu⟩
  · have h_eq_hyp_3336 : (π : K)⁻¹ ∉ W := by
      have := (hnon π).mpr hπp
      rw [ValuationSubring.mem_nonunits_iff_or] at this
      exact this.resolve_left h_step_hyp_30932
    refine ⟨fun h => h_eq_hyp_3336 (by rw [h]; exact ValuationSubring.mem_top _), fun W' hW' => ?_⟩
    obtain ⟨x, h_eq_hyp_3306, hxW⟩ := SetLike.exists_of_lt hW'
    have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
    obtain ⟨k, h1, h2⟩ := zmodDef_48 x hx0
    have hk : k < 0 := by
      by_contra hk
      replace hk := not_lt.mp hk
      apply hxW
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have e : x = x / (π : K) ^ (m : ℤ) * (π : K) ^ m := by
        rw [zpow_natCast]; field_simp
      rw [e]; exact mul_mem h1 (pow_mem h_step_hyp_21306 m)
    have hpk : (π : K) ^ k ∈ W' := by
      have e : (π : K) ^ k = x * (x / (π : K) ^ k)⁻¹ := by
        have : (π : K) ^ k ≠ 0 := zpow_ne_zero _ h_step_hyp_30932
        field_simp
      rw [e]; exact mul_mem h_eq_hyp_3306 (hW'.le h2)
    have h_mem_hyp_1686 : (π : K)⁻¹ ∈ W' := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
      have e : (π : K)⁻¹ = (π : K) ^ k * (π : K) ^ m := by
        rw [← zpow_natCast, ← hm, ← zpow_add₀ h_step_hyp_30932, show k + (-k - 1) = -1 by ring, zpow_neg_one]
      rw [e]; exact mul_mem hpk (pow_mem (hW'.le h_step_hyp_21306) m)
    have h_step_hyp_364 : ∀ j : ℤ, (π : K) ^ j ∈ W' := by
      intro j
      cases j with
      | ofNat m => simpa using pow_mem (hW'.le h_step_hyp_21306) m
      | negSucc m => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h_mem_hyp_1686 _
    rw [eq_top_iff]
    intro y _
    by_cases hy : y = 0
    · rw [hy]; exact W'.zero_mem
    obtain ⟨j, h1, _⟩ := zmodDef_48 y hy
    have e : y = y / (π : K) ^ j * (π : K) ^ j := by
      have : (π : K) ^ j ≠ 0 := zpow_ne_zero _ h_step_hyp_30932
      field_simp
    rw [e]; exact mul_mem (hW'.le h1) (h_step_hyp_364 j)

end Arithmetic2.Parshin.Scheme
