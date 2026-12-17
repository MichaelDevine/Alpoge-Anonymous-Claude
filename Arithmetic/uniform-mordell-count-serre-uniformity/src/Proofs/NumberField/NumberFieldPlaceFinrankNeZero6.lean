module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank17
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma aux_ne_zero_lem_166 {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, aux_sym_7900]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v aux_sym_6589 => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => aux_sym_6589 (by simp [aux_sym_7900, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma ne_zero_of_number_field_lem_13 {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : numberFieldDef_29 m k x v ≠ 0) :
    aux_sym_7900 v x ≠ 0 ∨ aux_sym_7900 v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold numberFieldDef_29 auxDef_14068
  simp [hc.1, hc.2]

private lemma ideal_log_of_number_field_lem {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (numberFieldDef_29 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((aux_ne_zero_lem_166 x).union (aux_ne_zero_lem_166 (x - 1728))).subset fun _ aux_sym_6589 =>
    ne_zero_of_number_field_lem_13 (Nat.cast_ne_zero.mp (left_ne_zero_of_mul aux_sym_6589))

private lemma eq_of_number_field_lem_8 {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : numberFieldDef_29 m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [numberFieldDef_29, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma alg_hom_eq_lem_415 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma alg_hom_eq_lem_192 (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    numberFieldDef_29 m k (algebraMap F L x) w = numberFieldDef_29 m k x v := by
  have aux_sym_6589 := alg_hom_eq_lem_415 v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold numberFieldDef_29 aux_sym_7900
  rw [h1728, hm, aux_sym_6589, aux_sym_6589, aux_sym_6589]

omit [NumberField F] [NumberField L] in
private lemma aux_eq_lem_16278 (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma aux_lem_431 (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma aux_lem_6398 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := aux_eq_lem_16278 (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ aux_lem_431 v) h.injOn

private lemma place_finrank_eq_lem_9 (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (aux_lem_431 v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have h_step_12338 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (aux_eq_lem_16278 v) h_step_12338, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma finrank_ideal_eq_lem_8 (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : numberFieldDef_29 m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (numberFieldDef_29 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((numberFieldDef_29 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := eq_of_number_field_lem_8 hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have h_step_12338 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (numberFieldDef_29 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((numberFieldDef_29 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [alg_hom_eq_lem_192 v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl h_step_12338, ← mul_finsum_mem, place_finrank_eq_lem_9 v he]
  ring

end Extension

theorem aux_lem_5973 : numberFieldFinrankIdealDef_43 := by
  intro F L _ _ _ _ _ x m k hunr
  set aux_sym_1616 : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (numberFieldDef_29 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with h_step_10370
  set integralAlgHomNnrealDef : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (numberFieldDef_29 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with h_step_17815
  have hsF : (Function.support aux_sym_1616).Finite := ideal_log_of_number_field_lem m k x
  have hsL : (Function.support integralAlgHomNnrealDef).Finite := ideal_log_of_number_field_lem m k (algebraMap F L x)
  have h_step_53821 : ∀ w, 0 ≤ integralAlgHomNnrealDef w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support aux_sym_1616).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ aux_sym_8036
    refine Set.disjoint_left.mpr fun w h₁ h₂ => aux_sym_8036 (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, aux_sym_1616 v ≤ ∑ᶠ w, integralAlgHomNnrealDef w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, aux_sym_1616 v = ∑ᶠ v ∈ Function.support aux_sym_1616, (finrank F L : ℝ) * aux_sym_1616 v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support aux_sym_1616, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, integralAlgHomNnrealDef w := by
          refine finsum_mem_congr rfl fun v aux_sym_6589 => (finrank_ideal_eq_lem_8 m k x hunr v ?_).symm
          exact fun h => aux_sym_6589 (by simp [h_step_10370, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support aux_sym_1616, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, integralAlgHomNnrealDef w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => aux_lem_6398 v).symm
      _ ≤ ∑ᶠ w, integralAlgHomNnrealDef w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => h_step_53821 w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_2575 : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF aux_sym_2575)]
  calc (∑ᶠ v, aux_sym_1616 v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, aux_sym_1616 v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, integralAlgHomNnrealDef w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end aux_sym_5167.AuxNs105.aux_sym_66
