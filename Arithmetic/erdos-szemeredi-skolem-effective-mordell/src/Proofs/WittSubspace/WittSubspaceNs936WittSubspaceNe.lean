module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists

@[expose] public section

noncomputable section

namespace Corollaries.WittSubspaceNs402.WittSubspaceNs936

open NumberField Height IsDedekindDomain Real Corollaries.ArtinGaloisNs490

variable {K : Type} [Field K] [NumberField K]

lemma witt_subspace_ne_lem_10 {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : Fin M) :
    k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  have h2 : ((2 : Fin M) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < M by omega)]
  have hk := k.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite, h1, h2] at this
    split_ifs at this <;> omega

private lemma ideal_norm_ideal_lt_of_fin_place_lem (Q : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < Ideal.absNorm Q.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_6 (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk Q y = (Ideal.absNorm Q.asIdeal : ℝ) ^ WithZero.log (Q.valuation K y) := by
  have h0 : Q.valuation K y ≠ 0 := by simpa using hy
  have hn : Q.valuation K y = WithZero.exp (WithZero.log (Q.valuation K y)) :=
    (WithZero.exp_log h0).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  simp [WithZero.exp]

private lemma fin_place_eq_of_prime_spectrum_val_lem_2 (Q : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : Q.valuation K y = 1) : FinitePlace.mk Q y = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hy, map_one, NNReal.coe_one]

private lemma fin_place_ne_of_prime_spectrum_val_lem (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : Q.valuation K y ≠ 1) : FinitePlace.mk Q y ≠ 1 := by
  rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_6 Q hy]
  intro h1
  rw [zpow_eq_one_iff_right₀ (by positivity) (ideal_norm_ideal_lt_of_fin_place_lem Q).ne'] at h1
  apply h
  rw [← WithZero.exp_log (by simpa using hy : Q.valuation K y ≠ 0), h1, WithZero.exp_zero]

omit [NumberField K] in
lemma witt_subspace_eq_lem_1590 {x a b : K} (ha : x ≠ a) (hb : x ≠ b) :
    (x - a)⁻¹ - (x - b)⁻¹ = (a - b) * (x - a)⁻¹ * (x - b)⁻¹ := by
  have ha' : x - a ≠ 0 := sub_ne_zero.mpr ha
  have hb' : x - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

lemma fin_place_finite_lem_2 {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have H : (fun v : FinitePlace K ↦ ⨆ j : {j // y j ≠ 0}, v (y j)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (y j) 0 with h | h
  · rw [h, map_zero]
    exact le_trans (apply_nonneg v (y i))
      (Finite.le_ciSup_of_le (⟨i, hi⟩ : {j // y j ≠ 0}) le_rfl)
  · exact Finite.le_ciSup_of_le (⟨j, h⟩ : {j // y j ≠ 0}) le_rfl

def primeSpectrumDef_32 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K) (k : Fin M) : Fin 2 → K :=
  ![abelianHeightsDef_388 e x k - abelianHeightsDef_388 e x (k + 2), abelianHeightsDef_388 e x k - abelianHeightsDef_388 e x (k + 1)]

def IsPrimeSpectrumPropPred32 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  CoreArithmeticNs1506 e Q ∧ CoreArithmeticNs1506 e' Q ∧ (1 < Q.valuation K x ∨ ∃ a, Q.valuation K (x - e a) < 1)

def IsPrimeSpectrumPropPred36 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  CoreArithmeticNs1506 e Q ∧ CoreArithmeticNs1506 e' Q ∧ ∃ a, Q.valuation K (x - e a) = WithZero.exp (-1 : ℤ)

def core_arithmetic_eq_lem_1110 (p : HeightOneSpectrum (𝓞 K) → Prop) (Q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  {Q | p Q}.mulIndicator (fun Q ↦ (Ideal.absNorm Q.asIdeal : ℝ)) Q

private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem {p : HeightOneSpectrum (𝓞 K) → Prop} {Q : HeightOneSpectrum (𝓞 K)}
    (h : p Q) : core_arithmetic_eq_lem_1110 p Q = Ideal.absNorm Q.asIdeal :=
  Set.mulIndicator_of_mem (s := {Q | p Q}) h _

private lemma witt_subspace_eq_of_prime_spectrum_lem_12 {p : HeightOneSpectrum (𝓞 K) → Prop}
    {Q : HeightOneSpectrum (𝓞 K)} (h : ¬ p Q) : core_arithmetic_eq_lem_1110 p Q = 1 :=
  Set.mulIndicator_of_notMem (s := {Q | p Q}) h _

lemma witt_subspace_le_of_prime_spectrum_lem_6 (p : HeightOneSpectrum (𝓞 K) → Prop)
    (Q : HeightOneSpectrum (𝓞 K)) : 1 ≤ core_arithmetic_eq_lem_1110 p Q := by
  by_cases h : p Q
  · rw [ideal_norm_ideal_eq_of_prime_spectrum_lem h]
    exact (ideal_norm_ideal_lt_of_fin_place_lem Q).le
  · rw [witt_subspace_eq_of_prime_spectrum_lem_12 h]

lemma prime_spectrum_fin_place_ideal_norm_eq_lem (p : HeightOneSpectrum (𝓞 K) → Prop) :
    (∑ᶠ (Q : HeightOneSpectrum (𝓞 K)) (_ : p Q), log (Ideal.absNorm Q.asIdeal)) =
      log (∏ᶠ v : FinitePlace K, core_arithmetic_eq_lem_1110 p (FinitePlace.maximalIdeal v)) := by
  classical
  rw [log_finprod fun v ↦ zero_lt_one.trans_le (witt_subspace_le_of_prime_spectrum_lem_6 p _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_congr fun Q ↦ ?_
  rw [finsum_eq_if]
  have hQ : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm Q) = Q :=
    FinitePlace.maximalIdeal_mk Q
  rw [hQ]
  by_cases h : p Q
  · simp only [h, ↓reduceIte, ideal_norm_ideal_eq_of_prime_spectrum_lem h]
  · simp only [h, ↓reduceIte, witt_subspace_eq_of_prime_spectrum_lem_12 h, log_one]

lemma fin_place_ideal_finite_of_prime_spectrum_val_lem {M : ℕ} {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (p : HeightOneSpectrum (𝓞 K) → Prop)
    (hp : ∀ Q, p Q → ∃ a, Q.valuation K (x - e a) ≠ 1) :
    (fun v : FinitePlace K ↦ core_arithmetic_eq_lem_1110 p (FinitePlace.maximalIdeal v)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun a ↦
    FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx a))).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
  have h : p (FinitePlace.maximalIdeal v) := by
    by_contra h
    exact core_arithmetic_eq_lem_15176 (witt_subspace_eq_of_prime_spectrum_lem_12 h)
  obtain ⟨a, ha⟩ := hp _ h
  have coeff_ne_zero_of_val_lem := fin_place_ne_of_prime_spectrum_val_lem _ (sub_ne_zero.mpr (hx a)) ha
  rw [FinitePlace.mk_maximalIdeal] at coeff_ne_zero_of_val_lem
  exact Set.mem_iUnion.mpr ⟨a, coeff_ne_zero_of_val_lem⟩

omit [NumberField K] in
lemma witt_subspace_le_of_inf_place_lem_38 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : InfinitePlace K) (k : Fin M) :
    ⨆ j, v (primeSpectrumDef_32 e x k j) ≤ 2 * ⨆ a, v (abelianHeightsDef_388 e x a) := by
  have hsub : ∀ a b, v (abelianHeightsDef_388 e x a - abelianHeightsDef_388 e x b) ≤
      2 * ⨆ a, v (abelianHeightsDef_388 e x a) := by
    intro a b
    have h1 : v (abelianHeightsDef_388 e x a) ≤ ⨆ a, v (abelianHeightsDef_388 e x a) :=
      Finite.le_ciSup_of_le a le_rfl
    have h2 : v (abelianHeightsDef_388 e x b) ≤ ⨆ a, v (abelianHeightsDef_388 e x a) :=
      Finite.le_ciSup_of_le b le_rfl
    have h3 : v (abelianHeightsDef_388 e x a - abelianHeightsDef_388 e x b) ≤
        v (abelianHeightsDef_388 e x a) + v (abelianHeightsDef_388 e x b) := by
      rw [InfinitePlace.coe_apply, InfinitePlace.coe_apply, InfinitePlace.coe_apply]
      have h := v.1.sub_le (abelianHeightsDef_388 e x a) 0 (abelianHeightsDef_388 e x b)
      rwa [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
    linarith
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hsub _ _
  · exact hsub _ _

private lemma witt_subspace_le_of_fin_place_lem_36 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : FinitePlace K) (k : Fin M) :
    ⨆ j, v (primeSpectrumDef_32 e x k j) ≤ max (v (abelianHeightsDef_388 e x k))
      (max (v (abelianHeightsDef_388 e x (k + 1))) (v (abelianHeightsDef_388 e x (k + 2)))) := by
  have hsub : ∀ y z : K, v (y - z) ≤ max (v y) (v z) := fun y z ↦ by
    rw [sub_eq_add_neg]
    simpa using v.add_le y (-z)
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_right _ _))
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_left _ _))


private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_8 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (h_step_hyp_58940 : CoreArithmeticNs1506 e Q) (h_step_hyp_59630 : 1 < Q.valuation K x)
    (a : Fin M) : FinitePlace.mk Q (abelianHeightsDef_388 e x a) * Ideal.absNorm Q.asIdeal ≤ 1 := by
  have zmodDef_48 : Q.valuation K (x - e a) = Q.valuation K x :=
    Valuation.map_sub_eq_of_lt_left _ (by rw [(h_step_hyp_58940 a).1]; exact h_step_hyp_59630)
  have hn : 0 < WithZero.log (Q.valuation K (x - e a)) := by
    rw [zmodDef_48, WithZero.lt_log_iff_exp_lt (zero_lt_one.trans h_step_hyp_59630).ne', WithZero.exp_zero]
    exact h_step_hyp_59630
  have hN : (Ideal.absNorm Q.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (ideal_norm_ideal_lt_of_fin_place_lem Q)).ne'
  change FinitePlace.mk Q (x - e a)⁻¹ * _ ≤ 1
  rw [map_inv₀, fin_place_ideal_norm_eq_of_prime_spectrum_lem_6 Q (sub_ne_zero.mpr (hx a)), ← zpow_neg, ← zpow_add_one₀ hN]
  exact zpow_le_one_of_nonpos₀ (ideal_norm_ideal_lt_of_fin_place_lem Q).le (by omega)

private lemma fin_place_eq_of_prime_spectrum_lem_2 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (h_step_hyp_58940 : CoreArithmeticNs1506 e Q) {a c : Fin M} (hac : a ≠ c) :
    FinitePlace.mk Q (abelianHeightsDef_388 e x a - abelianHeightsDef_388 e x c) =
      FinitePlace.mk Q (abelianHeightsDef_388 e x a) * FinitePlace.mk Q (abelianHeightsDef_388 e x c) := by
  rw [show abelianHeightsDef_388 e x a - abelianHeightsDef_388 e x c =
      (e a - e c) * abelianHeightsDef_388 e x a * abelianHeightsDef_388 e x c from witt_subspace_eq_lem_1590 (hx a) (hx c),
    map_mul, map_mul, fin_place_eq_of_prime_spectrum_val_lem_2 Q ((h_step_hyp_58940 a).2 c hac), one_mul]

private lemma fin_place_ideal_norm_le_of_prime_spectrum_val_lem_16 {M : ℕ} [NeZero M] (hM : 3 ≤ M) {e : Fin M → K}
    {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (h_step_hyp_58940 : CoreArithmeticNs1506 e Q)
    (h_step_hyp_59630 : 1 < Q.valuation K x) (k : Fin M) :
    (⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j)) * Ideal.absNorm Q.asIdeal ≤
      ⨆ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a) := by
  have hbound : ∀ c, k ≠ c → FinitePlace.mk Q (abelianHeightsDef_388 e x k - abelianHeightsDef_388 e x c) *
      Ideal.absNorm Q.asIdeal ≤ ⨆ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a) := by
    intro c hc
    rw [fin_place_eq_of_prime_spectrum_lem_2 hx Q h_step_hyp_58940 hc, mul_assoc]
    calc _ ≤ FinitePlace.mk Q (abelianHeightsDef_388 e x k) * 1 :=
          mul_le_mul_of_nonneg_left (fin_place_ideal_norm_le_of_prime_spectrum_val_lem_8 hx Q h_step_hyp_58940 h_step_hyp_59630 c)
            (apply_nonneg _ _)
      _ ≤ _ := by rw [mul_one]; exact Finite.le_ciSup_of_le k le_rfl
  obtain ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, -⟩ := witt_subspace_ne_lem_10 hM k
  rw [Real.iSup_mul_of_nonneg (Nat.cast_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hbound _ core_arithmetic_eq_lem_1694
  · exact hbound _ schemes_curves_mem_lem_272

private lemma fin_place_prod_le_of_prime_spectrum_val_lem {M : ℕ} [NeZero M] {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (h_step_hyp_58940 : CoreArithmeticNs1506 e Q) {i : Fin M}
    (hi : Q.valuation K (x - e i) < 1) :
    (∀ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a) ≤ FinitePlace.mk Q (abelianHeightsDef_388 e x i)) ∧
      ∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j) ≤
        FinitePlace.mk Q (abelianHeightsDef_388 e x i) ^ 3 := by
  classical
  set R := FinitePlace.mk Q (abelianHeightsDef_388 e x i)
  have matrix_linear_le_lem_796 : ∀ a, a ≠ i → FinitePlace.mk Q (abelianHeightsDef_388 e x a) = 1 := by
    intro a ha
    have zmodDef_48 : Q.valuation K (x - e a) = 1 := by
      rw [show x - e a = (e i - e a) + (x - e i) by ring,
        Valuation.map_add_eq_of_lt_left _ (by rw [(h_step_hyp_58940 i).2 a (Ne.symm ha)]; exact hi),
        (h_step_hyp_58940 i).2 a (Ne.symm ha)]
    change FinitePlace.mk Q (x - e a)⁻¹ = 1
    rw [map_inv₀, fin_place_eq_of_prime_spectrum_val_lem_2 Q zmodDef_48, inv_one]
  have hR : 1 ≤ R := by
    have hlt : FinitePlace.mk Q (x - e i) < 1 := by
      rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_6 Q (sub_ne_zero.mpr (hx i))]
      refine zpow_lt_one_of_neg₀ (ideal_norm_ideal_lt_of_fin_place_lem Q) ?_
      rw [WithZero.log_lt_iff_lt_exp (by simpa using sub_ne_zero.mpr (hx i)), WithZero.exp_zero]
      exact hi
    change 1 ≤ FinitePlace.mk Q (x - e i)⁻¹
    rw [map_inv₀]
    exact one_le_inv₀ (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx i))) |>.mpr hlt.le
  have hle : ∀ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a) ≤ R := fun a ↦ by
    rcases eq_or_ne a i with rfl | ha
    · exact le_rfl
    · rw [matrix_linear_le_lem_796 a ha]
      exact hR
  refine ⟨hle, ?_⟩
  set T : Finset (Fin M) := {i, i - 1, i - 2}
  calc ∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j) ≤ ∏ k, if k ∈ T then R else 1 := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          fun k _ ↦ (witt_subspace_le_of_fin_place_lem_36 e x _ k).trans ?_
        split_ifs with hk
        · exact max_le (hle _) (max_le (hle _) (hle _))
        · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          obtain ⟨h0, h1, h2⟩ := hk
          rw [matrix_linear_le_lem_796 k h0, matrix_linear_le_lem_796 (k + 1) fun h ↦ h1 (eq_sub_of_add_eq h),
            matrix_linear_le_lem_796 (k + 2) fun h ↦ h2 (eq_sub_of_add_eq h), max_self, max_self]
    _ = R ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ R ^ 3 := pow_le_pow_right₀ hR Finset.card_le_three


lemma fin_place_prod_le_of_prime_spectrum_lem {M : ℕ} [NeZero M] (hM : 6 ≤ M)
    {e e' : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) :
    (∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j)) * core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred32 e e' x) Q ^ M ≤
      (⨆ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a)) ^ M *
        core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred36 e e' x) Q ^ 3 := by
  set mvpoly_poly_ideal_mem_lem_34 := ⨆ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a)
  set N : ℝ := (Ideal.absNorm Q.asIdeal : ℝ)
  have hN : 1 < N := ideal_norm_ideal_lt_of_fin_place_lem Q
  have h_norm_le_hyp_82 : ∀ k, 0 ≤ ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j) :=
    fun k ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have h_le_hyp_5824 : 0 ≤ mvpoly_poly_ideal_mem_lem_34 := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hle : ∀ a, FinitePlace.mk Q (abelianHeightsDef_388 e x a) ≤ mvpoly_poly_ideal_mem_lem_34 :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  have hS : mvpoly_poly_ideal_mem_lem_34 ^ M ≤ mvpoly_poly_ideal_mem_lem_34 ^ M * core_arithmetic_eq_lem_1110 (IsPrimeSpectrumPropPred36 e e' x) Q ^ 3 :=
    le_mul_of_one_le_right (pow_nonneg h_le_hyp_5824 _) (one_le_pow₀ (witt_subspace_le_of_prime_spectrum_lem_6 _ _))
  by_cases hG : IsPrimeSpectrumPropPred32 e e' x Q
  swap
  · rw [witt_subspace_eq_of_prime_spectrum_lem_12 hG, one_pow, mul_one]
    refine le_trans ?_ hS
    calc ∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j) ≤ ∏ _k : Fin M, mvpoly_poly_ideal_mem_lem_34 :=
          Finset.prod_le_prod₀ (fun k _ ↦ h_norm_le_hyp_82 k) fun k _ ↦ (witt_subspace_le_of_fin_place_lem_36 e x _ k).trans
            (max_le (hle _) (max_le (hle _) (hle _)))
      _ = mvpoly_poly_ideal_mem_lem_34 ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ideal_norm_ideal_eq_of_prime_spectrum_lem hG]
  obtain ⟨h_step_hyp_58940, h_step_hyp_57144, h_step_hyp_59630 | ⟨i, hi⟩⟩ := hG
  · refine le_trans ?_ hS
    calc (∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j)) * N ^ M =
          ∏ k, (⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j)) * N := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _k : Fin M, mvpoly_poly_ideal_mem_lem_34 :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (h_norm_le_hyp_82 k) (by positivity)) fun k _ ↦
            fin_place_ideal_norm_le_of_prime_spectrum_val_lem_16 (by omega) hx Q h_step_hyp_58940 h_step_hyp_59630 k
      _ = mvpoly_poly_ideal_mem_lem_34 ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨h_integrable_hyp_56, mvpoly_poly_tot_deg_le_lem_206⟩ := fin_place_prod_le_of_prime_spectrum_val_lem hx Q h_step_hyp_58940 hi
  set R := FinitePlace.mk Q (abelianHeightsDef_388 e x i)
  have h0 : Q.valuation K (x - e i) ≠ 0 := by simpa using sub_ne_zero.mpr (hx i)
  set n := WithZero.log (Q.valuation K (x - e i)) with h_step_hyp_57984
  have hn : n < 0 := by
    rw [h_step_hyp_57984, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hi
  have h_le_hyp_3060 : R = N ^ (-n) := by
    change FinitePlace.mk Q (x - e i)⁻¹ = _
    rw [map_inv₀, fin_place_ideal_norm_eq_of_prime_spectrum_lem_6 Q (sub_ne_zero.mpr (hx i)), zpow_neg]
  have h_step_hyp_14068 : 0 ≤ R := apply_nonneg _ _
  have h_step_hyp_16080 : R ^ M ≤ mvpoly_poly_ideal_mem_lem_34 ^ M := pow_le_pow_left₀ h_step_hyp_14068 (hle i) M
  have h_le_hyp_10214 : (∏ k, ⨆ j, FinitePlace.mk Q (primeSpectrumDef_32 e x k j)) * N ^ M ≤ R ^ 3 * N ^ M :=
    mul_le_mul_of_nonneg_right mvpoly_poly_tot_deg_le_lem_206 (by positivity)
  by_cases h1 : n = -1
  · have hs : IsPrimeSpectrumPropPred36 e e' x Q :=
      ⟨h_step_hyp_58940, h_step_hyp_57144, i, (WithZero.exp_log h0).symm.trans (congrArg WithZero.exp h1)⟩
    have h_mem_hyp_1210 : R = N := by rw [h_le_hyp_3060, h1, neg_neg, zpow_one]
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem hs]
    calc _ ≤ R ^ 3 * N ^ M := h_le_hyp_10214
      _ = R ^ M * N ^ 3 := by rw [h_mem_hyp_1210, mul_comm]
      _ ≤ mvpoly_poly_ideal_mem_lem_34 ^ M * N ^ 3 := mul_le_mul_of_nonneg_right h_step_hyp_16080 (by positivity)
  · have h_le_hyp_10502 : N ^ 2 ≤ R := by
      rw [h_le_hyp_3060, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hN.le (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 6 := ⟨M - 6, by omega⟩
    refine le_trans ?_ hS
    calc _ ≤ R ^ 3 * N ^ (m + 6) := h_le_hyp_10214
      _ ≤ R ^ 3 * (N ^ 2) ^ (m + 3) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN.le (by omega)) (by positivity)
      _ ≤ R ^ 3 * R ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_le_hyp_10502 _) (by positivity)
      _ = R ^ (m + 6) := by ring
      _ ≤ mvpoly_poly_ideal_mem_lem_34 ^ (m + 6) := h_step_hyp_16080

end Corollaries.WittSubspaceNs402.WittSubspaceNs936
