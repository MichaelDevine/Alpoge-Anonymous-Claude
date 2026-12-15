import Proofs.WittSubspace.WittSubspaceNs2MvpolyPolyNe

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

namespace WittSubspaceNs946

open Real IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

lemma ideal_norm_ideal_le_of_fin_place_lem_36 (w : FinitePlace K) {x : K} (h : 1 < w x) :
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ w x := by
  rw [← FinitePlace.norm_embedding_eq] at h ⊢
  set v := w.maximalIdeal
  set y := FinitePlace.embedding v x
  have hy : Valued.v y ≠ 0 := by
    intro h0
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_pos_apply _ h0] at h
    norm_num at h
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hy] at h ⊢
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  push_cast at h ⊢
  set k := (WithZero.unzero hy).toAdd
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := zpow_le_one_of_nonpos₀ hN.le hk
    linarith
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := by simp
    _ ≤ _ := zpow_le_zpow_right₀ hN.le (by omega)

lemma witt_subspace_le_of_fin_place_lem_78 (w : FinitePlace K) {x : K} (hx : x ≠ 0) (h : w x ≠ 1) :
    val_iff_lem_8 w ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  have h0 : 0 < w x := FinitePlace.pos_iff.mpr hx
  have hN : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold val_iff_lem_8
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by rw [map_inv₀]; exact one_lt_inv₀ h0 |>.mpr h1
    have := ideal_norm_ideal_le_of_fin_place_lem_36 w h2
    have := Real.log_le_log (by linarith) this
    have : log (w x⁻¹) ≤ log⁺ (w x⁻¹) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x) := Real.posLog_nonneg
    linarith
  · have := ideal_norm_ideal_le_of_fin_place_lem_36 w h1
    have := Real.log_le_log (by linarith) this
    have : log (w x) ≤ log⁺ (w x) := by rw [Real.posLog_apply]; exact le_max_right _ _
    have : 0 ≤ log⁺ (w x⁻¹) := Real.posLog_nonneg
    linarith

end WittSubspaceNs946

namespace WittSubspaceNs946

open Real IsDedekindDomain

lemma fin_place_iff_lem {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) : x ^ t < 1 ↔ x < 1 :=
  ⟨fun h => by
    by_contra h'
    push Not at h'
    exact absurd h (not_lt.mpr (Real.one_le_rpow h' ht.le)),
   fun h => Real.rpow_lt_one hx h ht⟩

variable {K : Type} [Field K] [NumberField K]

lemma fin_place_ideal_iff_lem_4 (l : FinitePlace K) (x : K) : 0 ≤ l x := by
  rw [FinitePlace.coe_apply]
  exact AbsoluteValue.nonneg _ _

lemma mvpoly_poly_val_iff_lem (l : FinitePlace K) (x : 𝓞 K) : l (x : K) < 1 ↔ x ∈ l.maximalIdeal.asIdeal := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_lt_one_iff_mem (K := K) (v := l.maximalIdeal) x

lemma prime_spectrum_fin_place_log_height_ne_zero_lem (l₁ l₂ : FinitePlace K) (h : ∀ x : 𝓞 K, l₁ (x : K) < 1 ↔ l₂ (x : K) < 1) : l₁ = l₂ := by
  rw [← FinitePlace.maximalIdeal_inj]
  apply HeightOneSpectrum.asIdeal_injective
  ext x
  rw [← mvpoly_poly_val_iff_lem, ← mvpoly_poly_val_iff_lem, h]

lemma log_height_sum_le_of_fin_place_lem_2 (U : Finset (FinitePlace K)) {c : K} (hc : c ≠ 0) :
    ∑ w ∈ U, log⁺ (w c) ≤ Height.logHeight₁ c := by
  have hs : (Function.support fun w : FinitePlace K => log⁺ (w c)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hc) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    exact hw (by rw [h1]; simp)
  have h1 : ∑ w ∈ U, log⁺ (w c) ≤ ∑ᶠ w : FinitePlace K, log⁺ (w c) := by
    rw [finsum_eq_sum_of_support_subset _ (s := U ∪ hs.toFinset) (by
      intro w hw
      simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hw)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => Real.posLog_nonneg)
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v c) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg)
  rw [NumberField.logHeight₁_eq]
  linarith

lemma finrank_le_of_fin_place_ideal_lem {E : Type} [Field E] [NumberField E] (l : FinitePlace K) (w : FinitePlace E)
    (p : ℕ) (hp : p.Prime) (hl : (p : 𝓞 K) ∈ l.maximalIdeal.asIdeal)
    (hw : (p : 𝓞 E) ∈ w.maximalIdeal.asIdeal) : val_iff_lem_8 l ≤ finrank ℚ K * val_iff_lem_8 w := by
  have h1 : Ideal.absNorm l.maximalIdeal.asIdeal ≤ p ^ finrank ℚ K := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hl)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact Nat.le_of_dvd (pow_pos hp.pos _) this
  have h2 : p ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
    have : Fact p.Prime := ⟨hp⟩
    have : w.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff w.maximalIdeal.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
        (by simpa using hw)
    rw [← Ideal.pow_inertiaDeg p]
    exact Nat.le_self_pow (Ideal.inertiaDeg_pos ..).ne' p
  have val_fld_1682 : (1 : ℝ) < (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold val_iff_lem_8
  calc log (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ≤ log ((p : ℝ) ^ finrank ℚ K) :=
        Real.log_le_log (by linarith) (by exact_mod_cast h1)
    _ = finrank ℚ K * log p := Real.log_pow _ _
    _ ≤ finrank ℚ K * log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        gcongr

end WittSubspaceNs946

theorem witt_subspace_eq_lem_2688 : WittSubspaceNs946 := by
  intro PolynomialRingsStruct220 hSp d s
  obtain ⟨D, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, h_le_hyp_2940, hFE, h_eq_hyp_6258, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := PolynomialRingsStruct220.IsDisjointAbsPrimeEventuallyPred F
  choose IsCoreArithmeticLtPred24 hcb using h_eq_hyp_6258
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → ArtinGaloisStruct462) := (algebraMap E ArtinGaloisStruct462).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image IsCoreArithmeticLtPred24 ∪
    (Finset.univ.filter (fun mvpolyPolyAbsDef_78 : Fin s × Fin s => mvpolyPolyAbsDef_78.1 ≠ mvpolyPolyAbsDef_78.2)).image (fun mvpolyPolyAbsDef_78 => IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.1 - IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.2)
    with h_step_hyp_53260
  have h_step_hyp_61424 : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [h_step_hyp_53260, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have h_card_le_hyp_316 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image IsCoreArithmeticLtPred24)
      ((Finset.univ.filter (fun mvpolyPolyAbsDef_78 : Fin s × Fin s => mvpolyPolyAbsDef_78.1 ≠ mvpolyPolyAbsDef_78.2)).image
        (fun mvpolyPolyAbsDef_78 => IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.1 - IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := IsCoreArithmeticLtPred24))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun mvpolyPolyAbsDef_78 : Fin s × Fin s => mvpolyPolyAbsDef_78.1 ≠ mvpolyPolyAbsDef_78.2))
      (f := fun mvpolyPolyAbsDef_78 => IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.1 - IsCoreArithmeticLtPred24 mvpolyPolyAbsDef_78.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun mvpolyPolyAbsDef_78 : Fin s × Fin s => mvpolyPolyAbsDef_78.1 ≠ mvpolyPolyAbsDef_78.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [h_step_hyp_53260]; omega
    exact_mod_cast this
  have core_arithmetic_le_lem_6836 := PolynomialRingsStruct220.part
  have h_le_hyp_11342 : 0 ≤ ht b := (core_arithmetic_le_lem_6836.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have h_log_height_hyp_72 : ∀ i, Height.logHeight₁ (IsCoreArithmeticLtPred24 i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := core_arithmetic_le_lem_6836.2 E (Fin 1) (fun _ => IsCoreArithmeticLtPred24 i) 0
    have h2 := (core_arithmetic_le_lem_6836.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (IsCoreArithmeticLtPred24 i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have h_log_height_finrank_le_hyp_2 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_step_hyp_4904 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [h_step_hyp_53260, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := h_log_height_hyp_72 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (IsCoreArithmeticLtPred24 i) (IsCoreArithmeticLtPred24 j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := h_log_height_hyp_72 i
      have := h_log_height_hyp_72 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with h_eq_hyp_5796
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [h_eq_hyp_5796, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (h_step_hyp_61424 c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with h_eq_hyp_7114
  have h_step_hyp_34106 : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    WittSubspaceNs946.prime_spectrum_fin_place_log_height_ne_zero_lem l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have h_finite_hyp_166 : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => h_step_hyp_34106 w l₁ l₂ h₁ h₂))
  refine ⟨h_finite_hyp_166.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ h_finite_hyp_166.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g h_mem_hyp_906 h_eq_hyp_9244 using hS'
    set G : h_finite_hyp_166.toFinset → FinitePlace E := fun x => g x.1 x.2 with h_step_hyp_17858
    have hginj : Set.InjOn G (h_finite_hyp_166.toFinset.attach : Set h_finite_hyp_166.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := h_eq_hyp_9244 x₂.1 x₂.2
      have matrix_linear_eq_zero_lem_1192 : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← matrix_linear_eq_zero_lem_1192] at h₂
      exact h_step_hyp_34106 _ _ _ (h_eq_hyp_9244 x₁.1 x₁.2) h₂
    have h_step_hyp_37046 : ∀ w : FinitePlace E, 0 ≤ val_iff_lem_8 w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have h_eq_hyp_5526 : ∀ x ∈ h_finite_hyp_166.toFinset.attach, val_iff_lem_8 x.1 ≤ d * val_iff_lem_8 (G x) := by
      intro ⟨l, hl⟩ _
      have hR := h_eq_hyp_9244 l hl
      show val_iff_lem_8 l ≤ d * val_iff_lem_8 (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← WittSubspaceNs946.mvpoly_poly_val_iff_lem]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← WittSubspaceNs946.mvpoly_poly_val_iff_lem]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc val_iff_lem_8 l ≤ finrank ℚ F * val_iff_lem_8 (g l hl) := WittSubspaceNs946.finrank_le_of_fin_place_ideal_lem l (g l hl) _ hp hl' hw'
        _ ≤ d * val_iff_lem_8 (g l hl) := by
          have := h_step_hyp_37046 (g l hl)
          gcongr
    have h_lt_hyp_2028 : ∑ w ∈ hW.toFinset, val_iff_lem_8 w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, val_iff_lem_8 w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [h_eq_hyp_5796] using hw
            calc val_iff_lem_8 w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := WittSubspaceNs946.witt_subspace_le_of_fin_place_lem_78 w (h_step_hyp_61424 c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := WittSubspaceNs946.log_height_sum_le_of_fin_place_lem_2 hW.toFinset (h_step_hyp_61424 c hc)
            have h2 := WittSubspaceNs946.log_height_sum_le_of_fin_place_lem_2 hW.toFinset (inv_ne_zero (h_step_hyp_61424 c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have h_step_hyp_26740 : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ h_finite_hyp_166.toFinset, val_iff_lem_8 l = ∑ x ∈ h_finite_hyp_166.toFinset.attach, val_iff_lem_8 x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ h_finite_hyp_166.toFinset.attach, d * val_iff_lem_8 (G x) := Finset.sum_le_sum h_eq_hyp_5526
      _ = ∑ w ∈ h_finite_hyp_166.toFinset.attach.image G, d * val_iff_lem_8 w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * val_iff_lem_8 w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * val_iff_lem_8 w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using h_mem_hyp_906 l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (h_step_hyp_37046 w)
      _ = d * ∑ w ∈ hW.toFinset, val_iff_lem_8 w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := h_log_height_finrank_le_hyp_2 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v core_arithmetic_eq_lem_15176
    obtain ⟨h_step_hyp_33434, t, ht, hvt⟩ := core_arithmetic_eq_lem_15176
    have hp := P.prime l
    have hvp : v (P.p l : ArtinGaloisStruct462) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : ArtinGaloisStruct462) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (WittSubspaceNs946.fin_place_ideal_iff_lem_4 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := PolynomialRingsStruct220.restrict E v h_step_hyp_33434 ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := WittSubspaceNs946.fin_place_iff_lem (WittSubspaceNs946.fin_place_ideal_iff_lem_4 l (x : F)) ht
      have e2 := WittSubspaceNs946.fin_place_iff_lem (WittSubspaceNs946.fin_place_ideal_iff_lem_4 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have h_le_hyp_4532 : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have matrix_linear_le_lem_796 : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact h_le_hyp_4532 ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact matrix_linear_le_lem_796 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem IsCoreArithmeticLtPred24 (Finset.mem_univ i)))
    · have h := matrix_linear_le_lem_796 (IsCoreArithmeticLtPred24 i - IsCoreArithmeticLtPred24 j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (IsCoreArithmeticLtPred24 i - IsCoreArithmeticLtPred24 j) = up (IsCoreArithmeticLtPred24 i) - up (IsCoreArithmeticLtPred24 j) from map_sub _ _ _, hcb, hcb] at h

end Arithmetic2.Parshin.WittSubspaceNs2
