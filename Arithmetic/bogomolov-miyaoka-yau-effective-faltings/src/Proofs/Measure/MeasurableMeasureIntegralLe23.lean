import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs3607

theorem aux_lem_451 {K : Type} [Field K] [Algebra aux_sym_7787 K] (σ : aux_sym_7787 →+* ℂ) (x : K)
    [FiniteDimensional aux_sym_7787⟮x⟯ K] (T : ℂ) :
    ENat.card {χ : AuxNs2369.AuxNs43 K σ // χ.1 x = T} ≤ finrank aux_sym_7787⟮x⟯ K := by
  rcases isEmpty_or_nonempty {χ : AuxNs2369.AuxNs43 K σ // χ.1 x = T} with h | h
  · rw [(ENat.card_eq_zero_iff_empty _).mpr h]; exact zero_le
  obtain ⟨χ₀⟩ := h
  let L := aux_sym_7787⟮x⟯
  let τ : L →+* ℂ := χ₀.1.1.comp (algebraMap L K)
  letI : Algebra L ℂ := τ.toAlgebra
  letI : Algebra aux_sym_7787 ℂ := σ.toAlgebra
  have key : ∀ χ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 x = T}, ∀ l : L,
      χ.1.1 (algebraMap L K l) = τ l := by
    intro χ l
    let f : ∀ _ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 x = T}, L →ₐ[aux_sym_7787] ℂ := fun χ =>
      { toRingHom := χ.1.1.comp (algebraMap L K)
        commutes' := fun a => by
          have := congrArg (fun g => g a) χ.1.2
          simpa [RingHom.algebraMap_toAlgebra] using this }
    have : f χ = f χ₀ := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [f, χ.2, χ₀.2]
    exact congrArg (fun g => g l) this
  let F : {χ : AuxNs2369.AuxNs43 K σ // χ.1 x = T} → (K →ₐ[L] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun l => key χ l }
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg AlgHom.toRingHom h
  calc ENat.card _ ≤ ENat.card (K →ₐ[L] ℂ) := ENat.card_le_card_of_injective hF
    _ = Nat.card (K →ₐ[L] ℂ) := by simp
    _ ≤ _ := by exact_mod_cast card_algHom_le_finrank L K ℂ

theorem aux_sym_283 {a ρ r R B c e d : ℝ} {w : ℕ} (hw : 0 < w) (ha : 0 ≤ a) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 < R) (hB : 0 ≤ B) (hc : 0 ≤ c) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ e * (2 / w))
    (h : a * ρ ^ w ≤ B * min 1 (min (ρ / r) (R / ρ)) ^ e) :
    (c * a) ^ (2 / w : ℝ) ≤ (c * B) ^ (2 / w : ℝ) * (min (ρ / r) (R / ρ) ^ d / ρ ^ 2) := by
  set m := min 1 (min (ρ / r) (R / ρ)) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min (div_pos hρ hr) (div_pos hR hρ))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmm : m ≤ min (ρ / r) (R / ρ) := min_le_right _ _
  have h_step_779 : 0 < ρ ^ w := pow_pos hρ w
  have h1 : c * a ≤ c * B * m ^ e / ρ ^ w := by
    rw [le_div_iff₀ h_step_779]
    calc c * a * ρ ^ w = c * (a * ρ ^ w) := by ring
      _ ≤ c * (B * m ^ e) := mul_le_mul_of_nonneg_left h hc
      _ = c * B * m ^ e := by ring
  have hp : (0 : ℝ) ≤ 2 / w := by positivity
  have aux_sym_5848 : (w : ℝ) * (2 / w) = ((2 : ℕ) : ℝ) := by
    have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp; norm_num
  calc (c * a) ^ (2 / w : ℝ) ≤ (c * B * m ^ e / ρ ^ w) ^ (2 / w : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 hp
    _ = (c * B) ^ (2 / w : ℝ) * m ^ (e * (2 / w)) / ρ ^ 2 := by
        rw [Real.div_rpow (by positivity) h_step_779.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hm0.le, ← Real.rpow_natCast ρ w, ← Real.rpow_mul hρ.le, aux_sym_5848,
          Real.rpow_natCast]
    _ ≤ (c * B) ^ (2 / w : ℝ) * m ^ d / ρ ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hd
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ ≤ (c * B) ^ (2 / w : ℝ) * min (ρ / r) (R / ρ) ^ d / ρ ^ 2 := by
        gcongr
    _ = _ := by ring

end AuxNs3607

theorem AuxNs3607 : auxDef_9134 := by
  intro hV hIP h_step_27543 N₀ N w δ hδ
  obtain ⟨A₁, hA₁⟩ := hIP N₀ N w
  by_cases h_step_35341 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨0, ?_⟩
    intro K _ _ _ X s b hB aux_sym_8921 hN hw
    exfalso
    apply h_step_35341
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, aux_sym_6804⟩ := h_step_35341
  have h_step_25227 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_step_42370 : (0 : ℝ) < N₀ := by exact_mod_cast aux_sym_6804
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have aux_sym_6653 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, hA₂⟩ := h_step_27543 d aux_sym_6653
  set A₁' := max A₁ 0 with h_step_37486
  set A₂' := max A₂ 0 with h_step_11002
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with h_step_18648
  have h_step_514 : 0 ≤ A₁' := le_max_right _ _
  have h_step_7076 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), ?_⟩
  intro K _ _ _ X s b hB aux_sym_8921 hN hw σ r R φ hφ h_step_26073 h_step_35244 q hq
  have hfin : FiniteDimensional aux_sym_7787⟮X.x⟯ K := (hV.aux_sym_3699 aux_sym_7787 K X s b hB).2.1
  have aux_sym_4074 := hB.two
  have hrR : r ≤ R := by
    have aux_sym_8036 : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (h_step_35244.2 ⟨0, by omega⟩ ⟨1, by omega⟩ aux_sym_8036).1.trans (h_step_35244.2 _ _ aux_sym_8036).2
  have hr : 0 < r := h_step_35244.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set aux_sym_2031 : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with h_step_4739
  have h_step_10967 : 0 ≤ aux_sym_2031 := by positivity
  have aux_sym_2202 : ∀ T : ℂ, ∀ χ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : aux_sym_7787) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (aux_sym_2031 * ∑ i, g i T) := by
    intro T χ
    have aux_sym_6589 : (fun a => ‖χ.1.1 (algebraMap aux_sym_7787 K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB aux_sym_8921 hN hw χ.1.1 r R φ hφ (aux_sym_6589 ▸ h_step_26073) (aux_sym_6589 ▸ h_step_35244)
    have hρ : ‖χ.1.1 (X.x - algebraMap aux_sym_7787 K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨h_step_22640, aux_sym_7917⟩ := hi _ rfl
    rw [hρ] at h_step_22640 aux_sym_7917
    have aux_sym_4595 : ‖χ.1.1 ((q : aux_sym_7787) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [aux_sym_4595]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ aux_sym_2031 * g i T := by
          have hbd' := aux_sym_7917.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact AuxNs3607.aux_sym_283 hw (norm_nonneg _) h_step_22640 hr hR h_step_514 (abs_nonneg _)
            aux_sym_6653.le (min_le_right _ _) hbd'
      _ ≤ aux_sym_2031 * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) h_step_10967
  have h_step_34797 : aux_sym_377 X ≤ N₀ := by omega
  have h_step_40890 : ∀ T : ℂ, (∑' χ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : aux_sym_7787) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (aux_sym_2031 * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 X.x = T},
          ENNReal.ofReal (aux_sym_2031 * ∑ i, g i T) := ENNReal.tsum_le_tsum (aux_sym_2202 T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := AuxNs3607.aux_lem_451 σ X.x T
          have h2 : (finrank aux_sym_7787⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast h_step_34797
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (aux_sym_2031 * ∑ i, g i T) =
      ENNReal.ofReal aux_sym_2031 * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul h_step_10967, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have aux_sym_8596 : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have h_step_38824 : (N₀ : ℝ) * aux_sym_2031 * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have h_step_33797 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have aux_sym_2439 : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have aux_sym_5406 := Real.rpow_le_one aux_sym_2439 hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        aux_sym_2031 * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have h_step_27260 : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le h_step_33797
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * aux_sym_2031 * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * aux_sym_2031 * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = aux_sym_2031 * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ aux_sym_2031 * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [h_step_18648]
          linarith
      _ ≤ 1 := hsplit ▸ aux_sym_5406
  unfold AuxNs2369.integralRingHomComplexDef
  calc ∫⁻ T : ℂ, ∑' χ : {χ : AuxNs2369.AuxNs43 K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : aux_sym_7787) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (aux_sym_2031 * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono h_step_40890
    _ = (N₀ : ENNReal) * ENNReal.ofReal aux_sym_2031 * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => aux_sym_8596 i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal aux_sym_2031 * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * aux_sym_2031 * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * aux_sym_2031) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h_step_38824
    _ = 1 := ENNReal.ofReal_one

end aux_sym_5167.AuxNs6225.aux_sym_3661
