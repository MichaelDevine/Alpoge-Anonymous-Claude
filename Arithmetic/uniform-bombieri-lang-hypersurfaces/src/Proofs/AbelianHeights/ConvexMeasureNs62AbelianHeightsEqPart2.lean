module
public import Proofs.AbelianHeights.ConvexMeasureNs62TorsionTensorLiouvilleLe
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62CombinatoricsGraph1258
public import Proofs.AbelianHeights.ConvexMeasureNs62TorsionArtinGalois1550
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticEqPart4
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLePart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart30
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart9

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma abelian_heights_eq_zero_lem_184 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at core_arithmetic_eq_of_has_deriv_lem
  have hn : n = 0 := by
    rcases core_arithmetic_eq_of_has_deriv_lem with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma abelian_heights_prop_lem_352 {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : IsAbelianHeightsExistsPred136 L Λ s) :
    IsAbelianHeightsExistsPred136 L' Λ' (s.image (c⁻¹ * ·)) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  have hcc : ∀ t : ℂ, c * (c⁻¹ * t) = t := fun t ↦ mul_inv_cancel_left₀ hc t
  refine ⟨fun z hz ↦ (hΛ z).2 (hle ((hL z).1 hz)), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl
    rw [hΛ, hL, hcc]
    exact hmem t ht
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ t ht rfl _ t' ht' rfl h
    rw [hL, mul_sub, hcc, hcc] at h
    rw [hinj t ht t' ht' h]
  · intro z hz
    rcases hcov (c * z) ((hΛ z).1 hz) with h | ⟨t, ht, h⟩
    · exact Or.inl ((hL z).2 h)
    · refine Or.inr ⟨c⁻¹ * t, Finset.mem_image_of_mem _ ht, ?_⟩
      rw [hL, mul_sub, hcc]
      exact h

private lemma abelian_heights_mem_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * polynomialRingsDef_88 p a τ ∈ (abelianHeightsDef_192 τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * polynomialRingsDef_88 p a τ = (a 0).val - (a 1).val * τ := by
    rw [polynomialRingsDef_88]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [abelianHeightsDef_192]
  push_cast
  ring

private lemma abelian_heights_eq_of_prime_zmod_lem_12 {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : polynomialRingsDef_88 p a τ - polynomialRingsDef_88 p b τ ∈ (abelianHeightsDef_192 τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [abelianHeightsDef_192, polynomialRingsDef_88] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := abelian_heights_eq_zero_lem_184 h0
  have zmodDef_48 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact zmodDef_48 _ _ m h₀
  · exact (zmodDef_48 _ _ n h₁).symm

private lemma abelian_heights_prop_of_prime_coprime_lem {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : IsAbelianHeightsExistsPred136 (abelianHeightsDef_192 τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : polynomialRingsDef_88 p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := matrix_linear_eq_lem_6234 _ _ s hs _ h
  have h₂ := abelian_heights_mem_of_prime_zmod_lem τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : polynomialRingsDef_88 p a τ ∈ (abelianHeightsDef_192 τ).lattice := by
    have e : polynomialRingsDef_88 p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * polynomialRingsDef_88 p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * polynomialRingsDef_88 p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination polynomialRingsDef_88 p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine abelian_heights_eq_of_prime_zmod_lem_12 (τ := τ) (b := 0) ?_
  simpa [polynomialRingsDef_88] using hx

section Place

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma abelian_heights_le_lem_1140 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v) {x : L}
    (hx : 0 ≤ valPrimeSpectrumDef_6 w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [schemes_curves_eq_lem_3492 x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma abelian_heights_lt_of_val_lem_4 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [schemes_curves_eq_lem_3492 x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold valPrimeSpectrumDef_6
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma val_eq_lem_284 (schemes_curves_eq_lem_3492 : IsPrimeSpectrumPropPred2 ι w K hK v) {n : ℕ} (core_arithmetic_le_lem_1142 : n ≠ 0)
    (hn : valPrimeSpectrumDef_6 w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, schemes_curves_eq_lem_3492 _ (Nat.cast_ne_zero.2 core_arithmetic_le_lem_1142), hn, neg_zero, zpow_zero]

end Place

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_12 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = discrMatrixDef τ) (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : IsAbelianHeightsExistsPred136 (abelianHeightsDef_192 τ) Λ₁ s₁) (hs₂ : IsAbelianHeightsExistsPred136 (abelianHeightsDef_192 τ) Λ₂ s₂)
    (hw : valPrimeSpectrumDef_6 w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (h_dvd_hyp_62 : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (h_step_hyp_42484 : ∀ k v, ι (ξ 0 k v) = absZmodDef_22 k Λ₁ (polynomialRingsDef_88 p v τ))
    (h_step_hyp_55156 : ∀ k v, ι (ξ 1 k v) = absZmodDef_22 k Λ₂ (polynomialRingsDef_88 p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : abelianHeightsDef_74 τ = abelianHeightsDef_48 (abelianHeightsDef_192 τ) := by
    simp only [abelianHeightsDef_74, abelianHeightsDef_246, abelianHeightsDef_328, abelianHeightsDef_48]
    ring
  have hD0 : abelianHeightsDef_48 (abelianHeightsDef_192 τ) ≠ 0 := hD ▸ discr_ne_zero_lem_16 τ
  obtain ⟨c, h_le_hyp_5458⟩ :=
    IsAlgClosed.exists_pow_nat_eq (abelianHeightsDef_48 (abelianHeightsDef_192 τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using h_le_hyp_5458.symm)
  obtain ⟨M, hM, h_card_hyp_146, h_step_hyp_2272, -⟩ := deriv_iff_lem_18 (abelianHeightsDef_192 τ) hc
  obtain ⟨h_step_hyp_58036, h_step_hyp_27026, -, -, -⟩ := deriv_iff_lem_18 Λ₁ hc
  obtain ⟨h_step_hyp_22712, h_step_hyp_48482, -, -, -⟩ := deriv_iff_lem_18 Λ₂ hc
  have h_eq_hyp_7074 := abelian_heights_prop_lem_352 hc hM h_step_hyp_27026 hs₁
  have h_eq_hyp_6094 := abelian_heights_prop_lem_352 hc hM h_step_hyp_48482 hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : abelianHeightsDef_48 M = 1 := by
    have e : abelianHeightsDef_48 M = c ^ 12 * abelianHeightsDef_48 (abelianHeightsDef_192 τ) := by
      simp only [abelianHeightsDef_48, h_card_hyp_146, h_step_hyp_2272]
      ring
    rw [e, h_le_hyp_5458, inv_mul_cancel₀ hD0]
  have matrix_eq_zero_lem_168 : zmodDef_170 τ = ι j := by rw [hj]; exact core_arithmetic_ne_zero_lem_430 τ
  have h_step_hyp_6044 : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← matrix_eq_zero_lem_168, zmodDef_170, hD, abelianHeightsDef_246, h_card_hyp_146]
    have e : (c ^ 4 * (abelianHeightsDef_192 τ).g₂) ^ 3 = c ^ 12 * (abelianHeightsDef_192 τ).g₂ ^ 3 := by ring
    rw [e, h_le_hyp_5458]
    field_simp
    ring
  have h_step_hyp_21772 : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [abelianHeightsDef_48] at h
    linear_combination (-1728) * h + h_step_hyp_6044
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have h_step_hyp_49918 : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← h_step_hyp_6044]
      field_simp
    rw [e]
    exact halg _
  have h_step_hyp_47352 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← h_step_hyp_21772]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, h_eq_hyp_2040⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [h_eq_hyp_2040]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, schemes_curves_eq_lem_3492, h_step_hyp_19038, h_step_hyp_14798, h_step_hyp_13734⟩ := deriv_exists_of_prime_spectrum_lem ι w M h_step_hyp_49918 h_step_hyp_47352 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      valPrimeSpectrumDef_6 w (x : L) = 0 := by
    intro x y hxy hy
    refine abelian_heights_eq_zero_of_prime_spectrum_lem_12 hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have matrix_linear_eq_lem_4296 : v 2 = 1 := by
    have h := val_eq_lem_284 schemes_curves_eq_lem_3492 (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [h_eq_hyp_2040]; ring) (by omega))
    simpa using h
  have h_log_le_hyp_782 : v 3 = 1 := by
    have h := val_eq_lem_284 schemes_curves_eq_lem_3492 (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [h_eq_hyp_2040]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    val_eq_lem_284 schemes_curves_eq_lem_3492 hm0.ne' (hw' m 6 (by rw [h_eq_hyp_2040]; ring) (by norm_num))
  have h_step_hyp_12192 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, matrix_linear_eq_lem_4296, h_log_le_hyp_782]
    norm_num
  have h_step_hyp_59324 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, h_log_le_hyp_782]
    norm_num
  have h_le_hyp_12792 : v ⟨ι j, hK j⟩ ≤ 1 := abelian_heights_le_lem_1140 schemes_curves_eq_lem_3492 h_step_hyp_29518
  have hv₂ : v ⟨M.g₂, h_step_hyp_19038⟩ ≤ 1 := by
    have e : (⟨M.g₂, h_step_hyp_19038⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact h_step_hyp_6044)
    have h := congrArg v e
    rw [map_mul, map_pow, h_step_hyp_12192, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ h_le_hyp_12792)
  have val_fld_5076 : v ⟨M.g₃, h_step_hyp_14798⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, h_step_hyp_14798⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact h_step_hyp_21772)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, h_step_hyp_12192, h_step_hyp_59324, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le h_le_hyp_12792 h_step_hyp_12192.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * polynomialRingsDef_88 p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = polynomialRingsDef_88 p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact abelian_heights_eq_of_prime_zmod_lem_12 h
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have h_mem_hyp_1044 : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [IsConvexMeasureExistsPred82] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have h_card_hyp_116 : Z.card = p ^ 2 - 1 := by
    rw [IsConvexMeasureExistsPred82, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have h_exists_hyp_214 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := h_mem_hyp_1044 z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * polynomialRingsDef_88 p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * polynomialRingsDef_88 p a τ) := by
      rw [h_eq_hyp_2040]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (abelian_heights_mem_of_prime_zmod_lem τ a) _
  have h_diff_on_diff_hyp_30 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := h_mem_hyp_1044 z hz
    obtain ⟨b, -, rfl⟩ := h_mem_hyp_1044 z' hz'
    rw [hfinj a b h]
  have h_step_hyp_40950 : ∀ z ∈ Z, z ∉ h_step_hyp_58036.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_mem_hyp_1044 z hz
    rw [h_step_hyp_27026, hcf]
    exact abelian_heights_prop_of_prime_coprime_lem hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h_dvd_hyp_62) ha
  have h_step_hyp_23534 : ∀ z ∈ Z, z ∉ h_step_hyp_22712.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_mem_hyp_1044 z hz
    rw [h_step_hyp_48482, hcf]
    exact abelian_heights_prop_of_prime_coprime_lem hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h_dvd_hyp_62) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [h_card_hyp_116, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have h_step_hyp_15488 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : absZmodDef_22 k h_step_hyp_58036 z ∈ K)
      (h₂ : absZmodDef_22 k h_step_hyp_22712 z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := h_mem_hyp_1044 z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show absZmodDef_22 k h_step_hyp_58036 (f a) - absZmodDef_22 k h_step_hyp_22712 (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [matrix_linear_eq_lem_9866 k hc h_step_hyp_27026, matrix_linear_eq_lem_9866 k hc h_step_hyp_48482, hcf, ← h_step_hyp_42484, ← h_step_hyp_55156, map_sub]
    rw [e]
    exact abelian_heights_lt_of_val_lem_4 schemes_curves_eq_lem_3492 (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, h_le_hyp_2840, coreArithmeticDef_2274, ha, hcd, h_step_hyp_59630⟩ :=
    abelian_heights_prop_of_deriv_card_lem M K v matrix_linear_eq_lem_4296 h_log_le_hyp_782 h_step_hyp_19038 h_step_hyp_14798 hv₂ val_fld_5076 hΔ hm0 hvm h_step_hyp_13734 h_eq_hyp_7074 h_eq_hyp_6094
      (by rw [hcard, h_eq_hyp_2040]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, h_eq_hyp_2040]; exact ⟨p * (s₁.card + 1), by ring⟩) Z h_exists_hyp_214 h_step_hyp_40950 h_step_hyp_23534 h_diff_on_diff_hyp_30 hZc h_step_hyp_15488
  have heq := combinatorics_graph_prop_lem_990 h_eq_hyp_7074 h_eq_hyp_6094 he hl h_le_hyp_2840 coreArithmeticDef_2274 ha hcd h_step_hyp_59630
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ h_step_hyp_58036.lattice := fun z ↦ by
    rw [h_step_hyp_27026, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ h_step_hyp_22712.lattice := fun z ↦ by
    rw [h_step_hyp_48482, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end Corollaries.ConvexMeasureNs62
