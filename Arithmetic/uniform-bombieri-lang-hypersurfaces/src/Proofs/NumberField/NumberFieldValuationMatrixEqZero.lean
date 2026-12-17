module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation2
public import Proofs.NumberField.NumberFieldPolyMatrixLe10
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField14
public import Proofs.NumberField.NumberFieldPolyMatrixEq11
public import Proofs.NumberField.NumberFieldValuationMatrixLe
public import Proofs.Complex.ComplexEq2
public import Proofs.Topology.ComplexFilterEq2
public import Proofs.Submodule.SubmoduleComplexFinset

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma eq_zero_of_complex_lem_128 {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have aux_sym_6739 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at aux_sym_6739
  have hn : n = 0 := by
    rcases aux_sym_6739 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  exact ⟨by simpa using h, rfl⟩

private lemma of_complex_finset_lem_5 {L Λ L' Λ' : PeriodPair} {s : Finset ℂ} {c : ℂ}
    (hc : c ≠ 0) (hL : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice)
    (hΛ : ∀ z, z ∈ Λ'.lattice ↔ c * z ∈ Λ.lattice) (hs : complexFinsetDef_9 L Λ s) :
    complexFinsetDef_9 L' Λ' (s.image (c⁻¹ * ·)) := by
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

private lemma complex_mem_of_zmod_prime_lem {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) :
    (p : ℂ) * aux_sym_728 p a τ ∈ (aux_sym_2315 τ).lattice := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℂ) * aux_sym_728 p a τ = (a 0).val - (a 1).val * τ := by
    rw [aux_sym_728]
    field_simp
  rw [e, PeriodPair.mem_lattice]
  refine ⟨(a 0).val, -((a 1).val : ℤ), ?_⟩
  simp only [aux_sym_2315]
  push_cast
  ring

private lemma eq_of_zmod_prime_lem_12 {p : ℕ} [Fact p.Prime] {τ : ℍ} {a b : Fin 2 → ZMod p}
    (h : aux_sym_728 p a τ - aux_sym_728 p b τ ∈ (aux_sym_2315 τ).lattice) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  simp only [aux_sym_2315, aux_sym_728] at hmn
  rw [div_sub_div_same, eq_div_iff hp] at hmn
  have h0 : ((((a 0).val - (b 0).val - p * m : ℤ)) : ℂ) +
      ((((b 1).val - (a 1).val - p * n : ℤ)) : ℂ) * τ = 0 := by
    push_cast
    linear_combination -hmn
  obtain ⟨h₀, h₁⟩ := eq_zero_of_complex_lem_128 h0
  have aux_sym_1515 : ∀ x y : ZMod p, ∀ k : ℤ, (x.val : ℤ) - y.val - p * k = 0 → x = y := by
    intro x y k hk
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hd : (x.val : ℤ) - y.val = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ)) ⟨k, by linarith⟩ (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective p (by omega)
  funext i
  fin_cases i
  · exact aux_sym_1515 _ _ m h₀
  · exact (aux_sym_1515 _ _ n h₁).symm

private lemma of_zmod_prime_lem_10 {p : ℕ} [Fact p.Prime] {τ : ℍ} {Λ : PeriodPair}
    {s : Finset ℂ} (hs : complexFinsetDef_9 (aux_sym_2315 τ) Λ s) (hp : Nat.Coprime p (s.card + 1))
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : aux_sym_728 p a τ ∉ Λ.lattice := by
  intro h
  have h₁ := aux_lem_14747 _ _ s hs _ h
  have h₂ := complex_mem_of_zmod_prime_lem τ a
  have hg := Nat.gcd_eq_gcd_ab p (s.card + 1)
  rw [Nat.Coprime.gcd_eq_one hp, Nat.cast_one] at hg
  have hx : aux_sym_728 p a τ ∈ (aux_sym_2315 τ).lattice := by
    have e : aux_sym_728 p a τ =
        ((p.gcdA (s.card + 1) : ℤ) : ℂ) * ((p : ℂ) * aux_sym_728 p a τ) +
          ((p.gcdB (s.card + 1) : ℤ) : ℂ) * (((s.card : ℂ) + 1) * aux_sym_728 p a τ) := by
      have hg' := congrArg (fun k : ℤ ↦ (k : ℂ)) hg
      push_cast at hg'
      linear_combination aux_sym_728 p a τ * hg'
    rw [e, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (Submodule.smul_mem _ _ h₂) (Submodule.smul_mem _ _ h₁)
  apply ha
  refine eq_of_zmod_prime_lem_12 (τ := τ) (b := 0) ?_
  simpa [aux_sym_728] using hx

section aux_sym_9762

variable {L : Type} [Field L] [NumberField L] {ι : L →+* ℂ} {w : HeightOneSpectrum (𝓞 L)}
  {K : Subfield ℂ} {hK : ∀ x : L, ι x ∈ K} {v : Valuation K ℝ≥0}

private lemma aux_le_lem_10320 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v) {x : L}
    (hx : 0 ≤ aux_sym_7900 w x) : v ⟨ι x, hK x⟩ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_le_one
  · rw [aux_sym_9549 x hx0]
    exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 hx)

private lemma aux_lt_lem_1061 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v) {x : L}
    (hx : w.valuation L x < 1) : v ⟨ι x, hK x⟩ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have e : (⟨ι 0, hK 0⟩ : K) = 0 := Subtype.ext (by simp)
    rw [e, map_zero]
    exact zero_lt_one
  · rw [aux_sym_9549 x hx0]
    refine zpow_lt_one_of_neg₀ one_lt_two (neg_lt_zero.2 ?_)
    unfold aux_sym_7900
    rw [neg_pos, ← WithZero.log_one]
    exact (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx0) one_ne_zero).2 hx

private lemma aux_eq_lem_9859 (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v) {n : ℕ} (aux_sym_1930 : n ≠ 0)
    (hn : aux_sym_7900 w (n : L) = 0) : v (n : K) = 1 := by
  have e : (n : K) = ⟨ι n, hK n⟩ := Subtype.ext (by simp)
  rw [e, aux_sym_9549 _ (Nat.cast_ne_zero.2 aux_sym_1930), hn, neg_zero, zpow_zero]

end aux_sym_9762

theorem eq_of_number_field_ring_hom_lem_6 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} [Fact p.Prime] (τ : ℍ) (j : L)
    (hj : ι j = aux_sym_10519 τ) (h_step_26083 : 0 ≤ aux_sym_7900 w j) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : complexFinsetDef_9 (aux_sym_2315 τ) Λ₁ s₁) (hs₂ : complexFinsetDef_9 (aux_sym_2315 τ) Λ₂ s₂)
    (hw : aux_sym_7900 w ((6 * p * (s₁.card + 1) * (s₂.card + 1) : ℕ) : L) = 0)
    (hsize : 24 * (s₁.card + s₂.card + 2) < p ^ 2)
    (h_step_13302 : Nat.Coprime p ((s₁.card + 1) * (s₂.card + 1)))
    (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (h_step_37497 : ∀ k v, ι (ξ 0 k v) = weierstrassComplexDef_19 k Λ₁ (aux_sym_728 p v τ))
    (h_step_48828 : ∀ k v, ι (ξ 1 k v) = weierstrassComplexDef_19 k Λ₂ (aux_sym_728 p v τ))
    (hcong : ∀ k v, v ≠ 0 → w.valuation L (ξ 0 k v - ξ 1 k v) < 1) :
    Λ₁.lattice = Λ₂.lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hD : complexDef_55 τ = complexDef_31 (aux_sym_2315 τ) := by
    simp only [complexDef_55, complexDef_157, complexDef_214, complexDef_31]
    ring
  have hD0 : complexDef_31 (aux_sym_2315 τ) ≠ 0 := hD ▸ aux_ne_zero_lem_948 τ
  obtain ⟨c, h_step_19645⟩ :=
    IsAlgClosed.exists_pow_nat_eq (complexDef_31 (aux_sym_2315 τ))⁻¹ (by norm_num : 0 < 12)
  have hc : c ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hD0 (by simpa using h_step_19645.symm)
  obtain ⟨M, hM, h_step_44729, h_step_1949, -⟩ := weierstrass_iff_of_complex_lem_2 (aux_sym_2315 τ) hc
  obtain ⟨h_step_51344, h_step_23900, -, -, -⟩ := weierstrass_iff_of_complex_lem_2 Λ₁ hc
  obtain ⟨h_step_20095, h_step_42910, -, -, -⟩ := weierstrass_iff_of_complex_lem_2 Λ₂ hc
  have h_step_40669 := of_complex_finset_lem_5 hc hM h_step_23900 hs₁
  have h_step_35079 := of_complex_finset_lem_5 hc hM h_step_42910 hs₂
  have hcard : ∀ s : Finset ℂ, (s.image (c⁻¹ * ·)).card = s.card := fun s ↦
    Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hc))
  have hΔ : complexDef_31 M = 1 := by
    have e : complexDef_31 M = c ^ 12 * complexDef_31 (aux_sym_2315 τ) := by
      simp only [complexDef_31, h_step_44729, h_step_1949]
      ring
    rw [e, h_step_19645, inv_mul_cancel₀ hD0]
  have aux_sym_5952 : aux_sym_4549 τ = ι j := by rw [hj]; exact aux_lem_17339 τ
  have h_step_5278 : M.g₂ ^ 3 * 1728 = ι j := by
    rw [← aux_sym_5952, aux_sym_4549, hD, complexDef_157, h_step_44729]
    have e : (c ^ 4 * (aux_sym_2315 τ).g₂) ^ 3 = c ^ 12 * (aux_sym_2315 τ).g₂ ^ 3 := by ring
    rw [e, h_step_19645]
    field_simp
    ring
  have h_step_19264 : 27 * M.g₃ ^ 2 * 1728 = ι j - 1728 := by
    have h := hΔ
    rw [complexDef_31] at h
    linear_combination (-1728) * h + h_step_5278
  have halg : ∀ x : L, IsAlgebraic ℚ (ι x) := fun x ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom
  have h_step_44173 : IsAlgebraic ℚ M.g₂ := by
    refine IsAlgebraic.of_pow (n := 3) (by norm_num) ?_
    have e : M.g₂ ^ 3 = ι (j / 1728) := by
      rw [map_div₀, map_ofNat, ← h_step_5278]
      field_simp
    rw [e]
    exact halg _
  have h_step_41858 : IsAlgebraic ℚ M.g₃ := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    have e : M.g₃ ^ 2 = ι ((j - 1728) / (27 * 1728)) := by
      rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, ← h_step_19264]
      field_simp
    rw [e]
    exact halg _
  obtain ⟨m, h_step_11530⟩ : ∃ m, m = p * (s₁.card + 1) * (s₂.card + 1) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [h_step_11530]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨K, hK, v, aux_sym_9549, h_step_16841, h_step_13045, h_step_12115⟩ := weierstrass_valuation_mem_of_number_field_lem ι w M h_step_44173 h_step_41858 hm0
  have hw' : ∀ x y : ℕ, x * y = 6 * p * (s₁.card + 1) * (s₂.card + 1) → y ≠ 0 →
      aux_sym_7900 w (x : L) = 0 := by
    intro x y hxy hy
    refine eq_zero_of_number_field_lem_21 hy ?_
    rw [← Nat.cast_mul, hxy]
    exact hw
  have aux_sym_3543 : v 2 = 1 := by
    have h := aux_eq_lem_9859 aux_sym_9549 (n := 2) (by norm_num)
      (hw' 2 (3 * m) (by rw [h_step_11530]; ring) (by omega))
    simpa using h
  have h_step_38136 : v 3 = 1 := by
    have h := aux_eq_lem_9859 aux_sym_9549 (n := 3) (by norm_num)
      (hw' 3 (2 * m) (by rw [h_step_11530]; ring) (by omega))
    simpa using h
  have hvm : v (m : K) = 1 :=
    aux_eq_lem_9859 aux_sym_9549 hm0.ne' (hw' m 6 (by rw [h_step_11530]; ring) (by norm_num))
  have h_step_10744 : v (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, aux_sym_3543, h_step_38136]
    norm_num
  have h_step_52489 : v (27 : K) = 1 := by
    rw [show (27 : K) = 3 ^ 3 by norm_num, map_pow, h_step_38136]
    norm_num
  have h_step_45966 : v ⟨ι j, hK j⟩ ≤ 1 := aux_le_lem_10320 aux_sym_9549 h_step_26083
  have hv₂ : v ⟨M.g₂, h_step_16841⟩ ≤ 1 := by
    have e : (⟨M.g₂, h_step_16841⟩ : K) ^ 3 * 1728 = ⟨ι j, hK j⟩ :=
      Subtype.ext (by push_cast; exact h_step_5278)
    have h := congrArg v e
    rw [map_mul, map_pow, h_step_10744, mul_one] at h
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ h_step_45966)
  have aux_sym_8314 : v ⟨M.g₃, h_step_13045⟩ ≤ 1 := by
    have e : 27 * (⟨M.g₃, h_step_13045⟩ : K) ^ 2 * 1728 = ⟨ι j, hK j⟩ - 1728 :=
      Subtype.ext (by push_cast; exact h_step_19264)
    have h := congrArg v e
    rw [map_mul, map_mul, map_pow, h_step_10744, h_step_52489, one_mul, mul_one] at h
    have hle : v (⟨ι j, hK j⟩ - 1728) ≤ 1 := (v.map_sub _ _).trans (max_le h_step_45966 h_step_10744.le)
    exact (pow_le_one_iff_of_nonneg zero_le (by norm_num)).1 (h ▸ hle)
  obtain ⟨f, hf⟩ : ∃ f : (Fin 2 → ZMod p) → ℂ, f = fun a ↦ c⁻¹ * aux_sym_728 p a τ := ⟨_, rfl⟩
  have hcf : ∀ a, c * f a = aux_sym_728 p a τ := fun a ↦ by
    rw [hf]
    exact mul_inv_cancel_left₀ hc _
  have hfinj : ∀ a b, f a - f b ∈ M.lattice → a = b := by
    intro a b h
    rw [hM, mul_sub, hcf, hcf] at h
    exact eq_of_zmod_prime_lem_12 h
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Finset ℂ, Z = (Finset.univ.filter (· ≠ (0 : Fin 2 → ZMod p))).image f :=
    ⟨_, rfl⟩
  have h_step_12919 : ∀ z ∈ Z, ∃ a, a ≠ 0 ∧ f a = z := by
    intro z hz
    rw [aux_sym_5944] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  have h_step_37199 : Z.card = p ^ 2 - 1 := by
    rw [aux_sym_5944, Finset.card_image_of_injOn, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    intro a _ b _ hab
    exact hfinj a b (by rw [hab, sub_self]; exact M.lattice.zero_mem)
  have h_step_24546 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := h_step_12919 z hz
    rw [hM, mul_left_comm, hcf]
    have e : (m : ℂ) * aux_sym_728 p a τ =
        (((s₁.card + 1) * (s₂.card + 1) : ℕ) : ℂ) * ((p : ℂ) * aux_sym_728 p a τ) := by
      rw [h_step_11530]
      push_cast
      ring
    rw [e, ← nsmul_eq_mul]
    exact nsmul_mem (complex_mem_of_zmod_prime_lem τ a) _
  have h_step_38057 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z' := by
    intro z hz z' hz' h
    obtain ⟨a, -, rfl⟩ := h_step_12919 z hz
    obtain ⟨b, -, rfl⟩ := h_step_12919 z' hz'
    rw [hfinj a b h]
  have h_step_36164 : ∀ z ∈ Z, z ∉ h_step_51344.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_step_12919 z hz
    rw [h_step_23900, hcf]
    exact of_zmod_prime_lem_10 hs₁ (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h_step_13302) ha
  have h_step_20845 : ∀ z ∈ Z, z ∉ h_step_20095.lattice := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := h_step_12919 z hz
    rw [h_step_42910, hcf]
    exact of_zmod_prime_lem_10 hs₂ (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h_step_13302) ha
  have hZc : 12 * ((s₁.image (c⁻¹ * ·)).card + (s₂.image (c⁻¹ * ·)).card + 1) < Z.card := by
    have h := hsize
    rw [h_step_37199, hcard, hcard]
    generalize p ^ 2 = P at h ⊢
    omega
  have h_step_13671 : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : weierstrassComplexDef_19 k h_step_51344 z ∈ K)
      (h₂ : weierstrassComplexDef_19 k h_step_20095 z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro k z hz h₁ h₂
    obtain ⟨a, ha, rfl⟩ := h_step_12919 z hz
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι (ξ 0 k a - ξ 1 k a), hK _⟩ := by
      apply Subtype.ext
      show weierstrassComplexDef_19 k h_step_51344 (f a) - weierstrassComplexDef_19 k h_step_20095 (f a) = ι (ξ 0 k a - ξ 1 k a)
      rw [eq_of_complex_lem_766 k hc h_step_23900, eq_of_complex_lem_766 k hc h_step_42910, hcf, ← h_step_37497, ← h_step_48828, map_sub]
    rw [e]
    exact aux_lt_lem_1061 aux_sym_9549 (hcong k a ha)
  obtain ⟨k, _, a, c', d, e, l, he, hl, h_step_10441, aux_sym_8526, ha, hcd, h_step_52772⟩ :=
    complex_iff_of_weierstrass_valuation_lem M K v aux_sym_3543 h_step_38136 h_step_16841 h_step_13045 hv₂ aux_sym_8314 hΔ hm0 hvm h_step_12115 h_step_40669 h_step_35079
      (by rw [hcard, h_step_11530]; exact ⟨p * (s₂.card + 1), by ring⟩)
      (by rw [hcard, h_step_11530]; exact ⟨p * (s₁.card + 1), by ring⟩) Z h_step_24546 h_step_36164 h_step_20845 h_step_38057 hZc h_step_13671
  have heq := eq_of_complex_finset_lem_5 h_step_40669 h_step_35079 he hl h_step_10441 aux_sym_8526 ha hcd h_step_52772
  have h₁ : ∀ z, z ∈ Λ₁.lattice ↔ c⁻¹ * z ∈ h_step_51344.lattice := fun z ↦ by
    rw [h_step_23900, mul_inv_cancel_left₀ hc]
  have h₂ : ∀ z, z ∈ Λ₂.lattice ↔ c⁻¹ * z ∈ h_step_20095.lattice := fun z ↦ by
    rw [h_step_42910, mul_inv_cancel_left₀ hc]
  ext z
  rw [h₁, h₂, heq]

end AuxNs3019.AuxNs273
