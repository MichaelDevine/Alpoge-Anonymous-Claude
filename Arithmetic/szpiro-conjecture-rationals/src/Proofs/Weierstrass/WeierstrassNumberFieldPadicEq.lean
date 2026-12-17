module
public import Proofs.Weierstrass.MeasureIntegralWeierstrass2

@[expose] public section

namespace AuxNs3019.AuxNs1978

open Polynomial IsDedekindDomain NumberField IsLocalRing
open WeierstrassCurve Rat.HeightOneSpectrum

local instance (v : HeightOneSpectrum (𝓞 ℚ)) : Fact (primesEquiv v : ℕ).Prime :=
  ⟨(primesEquiv v).2⟩

variable (v : HeightOneSpectrum (𝓞 ℚ))

private lemma aux_eq_lem_14030 {x : v.adicCompletion ℚ} (hx : x ∈ v.adicCompletionIntegers ℚ)
    (h0 : x ≠ 0) :
    ∃ (ε : v.adicCompletion ℚ) (k : ℕ), ε ∈ v.adicCompletionIntegers ℚ ∧
      ε⁻¹ ∈ v.adicCompletionIntegers ℚ ∧ x = ε * ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ k := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  have hy : e ⟨x, hx⟩ ≠ 0 := by
    intro h
    exact h0 (congrArg Subtype.val (e.injective (h.trans (map_zero e).symm)))
  refine ⟨(e.symm (PadicInt.unitCoeff hy) : v.adicCompletion ℚ), (e ⟨x, hx⟩).valuation,
    (e.symm _).2, ?_, ?_⟩
  · have h1 : e.symm (PadicInt.unitCoeff hy : ℤ_[primesEquiv v]) *
        e.symm (((PadicInt.unitCoeff hy)⁻¹ : Units ℤ_[primesEquiv v]) : ℤ_[primesEquiv v]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val h1)]
    exact (e.symm _).2
  · have h2 : (⟨x, hx⟩ : v.adicCompletionIntegers ℚ) = e.symm (PadicInt.unitCoeff hy) *
        ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ (e ⟨x, hx⟩).valuation := by
      apply e.injective
      rw [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
      exact PadicInt.unitCoeff_spec hy
    simpa using congrArg Subtype.val h2

private lemma aux_eq_lem_1802 {y : v.adicCompletion ℚ} (hy : y ∈ v.adicCompletionIntegers ℚ)
    (n : ℕ) : ∃ (m : ℕ) (z : v.adicCompletion ℚ), z ∈ v.adicCompletionIntegers ℚ ∧
      y - m = ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (e ⟨y, hy⟩))
  refine ⟨PadicInt.appr (e ⟨y, hy⟩) n, e.symm c, (e.symm c).2, ?_⟩
  have h : (⟨y, hy⟩ : v.adicCompletionIntegers ℚ) - (PadicInt.appr (e ⟨y, hy⟩) n : ℕ) =
      ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ n * e.symm c := by
    apply e.injective
    rw [map_sub, map_natCast, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact hc
  simpa using congrArg Subtype.val h

private lemma aux_lem_7624 {z : ℤ} {M : ℕ} {w : v.adicCompletion ℚ}
    (hw : w ∈ v.adicCompletionIntegers ℚ)
    (h : (z : v.adicCompletion ℚ) = ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ M * w) :
    ((primesEquiv v : ℕ) : ℤ) ^ M ∣ z := by
  obtain ⟨e⟩ : Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[primesEquiv v]) :=
    ⟨(adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv⟩
  have h' : (z : v.adicCompletionIntegers ℚ) =
      ((primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ^ M * ⟨w, hw⟩ :=
    Subtype.ext (by simpa using h)
  have h'' := congrArg e h'
  rw [map_intCast, map_mul, map_pow, map_natCast] at h''
  exact (PadicInt.pow_p_dvd_int_iff M z).1 ⟨_, h''⟩

private lemma aux_ne_zero_lem_18 : ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
  exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero)

private lemma aux_lem_14989 (x : v.adicCompletion ℚ) (n : ℕ) :
    ∃ (a : ℤ) (N : ℕ) (z : v.adicCompletion ℚ), z ∈ v.adicCompletionIntegers ℚ ∧
      algebraMap ℚ (v.adicCompletion ℚ) (a * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ N) - x =
        ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z := by
  have hp := aux_ne_zero_lem_18 v
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ N * x ∈
      v.adicCompletionIntegers ℚ := by
    rcases (v.adicCompletionIntegers ℚ).mem_or_inv_mem x with h | h
    · exact ⟨0, by simpa using h⟩
    · by_cases h0 : x = 0
      · exact ⟨0, by simp [h0]⟩
      obtain ⟨ε, k, -, hε', hk⟩ := aux_eq_lem_14030 v h (inv_ne_zero h0)
      have hε0 : ε ≠ 0 := by
        rintro rfl
        exact inv_ne_zero h0 (by simpa using hk)
      refine ⟨k, ?_⟩
      rw [← inv_inv x, hk, mul_inv, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero k hp), mul_one]
      exact hε'
  obtain ⟨m, z, hz, h_step_51707⟩ := aux_eq_lem_1802 v hN (N + n)
  refine ⟨m, N, -z, neg_mem hz, ?_⟩
  have hq : ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ N *
      (((primesEquiv v : ℕ) : v.adicCompletion ℚ)⁻¹) ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  simp only [map_mul, map_pow, map_inv₀, map_natCast, Int.cast_natCast]
  linear_combination (-(((primesEquiv v : ℕ) : v.adicCompletion ℚ)⁻¹) ^ N) * h_step_51707 +
    (x - ((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ n * z) * hq

private lemma eq_of_subring_lem_3 {p : ℕ} {q : ℚ}
    (hq : q ∈ Subring.closure {((p : ℚ))⁻¹}) : ∃ (M : ℕ) (z : ℤ), q * (p : ℚ) ^ M = z := by
  induction hq using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    by_cases hp : (p : ℚ) = 0
    · exact ⟨0, 0, by simp [hp]⟩
    · exact ⟨1, 1, by field_simp; simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, a, ha⟩ := hx
    obtain ⟨N, b, hb⟩ := hy
    refine ⟨M + N, a * (p : ℤ) ^ N + b * (p : ℤ) ^ M, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination ((p : ℚ) ^ N) * ha + ((p : ℚ) ^ M) * hb
  | neg x _ hx =>
    obtain ⟨M, a, ha⟩ := hx
    exact ⟨M, -a, by push_cast; linear_combination -ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨M, a, ha⟩ := hx
    obtain ⟨N, b, hb⟩ := hy
    refine ⟨M + N, a * b, ?_⟩
    push_cast
    rw [pow_add]
    linear_combination (y * (p : ℚ) ^ N) * ha + (a : ℚ) * hb

private lemma eq_of_alg_hom_subring_lem {q : ℚ} (hq : q ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹})
    (hR : algebraMap ℚ (v.adicCompletion ℚ) q ∈ v.adicCompletionIntegers ℚ) : ∃ z : ℤ, q = z := by
  obtain ⟨M, z, hz⟩ := eq_of_subring_lem_3 hq
  have hp : ((primesEquiv v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero
  obtain ⟨c, rfl⟩ := aux_lem_7624 v hR (z := z) (M := M) (by
    rw [← map_intCast (algebraMap ℚ (v.adicCompletion ℚ)), ← hz, map_mul, map_pow, map_natCast,
      mul_comm])
  refine ⟨c, mul_right_cancel₀ (pow_ne_zero M hp) ?_⟩
  push_cast at hz
  rw [hz]
  ring

private lemma weierstrass_eq_of_subring_lem {W' : WeierstrassCurve ℚ}
    (hS : W'.a₁ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₂ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₃ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₄ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} ∧
      W'.a₆ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹})
    (W₂ : WeierstrassCurve (v.adicCompletionIntegers ℚ))
    (h : W'.baseChange (v.adicCompletion ℚ) = W₂.baseChange (v.adicCompletion ℚ)) :
    ∃ W'' : WeierstrassCurve ℤ, W''.baseChange ℚ = W' := by
  have key : ∀ q ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹},
      ∀ w : v.adicCompletionIntegers ℚ, algebraMap ℚ (v.adicCompletion ℚ) q = w →
        ∃ z : ℤ, q = z := fun q hq w hw => eq_of_alg_hom_subring_lem v hq (hw ▸ w.2)
  obtain ⟨z₁, h₁⟩ := key _ hS.1 W₂.a₁ (congrArg a₁ h)
  obtain ⟨z₂, h₂⟩ := key _ hS.2.1 W₂.a₂ (congrArg a₂ h)
  obtain ⟨z₃, h₃⟩ := key _ hS.2.2.1 W₂.a₃ (congrArg a₃ h)
  obtain ⟨h_step_5260, h₄⟩ := key _ hS.2.2.2.1 W₂.a₄ (congrArg a₄ h)
  obtain ⟨h_step_11454, h₆⟩ := key _ hS.2.2.2.2 W₂.a₆ (congrArg a₆ h)
  refine ⟨⟨z₁, z₂, z₃, h_step_5260, h_step_11454⟩, ?_⟩
  ext <;> simp [baseChange, h₁, h₂, h₃, h₄, h₆]

variable {v}

private lemma mem_of_weierstrass_lem {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W)
    (C : VariableChange (v.adicCompletion ℚ))
    (hC : IsIntegral (v.adicCompletionIntegers ℚ)
      (C • (W.baseChange ℚ).baseChange (v.adicCompletion ℚ))) :
    ((C.u⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
  by_contra hu
  have hp := aux_ne_zero_lem_18 v
  have hpQ : ((primesEquiv v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primesEquiv v).2.ne_zero
  have hu' : (C.u : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
    rcases (v.adicCompletionIntegers ℚ).mem_or_inv_mem (C.u : v.adicCompletion ℚ) with h | h
    · exact h
    · exact absurd (by simpa [Units.val_inv_eq_inv_val] using h) hu
  obtain ⟨ε, k, hε, hε', h_step_12282⟩ := aux_eq_lem_14030 v hu' C.u.ne_zero
  have hε0 : ε ≠ 0 := by
    rintro rfl
    exact C.u.ne_zero (by simp [h_step_12282])
  have h_step_13664 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0
  have hk : k ≠ 0 := by
    rintro rfl
    apply hu
    rw [Units.val_inv_eq_inv_val, h_step_12282, pow_zero, mul_one]
    exact hε'
  obtain ⟨W₁, hW₁⟩ := hC.integral
  obtain ⟨aux_sym_3459, aux_sym_7106, wr, hwr, hr⟩ := aux_lem_14989 v C.r (2 * k)
  obtain ⟨aux_sym_9445, aux_sym_8837, ws, hws, hs⟩ := aux_lem_14989 v C.s k
  obtain ⟨aux_sym_9820, aux_sym_4937, wt, hwt, ht⟩ := aux_lem_14989 v (C.t + wr * ε⁻¹ ^ 2 * C.s * C.u ^ 2) (3 * k)
  let h_step_28307 : (v.adicCompletionIntegers ℚ)ˣ :=
    ⟨⟨ε⁻¹, hε'⟩, ⟨ε, hε⟩, Subtype.ext (inv_mul_cancel₀ hε0), Subtype.ext h_step_13664⟩
  let E : VariableChange (v.adicCompletionIntegers ℚ) :=
    ⟨h_step_28307, ⟨wr * ε⁻¹ ^ 2, mul_mem hwr (pow_mem hε' 2)⟩, ⟨ws * ε⁻¹, mul_mem hws hε'⟩,
      ⟨wt * ε⁻¹ ^ 3, mul_mem hwt (pow_mem hε' 3)⟩⟩
  let C' : VariableChange ℚ :=
    ⟨Units.mk0 (((primesEquiv v : ℕ) : ℚ) ^ k) (pow_ne_zero k hpQ),
      aux_sym_3459 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_7106, aux_sym_9445 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_8837,
      aux_sym_9820 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_4937⟩
  have hCE : C'.baseChange (v.adicCompletion ℚ) = E.baseChange (v.adicCompletion ℚ) * C := by
    refine VariableChange.ext (Units.ext ?_) ?_ ?_ ?_
    · show algebraMap ℚ (v.adicCompletion ℚ) (((primesEquiv v : ℕ) : ℚ) ^ k) = ε⁻¹ * (C.u : _)
      rw [map_pow, map_natCast, h_step_12282, ← mul_assoc, inv_mul_cancel₀ hε0, one_mul]
    · show algebraMap ℚ (v.adicCompletion ℚ) (aux_sym_3459 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_7106) =
        wr * ε⁻¹ ^ 2 * (C.u : v.adicCompletion ℚ) ^ 2 + C.r
      rw [h_step_12282]
      linear_combination hr + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ (2 * k) * wr *
        (ε * ε⁻¹ + 1)) * h_step_13664
    · show algebraMap ℚ (v.adicCompletion ℚ) (aux_sym_9445 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_8837) =
        (C.u : v.adicCompletion ℚ) * (ws * ε⁻¹) + C.s
      rw [h_step_12282]
      linear_combination hs + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ k * ws) * h_step_13664
    · show algebraMap ℚ (v.adicCompletion ℚ) (aux_sym_9820 * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ aux_sym_4937) =
        wt * ε⁻¹ ^ 3 * (C.u : v.adicCompletion ℚ) ^ 3 +
          wr * ε⁻¹ ^ 2 * C.s * (C.u : v.adicCompletion ℚ) ^ 2 + C.t
      rw [h_step_12282] at ht ⊢
      linear_combination ht + (-((primesEquiv v : ℕ) : v.adicCompletion ℚ) ^ (3 * k) * wt *
        (1 + ε * ε⁻¹ + (ε * ε⁻¹) ^ 2)) * h_step_13664
  have h_step_6774 : (C' • W.baseChange ℚ).baseChange (v.adicCompletion ℚ) =
      (E • W₁).baseChange (v.adicCompletion ℚ) :=
    calc (C' • W.baseChange ℚ).baseChange (v.adicCompletion ℚ)
        = C'.baseChange (v.adicCompletion ℚ) •
            (W.baseChange ℚ).baseChange (v.adicCompletion ℚ) :=
          (map_variableChange _ _ _).symm
      _ = E.baseChange (v.adicCompletion ℚ) • W₁.baseChange (v.adicCompletion ℚ) := by
          rw [hCE, mul_smul, hW₁]
      _ = (E • W₁).baseChange (v.adicCompletion ℚ) := map_variableChange _ _ _
  have hpS : ((primesEquiv v : ℕ) : ℚ)⁻¹ ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    Subring.subset_closure rfl
  have h_step_32101 : ∀ (z : ℤ) (N : ℕ), (z : ℚ) * (((primesEquiv v : ℕ) : ℚ)⁻¹) ^ N ∈
      Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    fun z N => mul_mem (intCast_mem _ z) (pow_mem hpS N)
  have h_step_35209 : ((C'.u⁻¹ : ℚˣ) : ℚ) ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} := by
    show (((primesEquiv v : ℕ) : ℚ) ^ k)⁻¹ ∈ _
    rw [← inv_pow]
    exact pow_mem hpS k
  have h_step_53232 : ∀ z : ℤ, algebraMap ℤ ℚ z ∈ Subring.closure {((primesEquiv v : ℕ) : ℚ)⁻¹} :=
    fun z => by rw [eq_intCast]; exact intCast_mem _ z
  have h₁ := h_step_53232 W.a₁
  have h₂ := h_step_53232 W.a₂
  have h₃ := h_step_53232 W.a₃
  have h₄ := h_step_53232 W.a₄
  have h₆ := h_step_53232 W.a₆
  have hr' := h_step_32101 aux_sym_3459 aux_sym_7106
  have hs' := h_step_32101 aux_sym_9445 aux_sym_8837
  have ht' := h_step_32101 aux_sym_9820 aux_sym_4937
  obtain ⟨W'', h_step_36139⟩ := weierstrass_eq_of_subring_lem v (W' := C' • W.baseChange ℚ) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆] <;>
    repeat' first
      | exact h_step_35209 | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₆ | exact hr' | exact hs'
      | exact ht' | exact ofNat_mem _ _ | exact one_mem _
      | apply mul_mem | apply add_mem | apply sub_mem | apply pow_mem) (E • W₁)
    h_step_6774
  have hle := hW C' W'' h_step_36139
  have h_step_33178 : ((W''.Δ * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) : ℤ) : ℚ) = W.Δ := by
    have h := congrArg WeierstrassCurve.Δ h_step_36139
    have e1 : (W''.baseChange ℚ).Δ = algebraMap ℤ ℚ W''.Δ := map_Δ _ _
    have e2 : (W.baseChange ℚ).Δ = algebraMap ℤ ℚ W.Δ := map_Δ _ _
    have aux_sym_7858 : ((C'.u⁻¹ : ℚˣ) : ℚ) = (((primesEquiv v : ℕ) : ℚ) ^ k)⁻¹ := rfl
    rw [variableChange_Δ, e1, e2, aux_sym_7858, eq_intCast, eq_intCast] at h
    push_cast
    rw [h]
    field_simp
    ring
  have h_step_4034 : W''.Δ * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) = W.Δ := by exact_mod_cast h_step_33178
  have h0 : W''.Δ ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h_step_4034
    exact hΔ h_step_4034.symm
  have hp2 : (2 : ℤ) ≤ ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) := by
    have h2 : (2 : ℤ) ≤ ((primesEquiv v : ℕ) : ℤ) := by exact_mod_cast (primesEquiv v).2.two_le
    exact h2.trans (le_self_pow₀ (by omega) (by omega))
  have habs : |W.Δ| = |W''.Δ| * ((primesEquiv v : ℕ) : ℤ) ^ (12 * k) := by
    rw [← h_step_4034, abs_mul, abs_of_nonneg (a := ((primesEquiv v : ℕ) : ℤ) ^ (12 * k)) (by positivity)]
  have hpos : 0 < |W''.Δ| := abs_pos.2 h0
  nlinarith

theorem weierstrass_lem_4 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimalInternal W) (v : HeightOneSpectrum (𝓞 ℚ)) :
    WeierstrassCurve.IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
  have hint : IsIntegral (v.adicCompletionIntegers ℚ)
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := by
    refine ⟨⟨W.map (Int.castRingHom _), ?_⟩⟩
    ext <;> simp [baseChange]
  refine ⟨⟨by simpa using hint, fun C hC _ => ?_⟩⟩
  have hu := mem_of_weierstrass_lem hΔ hW C hC
  have : IsIntegral (v.adicCompletionIntegers ℚ)
      (C • (W.baseChange ℚ).baseChange (v.adicCompletion ℚ)) := hC
  rw [← Subtype.coe_le_coe]
  dsimp only
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
    variableChange_Δ, map_mul, map_pow]
  refine mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ?_)
  have h : ((C.u⁻¹ : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) =
      algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ) ⟨_, hu⟩ := rfl
  rw [h]
  exact HeightOneSpectrum.valuation_le_one _ _

end AuxNs3019.AuxNs1978
