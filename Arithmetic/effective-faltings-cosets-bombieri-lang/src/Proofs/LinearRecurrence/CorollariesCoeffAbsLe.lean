module
public import Proofs.CombinatoricsGraph.CorollariesCoeffAbsLe
public import Proofs.CoreArithmetic.CorollariesCoeffNatDegPart2
public import Proofs.LinearRecurrence.CorollariesDerivEqSeparable

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma coeff_abs_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs144 P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, h_step_hyp_57614⟩ := h.2 i
    have h_ideal_mem_hyp_54 : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast h_ideal_mem_hyp_54.trans h_step_hyp_57614.symm
    rw [this]
    exact hz

def IsLinearRecurrenceLePred (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem linear_recurrence_le_lem_42 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    IsLinearRecurrenceLePred e H ≤ IsLinearRecurrenceLePred e' H' := by
  unfold IsLinearRecurrenceLePred
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem linear_recurrence_eq_lem_834 : Primrec₂ IsLinearRecurrenceLePred := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have matrix_linear_le_lem_250 := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have h_step_hyp_62998 : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (matrix_linear_le_lem_250.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp h_step_hyp_62998 (deriv_coeff_nat_deg_le_lem_6.comp (matrix_linear_le_lem_250.comp h_step_hyp_62998 (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.const 2) hee) (matrix_linear_le_lem_250.comp hee (Primrec.const 1))
  exact matrix_linear_le_lem_250.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem poly_deriv_separable_exists_lem {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (polynomialRingsDef_1086 : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : AbelianHeightsNs144 p e H)
    (hgs : AbelianHeightsNs144 g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      AbelianHeightsNs144 (Polynomial.C (κ : ℚ) * g) e (IsLinearRecurrenceLePred e H) ∧
      AbelianHeightsNs144 G (e * e) (IsLinearRecurrenceLePred e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := linear_recurrence_eq_lem_236 p g hp1 hg polynomialRingsDef_1086
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := coeff_abs_le_lem_42 (hgs.comp hps)
  obtain ⟨d, hd, -, h_le_hyp_11054⟩ := coeff_abs_le_lem_42 hps.mvpoly_poly_deriv_mem_lem
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have h_step_hyp_52656 : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have h_le_hyp_5262 : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr core_arithmetic_exists_lem_828)
  have h_log_hyp_244 : (κ : ℚ) ≠ 0 := by exact_mod_cast h_le_hyp_5262.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← h_step_hyp_52656]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have h_deriv_eq_hyp_16 : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have h_step_hyp_47688 : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [h_deriv_eq_hyp_16, hG₀]
    ring
  have h_le_hyp_3310 : κ ≤ e * H := by
    have coeff_ne_zero_of_val_lem : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr core_arithmetic_exists_lem_828
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) coeff_ne_zero_of_val_lem
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h_le_hyp_11054 _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, h_le_hyp_5262, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, h_deriv_eq_hyp_16]
  · rw [h_step_hyp_47688]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit h_log_hyp_244)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [h_step_hyp_47688]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [h_step_hyp_47688]
    exact dvd_mul_left _ _
  · have hC := hgs.nat_deg_eq_lem (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold IsLinearRecurrenceLePred
    exact (Nat.mul_le_mul_right H h_le_hyp_3310).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) core_arithmetic_eq_zero_lem_46).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (coeff_abs_le_of_nat_deg_lem_12 core_arithmetic_eq_zero_lem_46 (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold IsLinearRecurrenceLePred
    exact_mod_cast Nat.le_add_left _ _

end Corollaries
