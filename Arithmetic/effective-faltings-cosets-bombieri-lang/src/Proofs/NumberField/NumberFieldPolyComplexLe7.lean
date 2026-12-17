module
public import Proofs.Polynomial.PolyComplexNormLe9
public import Proofs.NumberField.NumberFieldPolyFinsetIff
public import Proofs.NumberField.NumberFieldPolyAlgHomEq6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private lemma poly_coeff_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AuxNs1823 P e H) :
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
  · obtain ⟨z, hz, h_step_50983⟩ := h.2 i
    have h_step_42409 : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast h_step_42409.trans h_step_50983.symm
    rw [this]
    exact hz

def auxDef_809 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem aux_le_lem_4013 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    auxDef_809 e H ≤ auxDef_809 e' H' := by
  unfold auxDef_809
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem computable_lem_734 : Primrec₂ auxDef_809 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have aux_sym_1264 := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have h_step_55784 : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (aux_sym_1264.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp h_step_55784 (aux_sym_5406.comp (aux_sym_1264.comp h_step_55784 (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (aux_sym_5406.comp (Primrec.const 2) hee) (aux_sym_1264.comp hee (Primrec.const 1))
  exact aux_sym_1264.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem poly_lt_of_complex_aeval_lem {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (aux_sym_9539 : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : AuxNs1823 p e H)
    (hgs : AuxNs1823 g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      AuxNs1823 (Polynomial.C (κ : ℚ) * g) e (auxDef_809 e H) ∧
      AuxNs1823 G (e * e) (auxDef_809 e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := aux_lem_7475 p g hp1 hg aux_sym_9539
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := poly_coeff_le_lem_42 (hgs.comp hps)
  obtain ⟨d, hd, -, h_step_39596⟩ := poly_coeff_le_lem_42 hps.aux_lem_224
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have h_step_46623 : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have h_step_18868 : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr aux_sym_6653)
  have h_step_25404 : (κ : ℚ) ≠ 0 := by exact_mod_cast h_step_18868.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← h_step_46623]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have h_step_25590 : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have h_step_42182 : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [h_step_25590, hG₀]
    ring
  have h_step_12081 : κ ≤ e * H := by
    have aux_sym_8036 : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr aux_sym_6653
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) aux_sym_8036
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h_step_39596 _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, h_step_18868, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, h_step_25590]
  · rw [h_step_42182]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit h_step_25404)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [h_step_42182]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [h_step_42182]
    exact dvd_mul_left _ _
  · have hC := hgs.aux_lem_207 (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold auxDef_809
    exact (Nat.mul_le_mul_right H h_step_12081).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) aux_sym_706).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (coeff_le_of_poly_lem_40 aux_sym_706 (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold auxDef_809
    exact_mod_cast Nat.le_add_left _ _

end AuxNs3019
