module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace AuxNs2524

private def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

private lemma aux_le_lem_9770 (m : ℕ) (h : 5 ≤ m) : 20 ≤ auxDef_396 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma aux_le_lem_9824 : 20 ≤ auxDef_5059 := aux_le_lem_9770 (2 ^ 160) (by norm_num)

private lemma aux_eq_lem_8890 {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma eq_of_matrix_zmod_lem_20 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodComplexDef_8 ρ J (fun y => φ y * c) x = matrixZmodComplexDef_8 ρ J φ x * c := by
  simp only [matrixZmodComplexDef_8, aux_sym_9481, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end AuxNs2524

open AuxNs2524 in
theorem aux_lem_15723 : AuxNs2524 := by
  intro h_step_42683 h_step_8254 h_step_33596 h_step_37792 h_step_44621 h_step_36603 h_step_14043 h_step_31320 h_step_6972 h_step_47409 h_step_54171 h_step_32577 hMod hInt h_step_15261 h_step_47310
    h_step_50758 h_step_9866 h_step_54536 h_step_40129 F _ _ W p hΔ hp h_step_16030 aux_sym_8921 hN
  have : Fact p.Prime := ⟨hp⟩
  have h_step_41701 : 20 ≤ p := aux_le_lem_9824.trans h_step_16030
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, h_step_41184⟩ := aux_eq_lem_8890 hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : auxDef_9115 p n s k := by
    refine ⟨hn, h_step_41184, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := h_step_54171 n hn
  obtain ⟨ρ, hρ⟩ := h_step_32577 p (by omega)
  rcases h_step_42683 h_step_9866 h_step_54536 h_step_40129 h_step_47310 hMod F W p n s k κ ρ hΔ h_step_16030 aux_sym_8921 hN hType hκ hρ with
    h_step_41736 | ⟨ι, τ, μ, -, hμ, aux_sym_8036⟩
  · exact Or.inl h_step_41736
  right
  obtain ⟨J, L, _, _, _, h_step_39398, z, hcyc, aux_sym_5952, h_step_6623, hz⟩ :=
    h_step_8254 h_step_50758 F W p n s k κ ρ ι τ μ hΔ h_step_41701 hType hκ hρ hμ hN
  have h_step_40667 : weierstrassMatrixRingHomDef_3 W p s k κ ρ J z := by
    refine ⟨h_step_39398, τ, μ, ?_, hz⟩
    rw [h_step_6623, h_step_6623]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 J aux_sym_5952 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s τ) x = matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x * ModularForm.eta τ ^ s :=
      eq_of_matrix_zmod_lem_20 ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have aux_sym_7634 := h_step_33596 hInt (h_step_44621 hMod (h_step_36603 hMod))
  have aux_sym_10283 := h_step_37792 hMod h_step_15261 h_step_47310 (h_step_36603 hMod) h_step_14043 h_step_31320 h_step_6972 h_step_47409
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => aux_sym_7634 F W p n s k κ ρ J L z hΔ h_step_41701 hType hκ hρ hcyc h_step_40667 w x,
    fun σ => aux_sym_10283 F W p n s k κ ρ J L z hΔ h_step_16030 hType hκ hρ h_step_40667 σ x⟩

end aux_sym_5167.AuxNs105.aux_sym_66
