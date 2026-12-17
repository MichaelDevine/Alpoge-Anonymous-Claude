module
public import Proofs.Weierstrass.WeierstrassComplexDerivEq2
public import Proofs.Complex.ComplexFinsetSum
public import Proofs.Finset.FinsetMod25
public import Proofs.Norm.LinIndepComplexNormEqZero
public import Proofs.Norm.ComplexNormLe3
public import Proofs.Matrix.MatrixZmodPrimeEq12
public import Proofs.Matrix.MatrixZmodPrimeEq11
public import Proofs.IntermediateField.IntermediateFieldMatrixZmodNeZero
public import Proofs.Weierstrass.WeierstrassMvpolyFinrank2
public import Proofs.General.AuxLemmas1072
public import Proofs.General.LogLe17
public import Proofs.General.Log10

@[expose] public section

namespace AuxNs3019.AuxNs6114

open aux_sym_4157 Real Module Matrix Complex AuxNs2389 AuxNs2389.AuxNs6815
  AuxNs2389.AuxNs5985 AuxNs2389.AuxNs5335 AuxNs2389.AuxNs4609
  AuxNs2389.AuxNs2629 AuxNs2389.AuxNs1606
  AuxNs2389.AuxNs6357 AuxNs2389.AuxNs5720

private theorem aux_lem_19639 (h_step_28819 : AuxNs6815) (h_step_1523 : complexFinsetSumDef_7)
    (h_step_19887 : auxDef_1817) (h_step_6052 : AuxNs5985) (aux_sym_7774 : AuxNs5335)
    (h_step_46825 : AuxNs4609) (h_step_31475 : AuxNs2629) (hAlg : AuxNs1606)
    (h_step_20409 : AuxNs6357) (h_step_44460 : numberFieldDef_232) (h_step_1583 : AuxNs5720)
    (h_step_46287 : expLogDef_11) (h_step_9028 : weierstrassNormExpDef) (h_step_30120 : weierstrassIntermediateFieldNumberFieldDef_3) :
    intermediateFieldNumberFieldFinrankDef_12 := by
  intro p _ L _ j Λ ν h_step_23599 hν h_step_43967 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := aux_sym_226 (finrank ℚ L) (ht j) p with hl
  have hh := h_step_44460 L j
  obtain ⟨hp3, aux_sym_7560⟩ := h_step_1583 p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨h_step_20693, ν₁, α, β, aux_sym_6395, hmax, aux_sym_8036, h_step_28621⟩ := h_step_46825 p ν hν
  rw [← h_step_28621] at h_step_43967
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := h_step_6052 Λ p h_step_20693 ν₁ α β hpp aux_sym_6395
  obtain ⟨hτ, hω, -⟩ := h_step_30120 p L j Λ _ l hp3 h_step_23599 h_step_43967 rfl
  have h_step_53001 : h_step_20693 ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at aux_sym_6395
    simp at aux_sym_6395
  obtain ⟨hN1, hN2⟩ := aux_sym_7774 Λ l (max h_step_20693.natAbs ν₁.natAbs) h_step_20693 ν₁ h_step_23599 aux_sym_7560 hτ (le_max_left _ _)
    (le_max_right _ _) h_step_53001
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := h_step_19887 h_step_28819 h_step_1523 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have aux_sym_8919 := h_step_31475 Λ p h_step_20693 ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(h_step_20693 : ZMod p), ν₁] ![(α : ZMod 2), β] aux_sym_8036 h_step_43967
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : aux_sym_335) : ℂ) := by
    rw [hcos, hγ, ← aux_sym_8919, h1, h2]
  obtain ⟨h_step_10306, h_step_41736⟩ := h_step_9028 Λ'
  have h_step_29846 : γ ≠ 0 := by
    rintro rfl
    apply h_step_10306
    rw [hsum]
    simp
  have aux_sym_8976 := h_step_20409 h_step_30120 p L j Λ _ _ γ hp3 h_step_23599 h_step_43967 hγ h_step_29846
  have h_step_2164 : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max h_step_20693.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine h_step_46287 p (finrank ℚ L) (max h_step_20693.natAbs ν₁.natAbs) (ht j) ‖((γ : aux_sym_335) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(h_step_20693 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr h_step_2164) (abs_nonneg _) ?_ hIm hN2 (by simpa using aux_sym_8976) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply h_step_29846
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (h_step_20693 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((h_step_20693 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact h_step_41736 hY

theorem aux_lem_2982 : auxDef_14066 := fun h_step_9028 h_step_30120 =>
  aux_lem_19639 aux_lem_12012 aux_lem_28571 aux_lem_6716
    aux_lem_27707 aux_lem_32117 aux_lem_6564 aux_lem_14614 aux_lem_8808
    aux_lem_16037 aux_lem_17387 aux_lem_6655 aux_lem_1542 h_step_9028 h_step_30120

end AuxNs3019.AuxNs6114
