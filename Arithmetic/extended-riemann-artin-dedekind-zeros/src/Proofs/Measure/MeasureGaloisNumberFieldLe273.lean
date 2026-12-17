module

public import Proofs.Measure.MeasureGaloisNumberFieldLe110
public import Proofs.Measure.MeasureGaloisNumberField62
public import Proofs.Measure.MeasureGaloisNumberFieldExists11
public import Proofs.Measure.MeasureGaloisNumberField237
public import Proofs.Measure.MeasureGaloisNumberFieldMem3
public import Proofs.Finset.NnrealFinsetCard19

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7120 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 (AuxNs2213.aux_sym_5034 F ⊞₂ F.finsetDef_305)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (F.finsetDef_305)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs1851.flat hH
  obtain ⟨c₂, h₂⟩ := AuxNs1851.small hH
  obtain ⟨c₃, h₃⟩ := AuxNs1851.aux_sym_6434 hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.AuxNs149 (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.AuxNs149 c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.AuxNs149 c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, h_step_11735, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have h_step_37854 : E.A ≠ 0 := by
    have hβ := E.g.fld_2271
    have aux_sym_5944 : (0 : ℝ) < E.Z := by linarith [E.aux_sym_5516]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ aux_sym_5944)).ne'
  have hR' : ∀ i, AuxNs1851.auxDef_8770 F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [AuxNs1851.auxDef_8770, dif_neg hi]
      exact h_step_11735.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, aux_sym_4518 (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using h_step_11735.zero
    | succ n ih =>
      rw [aux_sym_4366.finset_eq_lem_73 h_step_11735 (fun i _ => hu i)]
      exact h_step_11735.box _ ih _ (hu n)
  have aux_sym_3877 : ∀ j, AuxNs1851.aux_sym_4070 F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.finsetDef_305 ∈ 𝒦 := h_step_11735.smul _ _ hτ
  have h_step_45794 : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := aux_sym_4366.aux_eq_lem_11881 h_step_11735 hx hy h_step_11735.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, AuxNs1851.aux_sym_4070 F j = AuxNs1851.auxDef_8770 F j ⊞₂ AuxNs1851.aux_sym_4070 F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold AuxNs1851.aux_sym_4070
    rw [hn, hn', aux_sym_4366.finset_eq_lem_29 h_step_11735 (fun i _ => hR' _), zero_add]
    congr 1
    apply aux_sym_4366.aux_eq_lem_11186
    intro i _
    congr 1
    omega
  have h_step_25315 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.fld_2145
  have key : E.S.b F.B (E.S.aux_sym_344 (E.A • (AuxNs1851.aux_sym_4070 F 0 ⊞₂ (E.A)⁻¹ • F.finsetDef_305))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.aux_sym_344 (E.A • (AuxNs1851.aux_sym_4070 F F.S.r ⊞₂ (E.A)⁻¹ • F.finsetDef_305))) :=
    AuxNs1851.le_of_nnreal_lem_25 E.indep F.B hB F.S.r (AuxNs1851.auxDef_8770 F) (AuxNs1851.auxDef_8770 F) (AuxNs1851.wt F)
      (fun j => E.S.aux_sym_344 (E.A • (AuxNs1851.aux_sym_4070 F j ⊞₂ (E.A)⁻¹ • F.finsetDef_305)))
      (fun j hj => AuxNs1851.aux_sym_5172 E F j hj) hw hap
      (fun j hj => by
        show E.S.aux_sym_344 (E.A • (AuxNs1851.aux_sym_4070 F j ⊞₂ (E.A)⁻¹ • F.finsetDef_305)) =
          E.S.aux_sym_344 (E.A • (AuxNs1851.auxDef_8770 F j ⊞₂ (AuxNs1851.aux_sym_4070 F (j + 1) ⊞₂ (E.A)⁻¹ • F.finsetDef_305)))
        rw [hsplit j hj, h_step_45794 _ _ _ (hR' j) (aux_sym_3877 _) ht])
      (fun j _ => rfl)
  have err := AuxNs1851.aux_le_lem_7069 k E hk F.S.r h_step_25315
  have hlast : E.A • (AuxNs1851.aux_sym_4070 F F.S.r ⊞₂ (E.A)⁻¹ • F.finsetDef_305) = F.finsetDef_305 := by
    simp [AuxNs1851.aux_sym_4070, smul_smul, mul_inv_cancel₀ h_step_37854]
  have h_step_35130 : E.A • (AuxNs1851.aux_sym_4070 F 0 ⊞₂ (E.A)⁻¹ • F.finsetDef_305) = AuxNs2213.aux_sym_5034 F ⊞₂ F.finsetDef_305 := by
    rw [aux_sym_7451, smul_smul, mul_inv_cancel₀ h_step_37854, one_smul]
    congr 1
    unfold AuxNs2213.aux_sym_5034 AuxNs3964.finsetDef_88 AuxNs1851.aux_sym_4070
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [aux_sym_4366.finset_eq_lem_106 h_step_11735 (fun i _ => hR' i)]
    apply aux_sym_4366.aux_eq_lem_11186
    intro i _
    rw [AuxNs1851.auxDef_8770, dif_pos i.isLt]
  rw [hlast, h_step_35130] at key
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213

end
