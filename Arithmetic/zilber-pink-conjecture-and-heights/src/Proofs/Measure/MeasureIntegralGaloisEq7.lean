module
public import Proofs.Measure.MeasureGaloisNumberField360
import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem integral_eq_of_nnreal_lem_7 {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, m ≠ 0 → a m = 0) {n : ℕ} (hn : 1 ≤ n) :
    integralNnrealFinsetDef_3 n a = ∫ μ in Set.Ioi (0 : ℝ), (a 0 μ : ℝ) / μ := by
  unfold integralNnrealFinsetDef_3
  refine Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd (Finset.mem_range.2 (by omega)) h)
  simp [ha m hm]

private theorem aux_eq_lem_13933 (g : aux_sym_6503) (iA : ℕ) (Q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    integralNnrealFinsetDef_3 n (nnrealDef_131 g iA Q) = integralNnrealFinsetDef_3 1 (nnrealDef_131 g iA Q) := by
  have ha : ∀ m, m ≠ 0 → nnrealDef_131 g iA Q m = 0 := fun m hm => by
    funext μ
    simp [nnrealDef_131, aux_sym_6503.nnrealFinsetIndicatorDef_9, hm]
  rw [integral_eq_of_nnreal_lem_7 ha hn, integral_eq_of_nnreal_lem_7 ha le_rfl]

private theorem aux_lem_31291 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z)
    {j k : σ} (hjk : j ≠ k) : Indep (Z j) (Z k) := by
  obtain ⟨g, I, hd, h_step_32633⟩ := h.aux_lem_24768
  have h' := (of_finset_lem_76 (h_step_32633 j) (h_step_32633 k) (hd hjk)).aux_decl_574 g⁻¹
  have e : ∀ {Θ : Type} (Y : aux_sym_1797 → Θ), aux_decl_574 g⁻¹ (aux_decl_574 g Y) = Y := fun Y => by
    simpa using aux_sym_1069.aux_eq_lem_2021 g⁻¹ Y
  rwa [e, e] at h'

theorem le_of_alg_hom_lem_92 {w : AuxNs1686 L} {c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.aux_sym_7570 N) (aux_sym_899 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (N α)) (hL : AuxNs2909 (fun o α => aux_sym_899 α o)) (α : κ) :
    integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) - (sc.T ^ 5)⁻¹ ≤ aux_sym_6129 (K.U.aux_sym_10815 N hN aux_sym_899) (aux_sym_9505 w.W (aux_sym_899 α)) := by
  classical
  haveI : w.W.IsDense := Ext.aux_lem_6289 _
  obtain ⟨Λ, aux_sym_2202, -⟩ := K.good κ N id Function.injective_id hN
  have h_step_32494 : K.U.aux_sym_10815 N hN aux_sym_899 = Λ.aux_sym_283 aux_sym_899 := (aux_sym_2202 aux_sym_899 hL).symm
  have hU := aux_iff_lem_1763.1 hL
  have hsum : ∑ γ, aux_sym_6129 (aux_sym_9505 w.W (aux_sym_899 α)) (Λ.part γ (aux_sym_899 γ)) ≤ aux_sym_6129 (K.U.aux_sym_10815 N hN aux_sym_899) (aux_sym_9505 w.W (aux_sym_899 α)) := by
    rw [h_step_32494, aux_sym_876]
    exact aux_sym_4249.aux_sym_1256.sum_lem_175 _ _ _
  have aux_sym_6647 : ∀ γ, γ ≠ α → aux_sym_6129 (aux_sym_9505 w.W (aux_sym_899 α)) (Λ.part γ (aux_sym_899 γ)) = 0 := by
    intro γ hγ
    rw [aux_sym_876]
    exact (aux_eq_zero_lem_205 (aux_lem_31291 hU.2 hγ) (Λ.fix γ (aux_sym_899 γ) (hU.1 γ))).2
  rw [Finset.sum_eq_single α (fun γ _ h => aux_sym_6647 γ h) (by simp)] at hsum
  have hα := Λ.fld_2005 α (aux_sym_899 α) (hU.1 α)
  have he : Function.extend id (fun β => nnrealDef_131 g (K.iA β) (aux_sym_11017 p)) 0 α = nnrealDef_131 g (K.iA α) (aux_sym_11017 p) :=
    Function.injective_id.extend_apply _ _ α
  have hm : AuxNs1686.algHomNnrealSumDef sc (AuxNs1686.algHomNnrealDef_2 id σ fun β => nnrealDef_131 g (K.iA β) (aux_sym_11017 p)) α =
      integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) := by
    unfold AuxNs1686.algHomNnrealSumDef
    rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [AuxNs1686.algHomNnrealDef_2, hτ, integralNnrealFinsetDef_3]) (by simp)]
    simp only [AuxNs1686.algHomNnrealDef_2, if_pos rfl]
    rw [he]
    exact aux_eq_lem_13933 g (K.iA α) (aux_sym_11017 p) sc.aux_sym_1418
  rw [hm, aux_sym_876] at hα
  linarith [(abs_le.1 hα).1]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1511
