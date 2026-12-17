module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberField362

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs58
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nnreal_lem_12 (n : ℕ) : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem aux_le_lem_10489 (g : aux_sym_6503) (n iA aux_sym_6470 j i : ℕ) : (auxDef_3192 g n iA aux_sym_6470 j).f i ≤ 1 := by
  unfold auxDef_3192
  split_ifs
  · simp only [aux_sym_6503.aux_sym_4361]
    split_ifs <;> omega
  · simp [auxDef_3425]

theorem aux_le_lem_7870 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : auxDef_6477 n iL f j i ≤ f i := by
  unfold auxDef_6477
  split_ifs <;> omega

theorem of_alg_hom_finset_lem_8 {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (aux_sym_360 L)} (iA aux_sym_6470 : κ → ℕ)
    (S : κ → AuxNs38 g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : AuxNs5949 n (algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S (Sum.inr x, τ')) := by
  simp only [algHomNnrealFinsetDef_2]
  split_ifs with hσ
  · exact nnreal_lem_12 n
  · refine AuxNs38.aux_lem_32991 _ fun i => ?_
    have h1 := aux_le_lem_10489 g n (iA x.2.1) (aux_sym_6470 x.2.1) (x.2.2.1 + 1) i
    have h2 := (aux_le_lem_7870 n (aux_sym_8334 g (iA x.2.1) (aux_sym_1974 x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [aux_sym_1233, algHomDef_44, auxDef_3425]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem of_alg_hom_finset_lem {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (aux_sym_360 L)} (iA aux_sym_6470 : κ → ℕ)
    (S : κ → AuxNs38 g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (logDef_70 g T).AuxNs4445 (algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S (Sum.inr x, τ')) := by
  simp only [algHomNnrealFinsetDef_2]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact of_nnreal_lem_421 (AuxNs38.aux_lem_25197 _)

theorem le_of_alg_hom_finset_lem_7 {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (aux_sym_360 L)} (iA aux_sym_6470 : κ → ℕ)
    (S : κ → AuxNs38 g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [algHomNnrealFinsetDef_2]
  split_ifs with hσ
  · simp
  · exact AuxNs38.aux_le_lem_2961 _ m μ

theorem eq_zero_of_alg_hom_finset_lem_2 {g : aux_sym_6503} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (aux_sym_360 L)} (iA aux_sym_6470 : κ → ℕ)
    (S : κ → AuxNs38 g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [algHomNnrealFinsetDef_2, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := eq_zero_of_alg_hom_lem_34 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 (p : aux_sym_360 L))) (S α) (hS α) τ'
    funext m μ
    simp only [AuxNs38.aux_sym_3831, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs58
