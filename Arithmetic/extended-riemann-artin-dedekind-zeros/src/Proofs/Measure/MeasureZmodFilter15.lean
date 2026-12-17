module

public import Proofs.Measure.MeasurableMeasureFilterEq14
public import Proofs.Measure.MeasurePrimeFilterLe6
public import Proofs.Measure.MeasureFilterLogNeZero
public import Proofs.Measure.MeasureZmodDistLe18
public import Proofs.Measure.MeasureZmodFilter29
public import Proofs.Measure.MeasureFilterExp3
public import Proofs.Measure.MeasureFilterLogLe5
public import Proofs.Measure.MeasurableMeasureFilter13
public import Proofs.Measure.MeasureFilterNnrealLe8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem nnreal_of_log_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {κ m k d Q q' i₀ kl aux_sym_2565 : ℕ} [NeZero Q]
    [NeZero q'] (aux_sym_5302 : k + (d + 1) = m) (hmn : m ≤ sc.n) (hK : i₀ + aux_sym_2565 ≤ g.K) (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_4520 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_1917 : AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q) (hsq : AuxNs2680 w sc g i₀ kl aux_sym_2565 m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (ζ₁ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealDef_218 g i₀ kl aux_sym_2565 m d α.2))
    (ζ₂ : ∀ β : AuxStruct196 κ k, ZmodDistLogStruct2 w sc q' (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 β))
    (ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) α.2))
    (h₁ : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) (h₂ : ∀ β, aux_sym_7357.ZmodNnrealStruct (ζ₂ β)) (h : ∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) :
    AuxNs207.aux_sym_7087 (zmodDef_78 (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302))
        (AuxNs207.add (AuxStruct302.aux_sym_8746 ((m - k : ℕ) : ℝ≥0)) (AuxStruct302.smul ((4 * m + k : ℕ) : ℝ≥0) (AuxStruct302.aux_decl_151 fun β => (ζ₂ β).toAuxStruct302))))
      (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (5 * m * (aux_sym_7357.aux_decl_302 sc 6 * √((κ * (m + 1) : ℕ) : ℝ))) := by
  have aux_sym_9143 : k ≤ m := by omega
  obtain ⟨h_step_32984, ha, hb⟩ := AuxNs3077.nnreal_le_lem_78 aux_sym_5302
  obtain ⟨h_step_43739, h_step_14050, he0⟩ := AuxNs3077.aux_le_lem_5896 hT
  have key := AuxNs3077.sum_of_zmod_dist_lem_2 (w := w) (Q := Q) (q' := q') aux_sym_9143 (5 * m : ℝ≥0)
    ((m - k : ℕ) : ℝ≥0) ((4 * m + k : ℕ) : ℝ≥0) (nnrealDef_127 m k) (1 - nnrealDef_127 m k) ha hb
    (F := fun α => (ζ₁ α).toAuxStruct302) (H := fun α => (ζ α).toAuxStruct302) (G := fun β => (ζ₂ β).toAuxStruct302)
    (e := fun _ => aux_sym_7357.aux_decl_302 sc 6) (fun _ => he0) ?_ ?_
  · intro X hX
    refine le_trans (key X hX) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (AuxStruct196 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
      simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he0]
    push_cast
    ring
  · intro β Z X' h_step_24688
    have aux_sym_10077 : ((AuxNs3077.up aux_sym_9143 β).2 : ℕ) ≤ k := Nat.le_of_lt_succ β.2.isLt
    obtain ⟨hs1, aux_sym_4074, hle, hbase, aux_sym_3753⟩ := aux_ne_zero_lem_746 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) aux_sym_5302 aux_sym_10077
    obtain ⟨h_step_11179, h_step_9158, h_step_20935, h_step_38711⟩ := AuxNs3077.aux_lem_5440 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565)
      (n := sc.n) hK hmn aux_sym_5302 aux_sym_10077
    obtain ⟨h_step_28095, htS, h_step_52696⟩ := aux_eq_zero_lem_104 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) hK (n := sc.n) (k := k)
      (row := (AuxNs3077.up aux_sym_9143 β).2) (by omega)
    obtain ⟨h_step_19071, h_step_14942, h_step_43257⟩ := aux_eq_zero_lem_104 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) hK (n := sc.n) (k := m)
      (row := (AuxNs3077.up aux_sym_9143 β).2) hmn
    obtain ⟨-, -, h_step_31068⟩ := aux_le_lem_164 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) hK hmn d (AuxNs3077.up aux_sym_9143 β).2
    have htop : ∀ j μ, nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) (AuxNs3077.up aux_sym_9143 β).2 j μ +
        (1 - nnrealDef_127 m k) * aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) (AuxNs3077.up aux_sym_9143 β).2 j μ ≤
        nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m (AuxNs3077.up aux_sym_9143 β).2 j μ := fun j μ => by
      have h := h_step_31068 j μ
      rw [hs1] at h
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have h_step_667 : ∀ j μ, aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) (AuxNs3077.up aux_sym_9143 β).2 j μ = 0 ∨
        aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) (AuxNs3077.up aux_sym_9143 β).2 j μ = 1 := fun j μ => by
      unfold aux_decl_930
      split_ifs <;> simp
    have gen : ∀ (a₁ a₀ : ℕ → ℝ → ℝ≥0), a₁ = nnrealDef_218 g i₀ kl aux_sym_2565 m d (AuxNs3077.up aux_sym_9143 β).2 →
        a₀ = nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) (AuxNs3077.up aux_sym_9143 β).2 →
        ∀ (z₁ : ZmodDistLogStruct2 w sc Q a₁) (z : ZmodDistLogStruct2 w sc Q a₀), aux_sym_7357.ZmodNnrealStruct z₁ → aux_sym_7357.ZmodNnrealStruct z →
        dist (aux_decl_921 Z ((z₁.Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ (1 - nnrealDef_127 m k) • (ζ₂ β).Y X') ⊞₂
          nnrealDef_127 m k • aux_sym_9505 w.A.toAuxStruct53 X')) (z.Y Z) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
      intro a₁ a₀ h1 h0 z₁ z hz₁ hz
      rw [hs1] at h1
      rw [aux_sym_4074] at h0
      subst h1 h0
      exact AuxNs77.AuxNs3855.zmod_dist_le_of_log_lem_6 h_step_32984 hT h_step_4520 ⟨h_step_11179, h_step_28095, h_step_9158, h_step_19071⟩ ⟨h_step_20935, htS, h_step_38711, h_step_14942⟩ h_step_52696 h_step_667
        h_step_43257 hle hbase aux_sym_3753 htop (AuxNs3077.log_nnreal_le_lem_6 hmn hK h_step_1917 hsq _) hq hQ hz₁ (h₂ β) hz h_step_24688
    exact le_trans (gen _ _ rfl rfl (ζ₁ _) (ζ _) (h₁ _) (h _)) h_step_43739
  · intro α hα X hX
    exact le_trans (AuxNs3077.of_log_nnreal_lem_11 hT h_step_4520 hmn hK h_step_1917 hQ d α.2 rfl
      (aux_eq_lem_10157 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) aux_sym_5302 hα) (ζ₁ α) (ζ α) X hX) h_step_14050

end aux_sym_10207.AuxNs77.AuxNs909
