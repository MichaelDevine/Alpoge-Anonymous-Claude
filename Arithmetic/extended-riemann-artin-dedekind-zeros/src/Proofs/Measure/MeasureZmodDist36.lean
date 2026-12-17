module

public import Proofs.Measure.MeasureZmodLog9
import Proofs.Measure.MeasureNnrealProdEq
import Proofs.Measure.MeasureDistNnreal4
import Proofs.Measure.MeasureZmodDistLe55
import Proofs.Measure.MeasureDistLogLe2
import Proofs.Measure.MeasurableMeasureIntegrableEq28
import Proofs.Measure.MeasureFilterNnrealEq6
import Proofs.Metric.DistNnrealFinset19
import Proofs.Metric.DistNnrealLe12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1727

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem aux_lem_15142 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    AuxNs2909 fun o => (zmodDef_292 (V o).1 (V o).2, (V o).2) := by
  let e : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
    { toFun := fun a => (zmodDef_292 a.1 a.2, a.2)
      invFun := fun a => (fun α => a.1 α - ((a.2 α).val : ZMod (q α)), a.2)
      left_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zmodDef_292]
      right_inv := fun a => by
        refine Prod.ext ?_ rfl
        funext α
        simp [zmodDef_292] }
  exact aux_lem_24513 (AuxNs207.aux_lem_18682 e) V hV

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] in
theorem eq_of_zmod_lem_307 (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => (zmodDef_292 (V o).1 (V o).2, (V o).2)) = aux_sym_9505 w.A.toAuxStruct53 V := by
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · rw [h]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ h2
    funext α
    have := congrFun h1 α
    simp only [zmodDef_292] at this
    rw [h2] at this
    exact add_right_cancel this

theorem dist_card_le_of_zmod_lem_2 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hT : auxDef_12108 sc)
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    (hζ' : ∀ α, ZmodNnrealStruct (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.AuxNs3805 sc (Q α) (a α))
    {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    dist ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1))
      ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) ≤
      √(Fintype.card σ) * aux_decl_302 sc 2 := by
  classical
  have h_step_18853 : AuxNs2909 fun o => (V o).1 := (AuxNs2796.aux_lem_16389 hV).1
  have h_step_32482 : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := (AuxNs2796.aux_lem_16389 (aux_lem_15142 hV)).1
  have hW : AuxNs2909 fun o α => ((V o).1 α, (V o).2 α) := by
    have h := aux_lem_24513
      (AuxNs207.aux_lem_18682 (AuxNs207.auxDef_10805 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)))) V hV
    exact h
  obtain ⟨h_step_24171, h_step_40866⟩ := aux_iff_lem_1763.mp hW
  obtain ⟨h_step_10962, h_step_37582⟩ := aux_iff_lem_1763.mp h_step_18853
  obtain ⟨h_step_17357, -⟩ := aux_iff_lem_1763.mp h_step_32482
  have h_step_39879 := aux_sym_9833.finset_eq_lem_162 w.A h_step_37582 fun k => (h_step_10962 k).1
  have hA : ∀ k, aux_sym_34 (fun o => ((V o).1 k, (V o).2 k)) ((ζ k).Y fun o => zmodDef_292 (V o).1 (V o).2 k) ∧
      ((ζ k).Y fun o => zmodDef_292 (V o).1 (V o).2 k).aux_sym_181 = 0 := fun k =>
    ⟨aux_sym_34.mono ((ζ k).fix _ (h_step_17357 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [zmodDef_292, h.1, h.2],
      (ζ k).mean _ (h_step_17357 k)⟩
  have hB : ∀ k, aux_sym_34 (fun o => ((V o).1 k, (V o).2 k)) ((ζ' k).Y fun o => (V o).2 k) ∧
      ((ζ' k).Y fun o => (V o).2 k).aux_sym_181 = 0 := fun k =>
    ⟨aux_sym_34.mono ((ζ' k).fix _ (AuxNs2796.aux_lem_16389 (h_step_24171 k)).2.1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.2],
      (ζ' k).mean _ (AuxNs2796.aux_lem_16389 (h_step_24171 k)).2.1⟩
  have hF : ∀ k, aux_sym_34 (fun o => ((V o).1 k, (V o).2 k)) (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k) ∧
      (aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k).aux_sym_181 = 0 := fun k =>
    ⟨aux_sym_34.mono (aux_sym_9660 (h_step_10962 k).1) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [h.1],
      by simpa [AuxStruct302.aux_sym_8746] using (AuxStruct302.aux_sym_8746 (w := w) (1 : ℝ≥0)).mean _ (h_step_10962 k)⟩
  have e1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have aux_sym_4330 := aux_sym_9833.finset_eq_of_nnreal_lem_4 w.A h_step_40866 _ _ hA hF (1 / 2)
  have aux_sym_8628 := aux_sym_9833.finset_eq_of_nnreal_lem_4 w.A h_step_40866 _ _ hB hF (1 / 2)
  rw [e1, one_smul] at aux_sym_4330 aux_sym_8628
  simp only [one_smul] at aux_sym_4330 aux_sym_8628
  have hsq := aux_sym_9833.dist_finset_eq_lem_8 w.A h_step_40866 _ _
    (fun k => ⟨AuxNs5947.aux_sym_459 (hA k).1 (hF k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (hA k).2, (hF k).2, add_zero]⟩)
    (fun k => ⟨AuxNs5947.aux_sym_459 (hB k).1 (hF k).1, by rw [aux_sym_6440.aux_eq_lem_2289, (hB k).2, (hF k).2, add_zero]⟩)
  have hk : ∀ k, dist ((ζ k).Y (fun o => zmodDef_292 (V o).1 (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k)
      ((ζ' k).Y (fun o => (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k) ≤ aux_decl_302 sc 2 := fun k =>
    aux_sym_10207.aux_sym_7357.zmod_dist_le_of_log_lem_12 (hq k) (hQ k) (h_step_49029 k) hT (J k) (hζ k) (hζ' k) (h_step_24171 k)
  have hP : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) = aux_sym_4518 Finset.univ fun k =>
        (ζ k).Y (fun o => zmodDef_292 (V o).1 (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k := by
    rw [← aux_sym_4330, h_step_39879]
    rfl
  have hP' : (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) ⊞₂
      aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) = aux_sym_4518 Finset.univ fun k =>
        (ζ' k).Y (fun o => (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k := by
    rw [← aux_sym_8628, h_step_39879]
    rfl
  rw [hP, hP']
  have e2 : 0 ≤ aux_decl_302 sc 2 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hs : dist (aux_sym_4518 Finset.univ fun k =>
        (ζ k).Y (fun o => zmodDef_292 (V o).1 (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k)
      (aux_sym_4518 Finset.univ fun k => (ζ' k).Y (fun o => (V o).2 k) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 fun o => (V o).1 k) ^ 2 ≤
      (√(Fintype.card σ) * aux_decl_302 sc 2) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ ∑ _k : σ, aux_decl_302 sc 2 ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
      _ = _ := by simp [Finset.card_univ]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) e2) two_ne_zero).mp hs

theorem of_zmod_lem_239 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    (∀ α, AuxNs2909 fun o => ((V o).1 α, (V o).2 α)) ∧ AuxNs2970 fun α o => ((V o).1 α, (V o).2 α) := by
  have hW : AuxNs2909 fun o => (AuxNs207.auxDef_10805 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (V o) :=
    aux_lem_24513 (AuxNs207.aux_lem_18682 AuxNs207.auxDef_10805) V hV
  exact (aux_iff_lem_1763 (E := fun α o => ((V o).1 α, (V o).2 α))).mp hW

theorem zmod_dist_le_of_nnreal_lem {q₀ h_step_27567 : ℕ} [NeZero q₀] [NeZero h_step_27567] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    {h_step_10285 : ZmodDistLogStruct2 w sc q₀ a₀} {h_step_22548 : ZmodDistLogStruct2 w sc h_step_27567 a₀} (h_step_48321 : ZmodNnrealStruct h_step_10285) (h_step_55659 : ZmodNnrealStruct h_step_22548)
    {Z : aux_sym_1797 → ZMod q₀} {X : aux_sym_1797 → ZMod h_step_27567} (h_step_24688 : AuxNs2909 fun o => (Z o, X o))
    (hDX : AuxNs2909 fun o => (Z o + ((X o).val : ZMod q₀), X o)) :
    dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) (h_step_10285.Y fun o => Z o + ((X o).val : ZMod q₀)) ^ 2 ≤
      dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) (h_step_22548.Y X) ^ 2 + 6 / sc.T := by
  obtain ⟨h_step_32482, h_step_45997, h_step_6327⟩ := AuxNs2796.aux_lem_16389 hDX
  obtain ⟨-, -, h_step_21674⟩ := AuxNs2796.aux_lem_16389 h_step_24688
  have h_step_52837 : AuxNs2909 fun o => Z o + ((X o).val : ZMod q₀) := h_step_32482
  have h_step_14372 : AuxNs2909 X := h_step_45997
  have h_step_11694 : Indep (fun o => Z o + ((X o).val : ZMod q₀)) X := h_step_6327
  have h_step_36911 : Indep X Z := Indep.symm h_step_21674
  have aux_sym_5055 : aux_sym_34 (fun o => Z o + ((X o).val : ZMod q₀)) (h_step_10285.Y fun o => Z o + ((X o).val : ZMod q₀)) :=
    h_step_10285.fix _ h_step_52837
  have aux_sym_10569 : aux_sym_34 X (h_step_22548.Y X) := h_step_22548.fix _ h_step_14372
  have e1 : aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o)) =
      aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => Z o + ((X o).val : ZMod q₀)) X) := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [aux_sym_352, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      simp only [Prod.mk.injEq]
      exact ⟨add_right_cancel h1, h2⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [aux_sym_352, h1, h2]
  have e2 : aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o)) = aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 X Z) := by
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [aux_sym_352, Prod.mk.injEq] at h
      simp only [h.1, h.2]
    · simp only [Prod.mk.injEq] at h
      simp only [aux_sym_352, h.1, h.2]
  have iA := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_11694 aux_sym_5055).1
  have aux_sym_6562 := (aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_36911 aux_sym_10569).1
  rw [← e1] at iA
  rw [← e2] at aux_sym_6562
  have aux_sym_4 := h_step_48321.aux_sym_9005 _ h_step_52837
  have aux_sym_2443 := h_step_48321.zmod_fld_8 _ h_step_52837
  have aux_sym_6050 := h_step_55659.aux_sym_9005 _ h_step_14372
  have pB := h_step_55659.zmod_fld_8 _ h_step_14372
  rw [dist_lem, dist_lem, aux_sym_1725, aux_sym_1725, aux_sym_876 (aux_sym_9505 _ _) (h_step_10285.Y _),
    aux_sym_876 (aux_sym_9505 _ _) (h_step_22548.Y X), iA, aux_sym_6562]
  have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at aux_sym_4 aux_sym_2443 aux_sym_6050 pB
  have h_step_53592 : 0 < 1 / sc.T := by positivity
  have aux_sym_10106 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [aux_sym_10106]
  nlinarith [mul_le_mul_of_nonneg_left (show aux_sym_6129 (h_step_22548.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) -
    aux_sym_6129 (h_step_10285.Y fun o => Z o + ((X o).val : ZMod q₀)) (aux_sym_9505 w.A.toAuxStruct53 fun o => Z o + ((X o).val : ZMod q₀)) ≤
      2 * (1 / sc.T) by linarith) h_step_54337]

theorem dist_le_of_zmod_log_lem_2 {q₀ h_step_27567 Q₀ : ℕ} [NeZero q₀] [NeZero h_step_27567] [NeZero Q₀] {a₀ : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : auxDef_12108 sc) {h_step_22548 : ZmodDistLogStruct2 w sc h_step_27567 a₀} (h_step_55659 : ZmodNnrealStruct h_step_22548)
    (hq : (h_step_27567 : ℝ) * sc.T ^ 4 ≤ q₀) (hQ : (q₀ : ℝ) * sc.T ^ 10 ≤ Q₀)
    (h_step_49029 : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.AuxNs3805 sc Q₀ a₀)
    {Z : aux_sym_1797 → ZMod q₀} {X : aux_sym_1797 → ZMod h_step_27567} (h_step_24688 : AuxNs2909 fun o => (Z o, X o)) :
    dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) (h_step_22548.Y X) ^ 2 ≤ 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) := by
  have h_step_45997 : AuxNs2909 X := (AuxNs2796.aux_lem_16389 h_step_24688).2.1
  have aux_sym_6050 := h_step_55659.aux_sym_9005 X h_step_45997
  obtain ⟨E, hE, -⟩ := aux_lem_9289 (ZMod Q₀) h_step_24688.1
  have hG := MeasurableMeasureNs100.log_le_of_zmod_nnreal_lem_2 J hE
  have h_step_50137 := hT.2.1
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_46425 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) ^ 2 = Real.log ((q₀ : ℝ) * h_step_27567) := by
    rw [aux_eq_lem_12804 h_step_24688.1, AuxNs2909.H h_step_24688, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    rfl
  have aux_sym_2439 : (0 : ℝ) < q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₀)
  have h_step_20504 : (0 : ℝ) < h_step_27567 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h_step_27567)
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_step_55426 : (h_step_27567 : ℝ) ≤ q₀ := le_trans (le_mul_of_one_le_right h_step_20504.le aux_sym_2708) hq
  have h_step_3981 : (q₀ : ℝ) ≤ Q₀ := le_trans (le_mul_of_one_le_right aux_sym_2439.le h_step_53901) hQ
  have l1 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := (Real.log_le_log aux_sym_2439 h_step_3981).trans h_step_49029
  have aux_sym_1247 : Real.log h_step_27567 ≤ Real.log q₀ := Real.log_le_log h_step_20504 h_step_55426
  rw [Real.log_mul aux_sym_2439.ne' h_step_20504.ne'] at h_step_46425
  have hd : dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) (h_step_22548.Y X) ≤
      aux_sym_2804 (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) + aux_sym_2804 (h_step_22548.Y X) := by
    have := dist_triangle (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) 0 (h_step_22548.Y X)
    rwa [dist_comm _ (0 : w.A.M.F), AuxNs4868.dist_eq_lem, AuxNs4868.dist_eq_lem] at this
  rw [aux_eq_lem_14871] at hd
  have h_step_54337 : (0 : ℝ) ≤ θ := θ.2
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  rw [abs_le] at aux_sym_6050
  have h_step_53592 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
  have n0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) := by
    rw [← AuxNs4868.dist_eq_lem]; exact dist_nonneg
  have n1 : 0 ≤ aux_sym_2804 (h_step_22548.Y X) := by
    rw [← AuxNs4868.dist_eq_lem]; exact dist_nonneg
  have d0 := dist_nonneg (x := θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) (y := h_step_22548.Y X)
  have h_step_46592 : ((θ : ℝ) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o)))) ^ 2 ≤
      2 * sc.T ^ (1 / 1000 : ℝ) := by
    rw [mul_pow]
    have : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))))]
  nlinarith [sq_nonneg ((θ : ℝ) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => (Z o, X o))) - aux_sym_2804 (h_step_22548.Y X))]

theorem dist_card_le_of_zmod_lem_9 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : θ ≤ 1)
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    (hζ' : ∀ α, ZmodNnrealStruct (ζ' α)) {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    dist (θ • aux_sym_9505 w.A.toAuxStruct53 V) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y (fun o => zmodDef_292 (V o).1 (V o).2)) ≤
      dist (θ • aux_sym_9505 w.A.toAuxStruct53 V) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) +
        √(6 * Fintype.card σ / sc.T) := by
  classical
  obtain ⟨h_step_6856, h_step_23585⟩ := of_zmod_lem_239 hV
  obtain ⟨h_step_55572, -⟩ := of_zmod_lem_239 (aux_lem_15142 hV)
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 V =
      aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [aux_sym_9833.finset_eq_lem_162 w.A h_step_23585 (fun α => (h_step_6856 α).1)]
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_step_54074 : θ • aux_sym_9505 w.A.toAuxStruct53 V =
      aux_sym_4518 Finset.univ fun α => θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_step_41594, aux_sym_9833.aux_sym_670]
  have hx : ∀ α, aux_sym_34 (fun o => ((V o).1 α, (V o).2 α))
      (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α))).aux_sym_181 = 0 :=
    fun α => ⟨(AuxStruct302.aux_sym_8746 (w := w) θ).fix _ (h_step_6856 α), (AuxStruct302.aux_sym_8746 (w := w) θ).mean _ (h_step_6856 α)⟩
  have hB : ∀ α, aux_sym_34 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).aux_sym_181 = 0 := by
    intro α
    have hX' : AuxNs2909 fun o => (V o).2 α := (AuxNs2796.aux_lem_16389 (h_step_6856 α)).2.1
    refine ⟨aux_sym_34.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_step_10505 := aux_sym_9833.dist_finset_eq_lem_8 w.A h_step_23585 _ _ hx hB
  have h_step_55255 : (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) =
      aux_sym_4518 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  have hA : ∀ α, aux_sym_34 (fun o => ((V o).1 α, (V o).2 α)) ((ζ α).Y fun o => zmodDef_292 (V o).1 (V o).2 α) ∧
      ((ζ α).Y fun o => zmodDef_292 (V o).1 (V o).2 α).aux_sym_181 = 0 := by
    intro α
    have hD' : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 α := (AuxNs2796.aux_lem_16389 (h_step_55572 α)).1
    refine ⟨aux_sym_34.mono ((ζ α).fix _ hD') (fun ω ω' h => ?_), (ζ α).mean _ hD'⟩
    simp only [Prod.mk.injEq] at h
    simp only [zmodDef_292, h.1, h.2]
  have dA := aux_sym_9833.dist_finset_eq_lem_8 w.A h_step_23585 _ _ hx hA
  have h_step_13420 : (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y (fun o => zmodDef_292 (V o).1 (V o).2) =
      aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => zmodDef_292 (V o).1 (V o).2 α := rfl
  rw [h_step_13420, h_step_55255, h_step_54074]
  have hsum : (∑ α, dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)))
      ((ζ α).Y fun o => zmodDef_292 (V o).1 (V o).2 α) ^ 2) ≤
      (∑ α, dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α))) ((ζ' α).Y fun o => (V o).2 α) ^ 2) +
        Fintype.card σ * (6 / sc.T) := by
    calc _ ≤ ∑ α, (dist (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)))
          ((ζ' α).Y fun o => (V o).2 α) ^ 2 + 6 / sc.T) :=
          Finset.sum_le_sum fun α _ => zmod_dist_le_of_nnreal_lem hθ (hζ α) (hζ' α) (h_step_6856 α) (h_step_55572 α)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← dA, ← h_step_10505] at hsum
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have hs0 : 0 ≤ 6 * (Fintype.card σ : ℝ) / sc.T := by positivity
  have hs := Real.sq_sqrt hs0
  have hsn := Real.sqrt_nonneg (6 * (Fintype.card σ : ℝ) / sc.T)
  have e : (Fintype.card σ : ℝ) * (6 / sc.T) = 6 * (Fintype.card σ : ℝ) / sc.T := by ring
  rw [e] at hsum
  nlinarith [dist_nonneg (x := aux_sym_4518 Finset.univ fun α => θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)))
      (y := aux_sym_4518 Finset.univ fun α => (ζ α).Y fun o => zmodDef_292 (V o).1 (V o).2 α),
    dist_nonneg (x := aux_sym_4518 Finset.univ fun α => θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)))
      (y := aux_sym_4518 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α)]

theorem dist_card_le_of_zmod_lem_3 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : θ ≤ 1) (hT : auxDef_12108 sc) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ' : ∀ α, ZmodNnrealStruct (ζ' α))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J : ∀ α, w.AuxNs3805 sc (Q α) (a α))
    {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    dist (θ • aux_sym_9505 w.A.toAuxStruct53 V) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) ≤
      √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
  classical
  obtain ⟨h_step_6856, h_step_23585⟩ := of_zmod_lem_239 hV
  obtain ⟨h_step_55572, -⟩ := of_zmod_lem_239 (aux_lem_15142 hV)
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 V =
      aux_sym_4518 Finset.univ fun α => aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [aux_sym_9833.finset_eq_lem_162 w.A h_step_23585 (fun α => (h_step_6856 α).1)]
    refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · have h1 : (V ω).1 = (V ω').1 := funext fun α => (Prod.mk.inj (congrFun h α)).1
      have h2 : (V ω).2 = (V ω').2 := funext fun α => (Prod.mk.inj (congrFun h α)).2
      exact Prod.ext h1 h2
    · funext α
      simp only [h]
  have h_step_54074 : θ • aux_sym_9505 w.A.toAuxStruct53 V =
      aux_sym_4518 Finset.univ fun α => θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α)) := by
    rw [h_step_41594, aux_sym_9833.aux_sym_670]
  have hx : ∀ α, aux_sym_34 (fun o => ((V o).1 α, (V o).2 α))
      (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α))) ∧
      (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => ((V o).1 α, (V o).2 α))).aux_sym_181 = 0 :=
    fun α => ⟨(AuxStruct302.aux_sym_8746 (w := w) θ).fix _ (h_step_6856 α), (AuxStruct302.aux_sym_8746 (w := w) θ).mean _ (h_step_6856 α)⟩
  have hB : ∀ α, aux_sym_34 (fun o => ((V o).1 α, (V o).2 α)) ((ζ' α).Y fun o => (V o).2 α) ∧
      ((ζ' α).Y fun o => (V o).2 α).aux_sym_181 = 0 := by
    intro α
    have hX' : AuxNs2909 fun o => (V o).2 α := (AuxNs2796.aux_lem_16389 (h_step_6856 α)).2.1
    refine ⟨aux_sym_34.mono ((ζ' α).fix _ hX') (fun ω ω' h => ?_), (ζ' α).mean _ hX'⟩
    simp only [Prod.mk.injEq] at h
    simp only [h.2]
  have h_step_10505 := aux_sym_9833.dist_finset_eq_lem_8 w.A h_step_23585 _ _ hx hB
  have h_step_55255 : (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) =
      aux_sym_4518 Finset.univ fun α => (ζ' α).Y fun o => (V o).2 α := rfl
  rw [h_step_55255, h_step_54074, ← Real.sqrt_sq dist_nonneg, h_step_10505]
  apply Real.sqrt_le_sqrt
  calc _ ≤ ∑ _α : σ, 6 * (sc.T ^ (1 / 1000 : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => dist_le_of_zmod_log_lem_2 hθ hT (hζ' α) (hq α) (hQ α) (h_step_49029 α) (J α) (h_step_6856 α)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end aux_sym_10207.AuxNs1727
