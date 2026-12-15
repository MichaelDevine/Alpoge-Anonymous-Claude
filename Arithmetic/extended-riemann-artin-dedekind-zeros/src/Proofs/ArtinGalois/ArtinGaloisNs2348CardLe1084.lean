module

public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2
public import Proofs.ArtinGalois.ArtinGaloisNs1628ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs1628AbsLePred62

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2348
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1206

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_1084 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : ConvexMeasureNs884 L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m s (q i)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → (∀ i, E.SchemesCurvesNs40 m r (q i)) → E.IsArtinGaloisPropPred54 V →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (absDef_342 E V))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ h_eq_hyp_5914 _ h_step_hyp_57970 hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_lt_hyp_530 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hc1 : 1 ≤ E.matrixDef_284 := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ val_fld_588 (by omega)) hZc
  have h_sqrt_le_hyp_14 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ val_fld_588 (by omega)) hZc
  have h_finrank_hyp_70 : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos h_lt_hyp_530 κ
      nlinarith [E.prop_fld_1142]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have prop_fld_1244 : 0 ≤ δ := mul_nonneg E.sc.polynomial_rings_lt_lem_40.le (by positivity)
  have core_arithmetic_exists_lem_630 : ∀ S : Finset μ, dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (ArtinGaloisNs1628.IsAbsLePred62 E S V)))
      (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : ArtinGaloisNs1628.IsAbsLePred62 E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [ArtinGaloisNs1628.IsAbsLePred62]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := ArtinGaloisNs1628.artin_galois_prop_of_card_lem_32 E V hc1 hnone hsome h_finrank_hyp_70 h_eq_hyp_5914 h_step_hyp_57970 hV S j hj
        (ArtinGaloisNs1628.artin_galois_ne_lem_42 E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (ArtinGaloisNs1628.IsAbsLePred62 E (insert j S) V)))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q (ArtinGaloisNs1628.IsAbsLePred62 E S V))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q V))]
  have hss : ArtinGaloisNs1628.IsAbsLePred62 E Finset.univ V = absDef_342 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [ArtinGaloisNs1628.IsAbsLePred62, absDef_342]
  have hfin := core_arithmetic_exists_lem_630 Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have h_step_hyp_13680 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have h_card_eq_hyp_66 : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast h_step_hyp_13680) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.exp_eventually_lem_18.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcR))
  have h_le_hyp_10282 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_lt_hyp_530.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_mem_hyp_158 : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos h_lt_hyp_530 _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left h_le_hyp_10282 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ h_mem_hyp_158.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul h_card_eq_hyp_66 hδ1 prop_fld_1244 (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h_lt_hyp_530.ne'), one_mul]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2348

end
