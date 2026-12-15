module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs1206AbsZmodPred2
public import Proofs.ArtinGalois.ArtinGaloisNs2178SumExists184
public import Proofs.ArtinGalois.ArtinGaloisNs2348CardLe1084

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs286

theorem matrix_card_le_lem_22 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : ConvexMeasureNs884 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i))
      (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), G = IsMatrixNePred2 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.ArtinGaloisNs1154 m s (q i)) → (∀ i, E.ArtinGaloisNs1154 m s (q' i)) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := card_le_lem_912 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs2348.card_le_lem_1084 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_1610 (L := L)
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  obtain ⟨h_step_hyp_20200, h₅⟩ := ArtinGaloisNs2178.artin_galois_ne_lem_118 (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ h_step_hyp_20200)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    h_mem_hyp_3396 h_mem_hyp_2456 h_le_hyp_5052 h_step_hyp_13802 h_step_hyp_38690 h_le_hyp_6852 hres => ?_⟩
  subst hG
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h_le_hyp_10788 : ∀ k₀ ≤ max k₁ k₂, E.ArtinGaloisNs1166 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    ArtinGaloisNs1166.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_588 hk)) h_mem_hyp_2456
  obtain ⟨hm1, hmn, h_mem_hyp_2948, hon, -⟩ := hfX none
  obtain ⟨e, artin_galois_eq_lem_7136, h_step_hyp_38402, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 h_mem_hyp_2948 hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let artinGaloisDef_94 : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have matrix_linear_lt_lem_254 : ∀ i, NeZero (artinGaloisDef_94 i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have h_step_hyp_57970 : ∀ i, E.SchemesCurvesNs40 m r (artinGaloisDef_94 i) := fun i => by
    cases i with
    | none => exact artin_galois_eq_lem_7136
    | some _ => exact h_step_hyp_38402
  have h_eq_hyp_5914 : ∀ i, E.ArtinGaloisNs1154 m s (artinGaloisDef_94 i) := fun i =>
    ⟨hm1, hmn, h_mem_hyp_2948, hon, h₄ E (hE.mono (by omega)) m r (artinGaloisDef_94 i) hm1 h_mem_hyp_2948 hmn hr (h_step_hyp_57970 i)⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := artin_galois_eq_lem_7136.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742)).1 h2
  have h_prod_le_hyp_18 : ∀ k : μ, E.P ^ r ∣ artinGaloisDef_94 (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
  obtain ⟨V, h_lt_hyp_1796, hV⟩ := h₅ E (hE.mono (by omega)) m r q artinGaloisDef_94 X h_le_hyp_5052 h_step_hyp_57970 h_step_hyp_38690
  have hτ := E.sc.core_arithmetic_lt_lem_244
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q artinGaloisDef_94 X V hcard (fun i => hfX i) h_eq_hyp_5914
    (fun _ => h_le_hyp_10788 k₁ (le_max_left _ _)) h_le_hyp_5052 h_step_hyp_57970 h_step_hyp_38690 h_lt_hyp_1796 (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s artinGaloisDef_94 V rfl (fun _ => rfl) hcard hr h_eq_hyp_5914
    (h_le_hyp_10788 k₂ (le_max_right _ _)) h_step_hyp_57970 h_lt_hyp_1796
  have h_eq_hyp_2926 : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1206.absDef_342 E V i) o ≠ E.tensor_liouville_le_lem_2 r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X none) o ≠ E.tensor_liouville_le_lem_2 r (V none) o ∨
            E.tensor_liouville_le_lem_2 r (W none) o ≠ E.matrixDef_884 (IsMatrixNePred2 μ) r X none o) := by
            apply ArtinGaloisNs1206.artin_galois_le_lem_270
            intro o ho
            rw [ArtinGaloisNs1206.artin_galois_eq_lem_500]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (ArtinGaloisNs1206.convex_measure_ne_lem_36 _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ card_abs_prod_le_lem (fun o => (E.tensor_liouville_le_lem_2 r (X (some k)) o ≠ E.tensor_liouville_le_lem_2 r (V (some k)) o ∨
            E.tensor_liouville_le_lem_2 r (X none) o ≠ E.tensor_liouville_le_lem_2 r (V none) o) ∨
            E.tensor_liouville_le_lem_2 r (W (some k)) o ≠ E.matrixDef_884 (IsMatrixNePred2 μ) r X (some k) o) := by
            apply ArtinGaloisNs1206.artin_galois_le_lem_270
            intro o ho
            rw [ArtinGaloisNs1206.artin_galois_eq_lem_1090]
            by_contra hc
            push Not at hc
            apply ho
            rw [ArtinGaloisNs1206.artin_galois_eq_lem_5072 E V r k (h_prod_le_hyp_18 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X (some k)) o ≠ E.tensor_liouville_le_lem_2 r (V (some k)) o ∨
            E.tensor_liouville_le_lem_2 r (X none) o ≠ E.tensor_liouville_le_lem_2 r (V none) o) +
            card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (W (some k)) o ≠ E.matrixDef_884 (IsMatrixNePred2 μ) r X (some k) o) :=
          ArtinGaloisNs1206.convex_measure_ne_lem_36 _ _
        _ ≤ (card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X (some k)) o ≠ E.tensor_liouville_le_lem_2 r (V (some k)) o) +
            card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X none) o ≠ E.tensor_liouville_le_lem_2 r (V none) o)) +
            card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (W (some k)) o ≠ E.matrixDef_884 (IsMatrixNePred2 μ) r X (some k) o) := by
          gcongr
          exact ArtinGaloisNs1206.convex_measure_ne_lem_36 _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) artinGaloisDef_94 q' (ArtinGaloisNs1206.absDef_342 E V) W hcard h_eq_hyp_5914
    (fun i => h_mem_hyp_3396 i) (fun _ => h_le_hyp_10788 k₁ (le_max_left _ _)) h_step_hyp_57970 h_step_hyp_13802 (ArtinGaloisNs1206.artin_galois_prop_lem_570 E h_lt_hyp_1796) h_le_hyp_6852 h_eq_hyp_2926
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.prop_fld_1142]
  have h_le_hyp_5686 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have h_lt_hyp_1880 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz h_le_hyp_5686
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q' W))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) artinGaloisDef_94 (ArtinGaloisNs1206.absDef_342 E V))) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X))
  have t2 := dist_triangle (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) artinGaloisDef_94 (ArtinGaloisNs1206.absDef_342 E V)))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) artinGaloisDef_94 V)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end ArtinGaloisNs286

end ArtinDedekindLSeries.SchemesCurvesNs564

end
