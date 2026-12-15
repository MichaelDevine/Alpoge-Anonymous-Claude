module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs1106ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1156ConvexMeasure1090
public import Proofs.ConvexMeasure.ConvexMeasureNs1156ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs1156ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1156ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem log_le_lem_120 (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : towerBound → ZMod (q' α)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' α h).Y X) ^ 2 - sumIntegralDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : towerBound → ∀ k : σ × Fin N, ZMod (q k.1), MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) →
      dist (absDef_484 Z (pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z))
          ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs1106.convex_measure_prop_of_log_lem_66 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z h_step_hyp_10188 σ _ _ N a q Ω _ h_step_hyp_39358 J M hM h_log_hyp_104 h_step_hyp_60492 ch q' _ h5 h_step_hyp_25678 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_step_hyp_27566 h_le_hyp_1724 ho hε0 prop_fld_734 CoreArithmeticNs3504 _ hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  obtain ⟨X₁, E, X', hU, hrm, h_step_hyp_45158, hch, hoff⟩ := ConvexMeasureNs1448.witt_subspace_ne_zero_of_prime_spectrum_ideal_lem N ch q q' CoreArithmeticNs3504 w C Z h_eq_hyp_8466
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := h_step_hyp_10188.prop_fld_696.trans h_step_hyp_10188.core_arithmetic_le_lem_4808
  have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_10326 : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have h_step_hyp_25466 : MatrixLinearNs1134 (fun o => (X₁ k o, E k o, X' k o)) :=
      ((convex_measure_iff_lem_316 (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z h_step_hyp_10188 (a k.1) (h_step_hyp_39358.tiles k.1) (q k.1) (h_step_hyp_39358.log_le_fld_12 k.1) (J k.1) (M k.1)
      (hM k.1) (h_log_hyp_104 k.1) (h_step_hyp_60492 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (CoreArithmeticNs3504 k.1) (hcop k.1 hk)
      (h_le_hyp_14392 k.1 hk) (X₁ k) (E k) (X' k) h_step_hyp_25466).2 ρ h_le_hyp_10326
    have hrv : zmodZmodDef_180 ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((CoreArithmeticNs3504 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [zmodZmodDef_180, if_pos hk]
    rw [hrv]
    exact h1
  have mvpoly_poly_tot_deg_le_lem_206 := ConvexMeasureNs1156.convex_measure_prop_of_zmod_lem_96 J ζ' X₁ E X' hU ρ (by positivity) hδ
  have coreArithmeticDef_2274 := ConvexMeasureNs1156.convex_measure_prop_of_zmod_lem_14 J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have h_le_hyp_1910 : MatrixLinearNs1134 (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) := ConvexMeasureNs1156.convex_measure_eq_of_zmod_lem_274 X₁ E X' hU
  have h_step_hyp_37684 := (hy (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) h_le_hyp_1910).2
  have h_eq_hyp_8890 : (fun o => ConvexMeasureNs1448.zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C o, Z o)) = fun o k => zmodZmodDef_180 ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : ConvexMeasureNs1448.pre N ch q q' CoreArithmeticNs3504 y ρ C Z =
      y.Y (fun o k => zmodZmodDef_180 ch X₁ E X' k o) ⊞₂ ρ • w.zmodDef_34 ch X₁ E := by
    unfold ConvexMeasureNs1448.pre
    rw [h_eq_hyp_8890, h_step_hyp_45158]
  have hcan := ConvexMeasureNs1156.convex_measure_eq_lem_5706 (w := w)
    (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)) C Z h_eq_hyp_8466 ρ
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have h_le_hyp_4048 : (100 : ℝ) ≤ S ^ 20 := h_le_hyp_1344.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h_le_hyp_4048 (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') ⊞₂ ρ • w.zmodDef_34 ch X₁ E)
      ((core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodDef_34 ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt core_arithmetic_le_lem_1142]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := mvpoly_poly_tot_deg_le_lem_206
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key core_arithmetic_le_lem_1142
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => zmodZmodDef_180 ch X₁ E X' k o) ⊞₂ ρ • w.zmodDef_34 ch X₁ E)
      (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') ⊞₂ ρ • w.zmodDef_34 ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.core_arithmetic_ne_zero_lem_660 _ _ _).trans h_step_hyp_37684
  calc dist (absDef_484 Z (ConvexMeasureNs1448.pre N ch q q' CoreArithmeticNs3504 y ρ C Z))
        ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z)
      = dist (absDef_484 Z (ConvexMeasureNs1448.pre N ch q q' CoreArithmeticNs3504 y ρ C Z))
        (absDef_484 Z ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C)) := by
        rw [hcan]
    _ ≤ dist (ConvexMeasureNs1448.pre N ch q q' CoreArithmeticNs3504 y ρ C Z)
        ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toConvexMeasureNs1988)
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toConvexMeasureNs1988)).Y Z ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) :=
        PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_le_lem_992 Z _ _
    _ ≤ dist (y.Y (fun o k => zmodZmodDef_180 ch X₁ E X' k o) ⊞₂ ρ • w.zmodDef_34 ch X₁ E)
          (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') ⊞₂ ρ • w.zmodDef_34 ch X₁ E) +
        dist (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') ⊞₂ ρ • w.zmodDef_34 ch X₁ E)
          ((core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodDef_34 ch X₁ E) := by
        rw [hpre, h_step_hyp_45158, coreArithmeticDef_2274]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1448
