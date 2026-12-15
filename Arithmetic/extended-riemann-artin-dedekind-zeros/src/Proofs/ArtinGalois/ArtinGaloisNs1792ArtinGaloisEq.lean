module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs1792
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section CoreArithmeticNs2822

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_lem_5736 (F : E.ArtinGaloisNs662) (j : Fin F.S.r) (ω : towerBound) :
    F.X.X' j ω = MatrixLinearNs2588 F j ω + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (F.X.U ω j) := by
  unfold MatrixLinearNs2588
  exact (sub_add_cancel _ _).symm

theorem artin_galois_eq_lem_346 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  MatrixLinearNs1134.computable_eq_lem_10 (F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl)

theorem artin_galois_eq_lem_1316 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ≃
      ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem abs_le_lem_1614 (F : E.ArtinGaloisNs662) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.core_arithmetic_eq_lem_19488 (j + k) (by omega)
    have coeff_ne_zero_of_val_lem : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at coeff_ne_zero_of_val_lem
        exact absurd rfl coeff_ne_zero_of_val_lem
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end CoreArithmeticNs2822

theorem artin_galois_le_lem_1708 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (F : E.ArtinGaloisNs662) (j : Fin F.S.r),
    dist (E.ℛ.matrix_linear_exists_lem_470 (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j))
      (E.ℛ.matrix_linear_exists_lem_470 (F.e j) F.S.IsDetNormEqPred (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (MatrixLinearNs2588 F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := artin_galois_ne_lem_130 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_1696.le h_diff_hyp.le)]
  have h_ne_zero_hyp_1368 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680
  have h_step_hyp_36928 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) :=
    ⟨hm1, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have h_step_hyp_14174 : ConvexMeasureNs1540 E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have h_step_hyp_61630 : MatrixLinearNs1134 fun ω => (MatrixLinearNs2588 F j ω, F.X.U ω j) :=
    (convex_measure_iff_lem_316.1 (artin_galois_eq_lem_1316 F)).1 j
  have h_card_le_hyp_42 : MatrixLinearNs1134 (MatrixLinearNs2588 F j) := MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_61630
  have hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (MatrixLinearNs2588 F j)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_61630 (Equiv.prodComm _ _)
  have hX' : MatrixLinearNs1134 (F.X.X' j) := (convex_measure_iff_lem_316.1 (artin_galois_eq_lem_346 F)).1 j
  have hH : H (MatrixLinearNs2588 F j) ≤ E.sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H h_card_le_hyp_42]
    have hcard : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [convexMeasureDef_696, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact h_step_hyp_14174.2.trans (le_self_pow₀ val_fld_5822 (by norm_num))
  have convex_measure_prop_lem_1812 : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [ArtinGaloisNs662.e, artinGaloisDef_76]
    split_ifs
    · have hind : (E.artinGaloisDef_566 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.artinGaloisDef_566 F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.witt_subspace_le_lem_304 _).trans (F.val_fld_1466 (Nat.le_add_left _ _))) h_ne_zero_hyp_1368.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one h_ne_zero_hyp_1368, hA]
    exact F.prop_fld_866 j
  have h_step_hyp_43338 : F.S.IsDetNormEqPred * E.Υ ≤ F.S.N j := by
    have h1 := abs_le_lem_1614 F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.core_arithmetic_le_lem_1444
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E h_step_hyp_23638 0 (F.S.N j) F.S.IsDetNormEqPred (MatrixLinearNs2588 F j) (fun ω => F.X.U ω j) h_step_hyp_61630 h_step_hyp_43338).1
  have hc : E.mvpoly_poly_deriv_exists_lem_52 (MatrixLinearNs2588 F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [artin_galois_eq_lem_5736 F j ω]
    rfl
  rw [hc] at hw
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun o => E.w.artinGaloisDef_1058 1 (F.X.X' j) o ≠
        1 * E.w.artinGaloisDef_1058 1 (fun ω => F.X.U ω j) o + core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (MatrixLinearNs2588 F j o)) =
      (fun o => E.w.artinGaloisDef_1058 1 (F.X.X' j) o ≠ E.w.artinGaloisDef_1058 1 (MatrixLinearNs2588 F j) o + E.w.artinGaloisDef_1058 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (F.X.X' j) o ≠
      1 * E.w.artinGaloisDef_1058 1 (fun ω => F.X.U ω j) o + core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (MatrixLinearNs2588 F j o)) ≤ E.sc.τ / 8 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    linarith [E.sc.core_arithmetic_lt_lem_244]
  exact ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_lem_2688 E.ℛ hc1 h_step_hyp_36928 F.val_fld_1712 h_step_hyp_14174 hXZ hX' hH convex_measure_prop_lem_1812 hs 1 (Or.inl rfl)
    (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1)) hpr

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs1792

end
