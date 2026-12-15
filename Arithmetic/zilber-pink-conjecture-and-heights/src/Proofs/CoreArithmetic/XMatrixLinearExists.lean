import Proofs.CoreArithmetic.XMono

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
theorem matrix_linear_exists_lem_22 : IsMatrixExistsPred16 := by
  intro A _ _ _ _ γ c r hc hr hrc hγ hd κ _ _ U hU
  choose f g hf hfg matrix_eq_lem_224 hgn using hd
  have c0 : 0 ≤ c := by linarith
  set q := r * c ^ 2 with hq
  have q0 : 0 ≤ q := by positivity
  have witt_subspace_eq_lem_336 : q < 1 := lt_of_le_of_lt (by rw [hq]; nlinarith [mul_nonneg hr (sq_nonneg c)]) hrc
  let Res : Matrix κ κ A × Matrix κ κ A → Matrix κ κ A := fun w => U * (1 + w.1.map γ) - (1 + w.1) * (1 + w.2)
  let w : ℕ → Matrix κ κ A × Matrix κ κ A := fun n =>
    Nat.rec (0, 0) (fun _ w => (w.1 - (Res w).map g, w.2 + (Res w).map f)) n
  have abelianHeightsDef_260 : ∀ n, (w (n + 1)).1 = (w n).1 - (Res (w n)).map g := fun _ => rfl
  have complexAnalyticDef_38 : ∀ n, (w (n + 1)).2 = (w n).2 + (Res (w n)).map f := fun _ => rfl
  have sum_exists_of_lin_indep_lem : ∀ {δ : ℝ} {R : Matrix κ κ A}, MatrixLinearNs1586 δ R → MatrixLinearNs1586 (c * δ) (R.map f) ∧ MatrixLinearNs1586 (c * δ) (R.map g) := fun h =>
    ⟨fun i j => (matrix_eq_lem_224 _).trans (mul_le_mul_of_nonneg_left (h i j) c0), fun i j => (hgn _).trans (mul_le_mul_of_nonneg_left (h i j) c0)⟩
  have key : ∀ n, MatrixLinearNs1586 (r * q ^ n) (Res (w n)) ∧ MatrixLinearNs1586 (r * c) (w n).1 ∧ MatrixLinearNs1586 (r * c) (w n).2 ∧ (w n).2.map γ = (w n).2 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, mvpoly_poly_eq_lem_20 (by positivity), mvpoly_poly_eq_lem_20 (by positivity), ?_⟩
      · have : Res (w 0) = U - 1 := by
          show U * (1 + (0 : Matrix κ κ A).map γ) - (1 + 0) * (1 + 0) = _
          rw [Matrix.map_zero _ (map_zero γ)]; simp
        rw [this]; simpa using hU
      · exact Matrix.map_zero _ (map_zero γ)
    | succ n ih =>
      obtain ⟨a, b, d, e⟩ := ih
      set δ := r * q ^ n with hδ
      have δ0 : 0 ≤ δ := by positivity
      have h_step_hyp_30626 : δ ≤ r := by rw [hδ]; exact mul_le_of_le_one_right hr (pow_le_one₀ q0 witt_subspace_eq_lem_336.le)
      obtain ⟨x, y⟩ := sum_exists_of_lin_indep_lem a
      have h_le_hyp_6906 : c * δ ≤ r * c := by nlinarith
      have hR : Res (w n) = (Res (w n)).map f + (((Res (w n)).map g).map γ - (Res (w n)).map g) := by
        ext i j; exact hfg _
      refine ⟨?_, by rw [abelianHeightsDef_260]; exact core_arithmetic_prop_lem_12 b (mono y h_le_hyp_6906), by rw [complexAnalyticDef_38]; exact add d (mono x h_le_hyp_6906), ?_⟩
      · have : Res (w (n + 1)) = -((U - 1) * ((Res (w n)).map g).map γ) + (Res (w n)).map g * (w n).2
            - (w n).1 * (Res (w n)).map f + (Res (w n)).map g * (Res (w n)).map f := by
          have m : ((w n).1 - (Res (w n)).map g).map γ = (w n).1.map γ - ((Res (w n)).map g).map γ := by
            ext i j; simp
          have hR' : U * (1 + (w n).1.map γ) - (1 + (w n).1) * (1 + (w n).2) =
            (Res (w n)).map f + (((Res (w n)).map g).map γ - (Res (w n)).map g) := hR
          show U * (1 + (w (n + 1)).1.map γ) - (1 + (w (n + 1)).1) * (1 + (w (n + 1)).2) = _
          rw [abelianHeightsDef_260, complexAnalyticDef_38, m]
          generalize (Res (w n)).map f = X at *
          generalize ((Res (w n)).map g).map γ = Z at *
          generalize (Res (w n)).map g = Y at *
          have := sub_eq_iff_eq_add.1 hR'
          calc _ = U * (1 + (w n).1.map γ) - U * Z - (1 + ((w n).1 - Y)) * (1 + ((w n).2 + X)) := by noncomm_ring
            _ = _ := by rw [this]; noncomm_ring
        rw [this]
        have e1 : r * q ^ (n + 1) = r * c * (c * δ) := by rw [hδ, hq]; ring
        have p1 : 0 ≤ c * δ := by positivity
        have p2 : 0 ≤ r * c := by positivity
        rw [e1]
        refine add (core_arithmetic_prop_lem_12 (add (mvpoly_poly_eq_lem_14 ?_) ?_) (mul p2 p1 b x)) (mono (mul p1 p1 y x) (mul_le_mul_of_nonneg_right h_le_hyp_6906 p1))
        · exact mono (mul hr p1 hU (map γ (fun x => (hγ x).le) y)) (mul_le_mul_of_nonneg_right (by nlinarith) p1)
        · rw [mul_comm]; exact mul p1 p2 y d
      · rw [complexAnalyticDef_38]; ext i j
        have := congrFun (congrFun e i) j
        simp only [Matrix.map_apply, Matrix.add_apply, map_add] at this ⊢
        rw [this, hf]
  obtain ⟨V, hV⟩ := convexMeasureDef_2 (fun n => (w n).1) (C := c * r) witt_subspace_eq_lem_336 fun n => by
    rw [abelianHeightsDef_260, mul_assoc]; simpa using mvpoly_poly_eq_lem_14 (sum_exists_of_lin_indep_lem (key n).1).2
  obtain ⟨X, hX⟩ := convexMeasureDef_2 (fun n => (w n).2) (C := c * r) witt_subspace_eq_lem_336 fun n => by
    rw [complexAnalyticDef_38, mul_assoc]; simpa using (sum_exists_of_lin_indep_lem (key n).1).1
  have fx : X.map γ = X := tendsto_nhds_unique (matrix_le_lem_44 γ hγ hX) (by simpa only [(key _).2.2.2] using hX)
  have m1 : ∀ Y : Matrix κ κ A, (1 + Y).map γ = 1 + Y.map γ := fun Y => by
    rw [Matrix.map_add _ (map_add γ), Matrix.map_one _ (map_zero γ) (map_one γ)]
  refine ⟨1 + V, 1 + X, ?_, ?_, by rw [m1, fx], ?_⟩
  · simpa using core_arithmetic_prop_of_matrix_tendsto_lem hV tendsto_const_nhds (.of_forall fun n => (key n).2.1)
  · simpa using core_arithmetic_prop_of_matrix_tendsto_lem hX tendsto_const_nhds (.of_forall fun n => (key n).2.2.1)
  · have t : Tendsto (fun n => Res (w n)) atTop (𝓝 (U * (1 + V.map γ) - (1 + V) * (1 + X))) :=
      (((matrix_le_lem_44 γ hγ hV).const_add 1).const_mul U).sub ((hV.const_add 1).mul (hX.const_add 1))
    rw [m1, ← sub_eq_zero]
    exact det_deriv_eq_zero_lem fun ε e => mono (core_arithmetic_prop_of_matrix_tendsto_lem t (polynomial_rings_eq_lem_2166 q0 witt_subspace_eq_lem_336) (.of_forall fun n => (key n).1)) e.le
end PureShimura.MatrixLinearNs1454.X
