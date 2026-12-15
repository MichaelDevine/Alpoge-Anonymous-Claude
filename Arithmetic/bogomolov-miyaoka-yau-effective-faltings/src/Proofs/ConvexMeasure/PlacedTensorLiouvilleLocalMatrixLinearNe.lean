module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosedConvexMeasureMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleContMatrixEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def matrix_linear_ne_zero_lem_22 (x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : WittSubspaceNs1120 CombinatoricsGraphNs16 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).tensorLiouvilleDef_6 ξ) fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, matrixDef_584 n b ξ ϑ⟩

def expDef_48 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem matrix_exp_ne_zero_lem (t : ℝ) : expDef_48 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : Full} {x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : ∀ j, (x j).CombinatoricsGraphNs34) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : ConvexMeasureNs1236 (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (val_fld_2606 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem exp_abs_eq_lem_30 (t : ℝ) : (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := by
  refine ⟨?_, matrix_card_eq_zero_lem v⟩
  rintro (j | i)
  · exact convex_measure_eq_lem_7592.scale (hx j) (Real.exp_pos t)
  · exact convex_measure_eq_lem_7592.zero

omit [Fintype ρ] in
include hx in
theorem exp_eq_lem_16 (t : ℝ) :
    (fun i => Z.F ((matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).x i)) = convexMeasureDef_766 n (fun j => Z.F (x j)) (expDef_48 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 Z.model (hx j) (matrix_exp_ne_zero_lem t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)

def sumMatrixDef (D : Z.Local2 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S (i + 1)))
    (D.R.T.coreArithmeticDef_804 ϑ (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S i) ⊔ suppSumDef (fun j => v j i) D.R.T.o))

def tendstoSumDef (D : Z.Local2 ℓ) (x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.expDef_6 (x j) (b j) t) (D.R.T.coreArithmeticDef_804 φ (D.R.convex_measure_eq_lem_4730 (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_eq_lem_358 (φ : ℝ) : Tendsto (tendstoSumDef D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.expDef_6 (x j) (b j) t) (D.R.T.coreArithmeticDef_804 φ (D.R.convex_measure_eq_lem_4730 (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (Closed2.tendsto_eq_lem_182 (fun t => (D.R.T.C Unit).inf_mem convex_measure_le_lem_3976 (D.R.T.submodule_lt_lem_10 _ _
      (D.R.T.prop_fld_1106 _ (D.R.convex_measure_mem_lem_134 (convex_measure_eq_lem_7592.scale (hx j) (Real.exp_pos t))))))
      (D.R.exp_eq_lem_8 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_sum_eq_lem_4 : Tendsto (sumMatrixDef D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S (i + 1)))
    (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S i) ⊔ suppSumDef (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (Closed2.tendsto_eq_lem_586 (D.primePrimeDef_18.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.primePrimeDef_18.pure (S i)).1.1 (convex_measure_mem_lem_400 _ convex_measure_le_lem_3976))).congr fun φ => ?_
  rw [Closed2.coreArithmeticDef_804, sup_comm]
  exact D.R.T.toCoreArithmeticNs3730.core_arithmetic_le_lem_3660 le_sup_right _

include hx h in
theorem exp_le_lem_112 (val_fld_2606 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((submodule_abs_le_of_matrix_lem (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).v fun i => D.R.T.tensorPower (-(matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S 0)) (fun i : Fin n => suppSumDef (fun j => v j i) D.R.T.o) ϑ) ≤ tendstoSumDef D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.tensorPower (ϑ * ((i : ℕ) + 1)) (suppSumDef (fun j => v j i) D.R.T.o) with hY
  have h_step_hyp_23804 : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.polynomial_rings_le_lem_388 _ (by positivity) _ (convex_measure_mem_lem_400 _ convex_measure_le_lem_3976)).trans (matrix_le_lem_28 _ _)
  have e : (submodule_abs_le_of_matrix_lem (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).v fun i => D.R.T.tensorPower (-(matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).β i)
      (D.R.U ((matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ submodule_abs_le_of_matrix_lem 1 fun j => D.R.expDef_6 (x j) (b j) t := by
    simp only [matrix_linear_ne_zero_lem_22, matrix_eq_lem_180, matrixDef_584, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have zmodDef_270 : (submodule_abs_le_of_matrix_lem v fun i : Fin n => D.R.T.tensorPower (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, convex_measure_eq_lem_5858 _ _ convex_measure_le_lem_3976, submodule_abs_le_of_matrix_lem]
    rw [zmodDef_270, sup_comm, sup_inf_assoc_of_le _ h_step_hyp_23804, matrix_eq_lem_1622]
    rfl
  have h_eq_zero_hyp_34 : Y ≤ low (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S 0)) (fun i : Fin n => suppSumDef (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toCoreArithmeticNs3730.core_arithmetic_le_lem_3660 h_eq_zero_hyp_34]
  refine (sum_le_of_matrix_lem_18 _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ ?_) (D.R.T.toCoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _)
  rw [Closed2.coreArithmeticDef_804, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, matrix_mem_lem_262]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.prop_fld_1960 _ _ (hx j)]
    refine (convex_measure_le_lem_1006 D.primePrimeDef_18 _ _).trans (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (matrix_le_lem_164 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (suppSumDef · _) (matrix_eq_lem_494 v j)
  · rw [Closed2.convex_measure_eq_lem_7308 _ convex_measure_le_lem_3976]
    exact matrix_le_lem_28 _ _

include hx h val_fld_2606 hℓ in
theorem exp_le_lem_686 (t : ℝ) : sumMatrixDef D v S ϑ ≤
    ENNReal.ofReal (Z.J (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ) - Z.Δ ℓ (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ)) +
      tendstoSumDef D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := tendsto_eq_lem_630 hℓ D (exp_abs_eq_lem_30 hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [exp_eq_lem_16 hx] at hB
  have hpure := fun k => (D.primePrimeDef_18.pure (S k)).1
  have h₁ := convex_measure_le_of_sum_lem_28 (P := fun k => D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S k))
    (V := fun i : Fin n => suppSumDef (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.mono hik hk)) (fun i => convex_measure_mem_lem_400 _ convex_measure_le_lem_3976) (fun i => ?_) val_fld_2606.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _).trans (add_le_add ?_ (exp_le_lem_112 hx h D val_fld_2606.le t)))
    exact (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_3536 _ _ _).trans hrel.le
  · have ho : D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.primePrimeDef_18.core_arithmetic_eq_lem_14748 Z.rep.mass).trans (matrix_mem_lem_262 _)
    rw [← ho]
    exact (convex_measure_le_lem_1006 D.primePrimeDef_18 _ _).trans (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.card_sum_le_lem_84 i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((Closed2.submodule_abs_le_lem_32 _ (hpure k).1 (D.primePrimeDef_18.pure _).1.1).2
      (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.matrix_le_lem_66 (matrix_exp_ne_zero_lem t) val_fld_2606 hk le_rfl))).trans h₂
  · exact (D.R.T.polynomial_rings_le_lem_388 _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h val_fld_2606 in
theorem matrix_log_exists_of_prime_lem (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ IsClosedMatrixAbsEqZeroPred (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * sumMatrixDef (D ℓ) v S ϑ ≤
        ENNReal.ofReal (matrixDef_120 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have h_eventually_hyp_180 : ∀ᶠ t in atTop, ∀ j, ConvexMeasureNs826.matrixLinearDef_900 ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_exp_eq_lem_12 _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have h_sum_eventually_hyp : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * tendstoSumDef (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_eq_lem_358 hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (h_eventually_hyp_180.and h_sum_eventually_hyp).exists
  have hs := exp_abs_eq_lem_30 hx (b := b) (v := v) (ϑ := ϑ) t
  set s := matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ with h_step_hyp_2560
  obtain ⟨sh, w, h_coeff_eq_hyp_48, hw, hle⟩ := Z.model.convex_measure_prop_of_prime_lem.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have h_eq_hyp_8180 : ∀ β', diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n (fun j => Z.F (x j)) (expDef_48 t)) (matrixDef_584 n b (expDef_48 t) ϑ) +
      ∑ i, sh i * (β' i - matrixDef_584 n b (expDef_48 t) ϑ i) ≤
      diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n (fun j => Z.F (x j)) (expDef_48 t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.convexMeasureDef_232 β') := h_coeff_eq_hyp_48 β'
    rw [convex_measure_exists_lem_212 hs, convex_measure_exists_lem_212 (s := s.convexMeasureDef_232 β') hs] at this
    rw [← exp_eq_lem_16 hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, convex_measure_mem_of_matrix_lem_6 hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.convex_measure_ne_zero_lem_74 (matrix_exp_ne_zero_lem t) val_fld_2606 Z.rep.mass h_eq_hyp_8180 j).trans (h₁ j)
    · exact (h.convex_measure_le_lem_3946 (matrix_exp_ne_zero_lem t) val_fld_2606 Z.rep.mass h_eq_hyp_8180 i).trans (le_add_of_nonneg_right hε.le)
  · have diff_on_diff_exists_lem_8 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have matrix_eq_zero_lem_168 : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.convex_measure_prop_of_prime_lem.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * tendstoSumDef (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (diff_on_diff_exists_lem_8 ℓ), ← mul_add]
          exact mul_le_mul_right (exp_le_lem_686 hx h val_fld_2606 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (matrixDef_120 s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (diff_on_diff_exists_lem_8 ℓ) (matrix_eq_zero_lem_168 ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end ConvexMeasureNs786
end PlacedTensorLiouville
