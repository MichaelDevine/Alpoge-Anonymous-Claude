module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleClosedConvexMeasureMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleContMatrixEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def matrix_linear_ne_zero_lem_22 (x : ρ → ConvexMeasureNs406 CombinatoricsGraphNs16) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    WittSubspaceNs1120 CombinatoricsGraphNs16 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).tensorLiouvilleDef_6 ξ) fun _ => ConvexMeasureNs406.mvpoly_poly_eq_lem_20, matrixDef_584 n b ξ ϑ⟩

def expDef_48 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem matrix_exp_ne_zero_lem (t : ℝ) : expDef_48 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem convex_measure_le_lem_3262 {T : Closed2} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toCoreArithmeticNs3730.matrix_linear_le_lem_34 ?_) (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem convex_measure_eq_lem_6756 {T : Closed2} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.coreArithmeticDef_804 φ A) (T.coreArithmeticDef_804 φ B) = T.rel A (T.coreArithmeticDef_804 φ B) := by
  rw [Closed2.coreArithmeticDef_804, sup_comm]
  exact T.toCoreArithmeticNs3730.core_arithmetic_le_lem_3660 (le_sup_right : _ ≤ B ⊔ _) A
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
  unfold tendstoSumDef
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (Closed2.tendsto_eq_lem_182 (fun t => (D.R.T.C Unit).inf_mem convex_measure_le_lem_3976
      (D.R.T.submodule_lt_lem_10 _ _ (D.R.mem _ (convex_measure_eq_lem_7592.scale (hx j) (Real.exp_pos t)))))
      (D.R.exp_eq_lem_8 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem tendsto_sum_eq_lem_4 : Tendsto (sumMatrixDef D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S (i + 1)))
    (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S i) ⊔ suppSumDef (fun j => v j i) D.R.T.o))) := by
  unfold sumMatrixDef
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (Closed2.tendsto_eq_lem_586 (D.primePrimeDef_18.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.primePrimeDef_18.pure _).1.1
    (convex_measure_mem_lem_400 _ convex_measure_le_lem_3976))).congr fun φ => convex_measure_eq_lem_6756 φ _ _
include hx h in
theorem exp_le_lem_112 (val_fld_2606 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((submodule_abs_le_of_matrix_lem (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.tensorPower (-(matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S 0)) (fun i : Fin n => suppSumDef (fun j => v j i) D.R.T.o) ϑ) ≤
        tendstoSumDef D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := convex_measure_le_lem_3976
  set A₁ := submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.tensorPower (Real.exp t * b j) (D.R.U ((x j).tensorLiouvilleDef_6 (Real.exp t))) with hA₁
  set A₂ := submodule_abs_le_of_matrix_lem v fun i : Fin n => D.R.T.tensorPower (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S 0)) (fun i : Fin n => suppSumDef (fun j => v j i) D.R.T.o) ϑ
  have h_le_hyp_154 : A₂ ≤ D.R.T.o.pow ρ := matrix_linear_le_lem fun i => (matrix_le_lem_28 _ _).trans
    ((Closed2.convex_measure_eq_lem_7308 _ ho).symm.le.trans (D.R.T.polynomial_rings_le_lem_388 _ (by positivity) _ Closed2.convex_measure_le_lem_3976))
  have h_le_hyp_3622 : A₂ ≤ L := matrix_linear_le_lem fun i => by
    rw [← convex_measure_eq_lem_5858 _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (matrix_eq_lem_180 _ _ _).trans ?_
        simp only [hA₁, hA₂, matrix_linear_ne_zero_lem_22, matrixDef_584, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ h_le_hyp_154, sup_comm])) _).trans
          (matrix_sum_le_lem_8 _ _ _ _)
    _ = D.R.T.rel (submodule_abs_le_of_matrix_lem 1 fun j => D.R.expDef_6 (x j) (b j) t) L := by
        rw [D.R.T.convex_measure_eq_zero_lem_766 h_le_hyp_3622, add_zero, hA₁, matrix_eq_lem_1622]
        rfl
    _ ≤ _ := (sum_le_of_matrix_lem_18 _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ ?_).trans
          ((D.R.T.toCoreArithmeticNs3730.core_arithmetic_eq_of_matrix_lem_388 _ _ _).trans_le
            (D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ le_sup_left))
        rw [Closed2.coreArithmeticDef_804, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.prop_fld_1960 _ _ (hx j)]
          refine (convex_measure_le_lem_1006 D.primePrimeDef_18 (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            matrix_le_lem_164 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [Closed2.matrix_mem_lem_262, Closed2.convex_measure_eq_lem_7308 _ ho]
          exact matrix_le_lem_28 _ _)
include hx h val_fld_2606 hℓ in
theorem exp_le_lem_686 (t : ℝ) : sumMatrixDef D v S ϑ ≤
    ENNReal.ofReal (Z.J (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ) - Z.Δ ℓ (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ)) +
      tendstoSumDef D x b (ϑ * (n + 1)) t := by
  have hs : (matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ).CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := exp_abs_eq_lem_30 hx t
  obtain ⟨B, mvpoly_poly_ideal_exists_lem_42, hB⟩ := tendsto_eq_lem_630 hℓ D hs
  rw [exp_eq_lem_16 hx t] at mvpoly_poly_ideal_exists_lem_42
  have h_step_hyp_40868 : ∀ k, D.R.T.ConvexMeasureNs26 (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S k)) := fun k => (D.primePrimeDef_18.pure _).1
  have h_dvd_hyp_170 : ∀ i : Fin n, suppSumDef (fun j => v j i) D.R.T.o ≤ D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S (i + 1)) := fun i => by
    rw [← matrix_mem_lem_262 D.R.T.o, ← D.primePrimeDef_18.core_arithmetic_eq_lem_14748 Z.rep.mass]
    exact (convex_measure_le_lem_1006 D.primePrimeDef_18 _ _).trans (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.card_sum_le_lem_84 i))
  have hB' : ∀ k ≤ n, D.R.T.tensorPower (ϑ * k) (D.primePrimeDef_18.IsPolynomialRingsExistsPred102 (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.polynomial_rings_le_lem_388 _ hk₀ _ (h_step_hyp_40868 k).1).trans (h_step_hyp_40868 k).2.1)
    have hk₁ := mvpoly_poly_ideal_exists_lem_42 (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((Closed2.submodule_abs_le_lem_32 _ (h_step_hyp_40868 k).1 (D.primePrimeDef_18.pure _).1.1).2
      (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.matrix_le_lem_66 (matrix_exp_ne_zero_lem t) val_fld_2606 hk le_rfl))) hk₁
  have hle := convex_measure_le_of_sum_lem_28 h_step_hyp_40868 (fun i k hik hk => D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone (h.mono hik hk))
    (fun _ => convex_measure_mem_lem_400 _ convex_measure_le_lem_3976) h_dvd_hyp_170 val_fld_2606.le hB'
  exact hle.trans ((D.R.T.toCoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _).trans
    (add_le_add ((convex_measure_le_lem_3262 _ _ _).trans hB.le) (exp_le_lem_112 (D := D) hx h val_fld_2606.le t)))
end Local

include hx h val_fld_2606 in
theorem matrix_log_exists_of_prime_lem (D : ∀ ℓ : Nat.Primes, Z.Local2 ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ IsClosedMatrixAbsEqZeroPred (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * sumMatrixDef (D ℓ) v S ϑ ≤
        ENNReal.ofReal (matrixDef_120 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have h_eventually_hyp_180 := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (tendsto_eq_lem_358 (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (h_eventually_hyp_180.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (tendsto_exp_eq_lem_12 (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := matrix_linear_ne_zero_lem_22 x b v (Real.exp t) ϑ
  have hs : s.CoreArithmeticModelNs ConvexMeasureNs406.CombinatoricsGraphNs34 := exp_abs_eq_lem_30 hx t
  obtain ⟨sh, w, h_coeff_eq_hyp_48, hw, h_tendsto_hyp_12⟩ := Z.model.convex_measure_prop_of_prime_lem.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have h_eq_hyp_8180 : ∀ β', diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n (fun j => Z.F (x j)) (expDef_48 t))
      (matrixDef_584 n b (expDef_48 t) ϑ) + ∑ i, sh i * (β' i - matrixDef_584 n b (expDef_48 t) ϑ i) ≤
        diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n (fun j => Z.F (x j)) (expDef_48 t)) β' := fun β' => by
    have e := h_coeff_eq_hyp_48 β'
    dsimp only at e
    rw [convex_measure_exists_lem_212 hs, convex_measure_exists_lem_212 (s := s.convexMeasureDef_232 β') hs] at e
    rw [← exp_eq_lem_16 hx t]
    exact e
  refine ⟨w, convex_measure_mem_of_matrix_lem_6 hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.convex_measure_ne_zero_lem_74 (matrix_exp_ne_zero_lem t) val_fld_2606 Z.rep.mass h_eq_hyp_8180 j).trans (ht₂ j).le
    · exact (h.convex_measure_le_lem_3946 (matrix_exp_ne_zero_lem t) val_fld_2606 Z.rep.mass h_eq_hyp_8180 i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * tendstoSumDef (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.convex_measure_prop_of_prime_lem.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact exp_le_lem_686 (D := D ℓ) hx h val_fld_2606 ℓ.2 t
    _ ≤ ENNReal.ofReal (matrixDef_120 _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            h_tendsto_hyp_12)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end ConvexMeasureNs786
end PlacedTensorLiouville
