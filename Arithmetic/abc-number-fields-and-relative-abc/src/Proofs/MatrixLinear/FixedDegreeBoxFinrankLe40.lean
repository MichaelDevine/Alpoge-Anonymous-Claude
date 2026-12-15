import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2
import Proofs.MatrixLinear.Subspace2ComplexAnalyticMem

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.AllDegreesForm (finrankLogDef_14 discrFinrankLogDef_4)
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798)
open Fintype (card)
open scoped Classical

namespace MatrixLinearNs2820

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem finrank_le_lem_40 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h1 := Real.log_nonneg hd
  have h2 := div_nonneg (Real.log_nonneg hD) (by positivity : (0 : ℝ) ≤ finrank ℚ F)
  simp only [Arithmetic2.AllDegreesForm.finrankLogDef_14, Arithmetic2.AllDegreesForm.discrFinrankLogDef_4]
  linarith

omit [NumberField F] [Fintype ι] [DecidableEq ι] in
theorem inf_place_matrix_le_lem (M : Matrix ι (Fin n) F) (z : Fin n → F) : 0 ≤ infPlaceFinPlaceMatrixDef M z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _

omit [NumberField F] in
theorem matrix_linear_le_of_inf_place_matrix_lem_4 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) :
    0 ≤ infPlaceAbsInfPlaceDef G z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun _ => AbsoluteValue.nonneg w.1 _

theorem matrix_linear_le_of_inf_place_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F)
    (w : InfinitePlace F) (r : Fin n) : w ((G w *ᵥ z) r) ≤ infPlaceAbsInfPlaceDef G z :=
  (le_ciSup (f := fun r => w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) r).trans
    (le_ciSup (f := fun w => ⨆ r, w ((G w *ᵥ z) r)) (Finite.bddAbove_range _) w)

omit [NumberField F] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_le_of_inf_place_matrix_lem_2 (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (z : Fin n → F) (hb : ∀ (w : InfinitePlace F) l, w ((M *ᵥ z) l) ≤ infPlaceFinPlaceMatrixDef M z) :
    infPlaceAbsInfPlaceDef (fun w => M.submatrix (τ w) id) z ≤ infPlaceFinPlaceMatrixDef M z :=
  Real.iSup_le (fun w => Real.iSup_le (fun r => hb w (τ w r)) (inf_place_matrix_le_lem M z))
    (inf_place_matrix_le_lem M z)

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_le_of_inf_place_matrix_lem_6 (M : Matrix ι (Fin n) F) (τ : InfinitePlace F → Fin n → ι)
    (hc : ∀ (w : InfinitePlace F) l, ∃ c : Fin n → F, (∀ r, w.1 (c r) ≤ 1) ∧
      ∀ k, M l k = ∑ r, c r * M (τ w r) k) (z : Fin n → F) :
    infPlaceFinPlaceMatrixDef M z ≤ n * infPlaceAbsInfPlaceDef (fun w => M.submatrix (τ w) id) z := by
  have h0 : 0 ≤ (n : ℝ) * infPlaceAbsInfPlaceDef (fun w => M.submatrix (τ w) id) z :=
    mul_nonneg (Nat.cast_nonneg _) (matrix_linear_le_of_inf_place_matrix_lem_4 _ z)
  refine Real.iSup_le (fun w => Real.iSup_le (fun l => ?_) h0) h0
  obtain ⟨c, hc1, hcM⟩ := hc w l
  have key : (M *ᵥ z) l = ∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, hcM, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
  calc w ((M *ᵥ z) l) = w.1 (∑ r, c r * ((M.submatrix (τ w) id) *ᵥ z) r) := by rw [key]; rfl
    _ ≤ ∑ r, w.1 (c r * ((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.sum_le _ _ _
    _ ≤ ∑ _r : Fin n, infPlaceAbsInfPlaceDef (fun w => M.submatrix (τ w) id) z := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [AbsoluteValue.map_mul]
        have h1 := matrix_linear_le_of_inf_place_matrix_lem (fun w => M.submatrix (τ w) id) z w r
        have h2 : 0 ≤ w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := AbsoluteValue.nonneg _ _
        calc w.1 (c r) * w.1 (((M.submatrix (τ w) id) *ᵥ z) r)
            ≤ 1 * w.1 (((M.submatrix (τ w) id) *ᵥ z) r) := mul_le_mul_of_nonneg_right (hc1 r) h2
          _ ≤ _ := by rw [one_mul]; exact h1
    _ = _ := by simp

theorem submodule_abs_lt_lem_8 {k k' : Fin n} (h : k ≤ k') :
    (Pi.single k' 1 : Fin n → F) ∉
      Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) := by
  intro hmem
  have hle : Submodule.span F ((fun j => (Pi.single j 1 : Fin n → F)) '' {j | j < k}) ≤
      LinearMap.ker (LinearMap.proj k' : (Fin n → F) →ₗ[F] F) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have coeff_ne_zero_of_val_lem : k' ≠ j := (lt_of_lt_of_le hj h).ne'
    simp [coeff_ne_zero_of_val_lem]
  have := hle hmem
  simp at this

omit [DecidableEq ι] in
theorem inf_place_finrank_prop_of_fin_place_lem (M : Matrix ι (Fin 0) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ)
    (hT : ∀ w ∈ T, ∀ τ : Fin 0 → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w))
    (hI : ∀ (w : InfinitePlace F) (τ : Fin 0 → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) :
    finrank ℚ F * ∑ k, Real.log (infPlaceFinPlaceMatrixDef M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F) := by
  have h1 : 0 ≤ ∑ w ∈ T, o w := Finset.sum_nonneg fun w hw => by
    have := hT w hw Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact this
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * o' w := Finset.sum_nonneg fun w _ => by
    have := hI w Fin.elim0
    rw [Matrix.det_isEmpty, map_one, Real.one_le_exp_iff] at this
    exact mul_nonneg (Nat.cast_nonneg _) this
  have h3 : 0 ≤ (finrank ℚ F : ℝ) * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F) := by
    have := finrank_le_lem_40 F
    positivity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  linarith

end MatrixLinearNs2820

open MatrixLinearNs2820 in
theorem abs_eq_lem_254 : MatrixLinearNs2820 := by
  intro h_step_hyp_17684 h_step_hyp_55644 h_step_hyp_48164 h_step_hyp_29370 h_step_hyp_31524 h_step_hyp_43784 F ι _ _ _ _ n M Φ S hS hU T o o' hT hI
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact inf_place_finrank_prop_of_fin_place_lem M Φ T o o' hT hI
  have hinj := hS.1
  obtain ⟨τ₀, h_step_hyp_15398⟩ := h_step_hyp_55644 F ι n M hinj
  have h_inj_hyp_190 : Function.Injective τ₀ := by
    intro r r' h
    by_contra coeff_ne_zero_of_val_lem
    exact h_step_hyp_15398 (Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext k; simp [h]))
  have hnm : n ≤ card ι := by simpa using Fintype.card_le_of_injective τ₀ h_inj_hyp_190
  choose τ h_matrix_det_ne_zero_hyp _ h_eq_hyp_2388 using fun w : InfinitePlace F => h_step_hyp_48164 F ι w.1 n M ⟨τ₀, h_step_hyp_15398⟩
  set G : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => M.submatrix (τ w) id
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : ∀ k : Fin n, 0 < infPlaceFinPlaceMatrixDef M (Pi.single k 1) := fun k =>
    (h_step_hyp_17684 F ι n M _).2 hinj (by intro h; simpa using congr_fun h k)
  set lam : Fin n → ℝ := fun k => infPlaceFinPlaceMatrixDef M (Pi.single k 1) / n with val_fld_4140
  have hmono : Monotone lam := fun k k' h =>
    div_le_div_of_nonneg_right ((hU k).2 _ (hU k').1 (submodule_abs_lt_lem_8 h)) hnR.le
  have h_le_hyp_11608 : ∀ k, 0 ≤ lam k := fun k => div_nonneg (inf_place_matrix_le_lem _ _) hnR.le
  have h_mem_hyp_2706 : ∀ k, ∀ z ∈ coreArithmeticDef_724 M Φ,
      z ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {i | i < k}) →
      lam k ≤ infPlaceAbsInfPlaceDef G z := fun k z hz hns => by
    have h1 := (hU k).2 z hz hns
    have h2 := matrix_linear_le_of_inf_place_matrix_lem_6 M τ h_eq_hyp_2388 z
    simp only [val_fld_4140]
    rw [div_le_iff₀ hnR]
    linarith
  obtain ⟨L, _, _, hL, hcov⟩ := h_step_hyp_31524 F ι n M Φ S hS (fun k => (hU k).1) T o hT
  have matrixLinearDef_1242 : LinearIndependent F (fun k : Fin n => (Pi.single k 1 : Fin n → F)) := by
    convert (Pi.basisFun F (Fin n)).linearIndependent using 1
    funext k
    exact (Pi.basisFun_apply F (Fin n) k).symm
  have prod_prop_lem := h_step_hyp_29370 F n (coreArithmeticDef_724 M Φ) G (fun k => Pi.single k 1) lam L hn h_matrix_det_ne_zero_hyp matrixLinearDef_1242
    hmono h_le_hyp_11608 h_mem_hyp_2706 hL
  set c : ℝ := 2 * n * n * 2 ^ n with hc
  have hc0 : 0 < c := by positivity
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, lam k / (2 * n * 2 ^ n) = (∏ k, infPlaceFinPlaceMatrixDef M (Pi.single k 1)) / c ^ n := by
    have h : ∀ k, lam k / (2 * n * 2 ^ n) = infPlaceFinPlaceMatrixDef M (Pi.single k 1) / c := fun k => by
      simp only [val_fld_4140, hc]
      rw [div_div]
      congr 1
      ring
    simp only [h, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP : 0 < ∏ k, infPlaceFinPlaceMatrixDef M (Pi.single k 1) := Finset.prod_pos fun k _ => hpos k
  have diff_det_eq_of_matrix_lem_6 : ∏ w : InfinitePlace F, w (G w).det ^ w.mult ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _)
      fun w _ => ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (hI w (τ w)) _
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  have hD : 0 < Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w) := by positivity
  have h_eq_hyp_1326 : ((∏ k, infPlaceFinPlaceMatrixDef M (Pi.single k 1)) / c ^ n) ^ finrank ℚ F ≤
      Real.exp (∑ w : InfinitePlace F, w.mult * o' w) *
        (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) := by
    rw [← mvpoly_poly_tot_deg_le_lem_206]
    refine prod_prop_lem.trans ?_
    have hA : 0 ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult :=
      Finset.prod_nonneg fun w _ => pow_nonneg (AbsoluteValue.nonneg w.1 _) _
    calc _ ≤ (∏ w : InfinitePlace F, w (G w).det ^ w.mult) *
          (Real.sqrt |(discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)) :=
          mul_le_mul_of_nonneg_left hcov hA
      _ ≤ _ := mul_le_mul_of_nonneg_right diff_det_eq_of_matrix_lem_6 hD.le
  have diff_on_diff_exists_lem_8 := Real.log_le_log (pow_pos (div_pos hP (pow_pos hc0 _)) _) h_eq_hyp_1326
  rw [Real.log_pow, Real.log_div hP.ne' (pow_pos hc0 _).ne', Real.log_pow,
    Real.log_prod (fun k _ => (hpos k).ne'), Real.log_mul (Real.exp_pos _).ne' hD.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_pow, Real.log_sqrt (abs_nonneg _)] at diff_on_diff_exists_lem_8
  have h_sum_hyp_8 := h_step_hyp_43784 F n (card ι) hn hnm
  rw [← hc] at h_sum_hyp_8
  have e1 : (finrank ℚ F : ℝ) * (∑ k, Real.log (infPlaceFinPlaceMatrixDef M (Pi.single k 1)) - n * Real.log c) =
      finrank ℚ F * ∑ k, Real.log (infPlaceFinPlaceMatrixDef M (Pi.single k 1)) -
        finrank ℚ F * n * Real.log c := by ring
  have e2 : (n : ℝ) * (Real.log |(discr F : ℝ)| / 2) = n / 2 * Real.log |(discr F : ℝ)| := by ring
  linarith

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix Finset MeasureTheory
open Arithmetic2.Roth.Subspace2 (wittSubspaceDef_798)
open scoped Classical

namespace MatrixLinearBoxNs2

section Box
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_eq_of_det_lem_16 (Ψ : Matrix ι ι ℝ) (diff_det_eq_of_matrix_lem_6 : Ψ.det = 0) (ρ : ι → ℝ)
    (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) = ⊤ := by
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hopen : IsOpen s :=
    (isOpen_set_pi Set.finite_univ fun p _ => isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional _)
  have h0 : (0 : ι → ℝ) ∈ s := by
    simp only [hs, Set.mem_preimage, map_zero, Set.mem_pi, Set.mem_univ, Pi.zero_apply,
      Set.mem_Ioo, true_implies]
    exact fun p => ⟨neg_lt_zero.2 (hρ p), hρ p⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have h_eq_hyp_8526 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 abs_sum_le_lem_246
  set u : ι → ℝ := (3 * δ / ‖v‖) • v with hu
  have h_nat_deg_hyp_74 : ‖u‖ = 3 * δ := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h_eq_hyp_8526]
  have h_mem_hyp_1206 : ∀ k : ℕ, Matrix.toLin' Ψ ((k : ℝ) • u) = 0 := by
    intro k
    rw [Matrix.toLin'_apply, hu, smul_smul, Matrix.mulVec_smul, core_arithmetic_eq_lem_15176, smul_zero]
  have hsub : (⋃ k : ℕ, Metric.ball ((k : ℝ) • u) δ) ⊆ s := by
    intro y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    have hy' : y - (k : ℝ) • u ∈ s := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
      exact hk)
    have he : Matrix.toLin' Ψ (y - (k : ℝ) • u) = Matrix.toLin' Ψ y := by
      rw [map_sub, h_mem_hyp_1206, sub_zero]
    simpa only [hs, Set.mem_preimage, he] using hy'
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Metric.ball ((k : ℝ) • u) δ) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, ← sub_smul, norm_smul, h_nat_deg_hyp_74, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith
  refine eq_top_mono (measure_mono hsub) ?_
  rw [measure_iUnion hdisj fun _ => measurableSet_ball]
  simp only [Measure.addHaar_ball_center]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (Metric.measure_ball_pos volume 0 hδ).ne'

theorem det_ne_zero_of_submodule_matrix_lem_2 (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ψ : Matrix ι ι ℝ) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0) : Ψ.det ≠ 0 := by
  intro diff_det_eq_of_matrix_lem_6
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have h_step_hyp_35148 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' Ψ)
  have hlt : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, matrix_eq_of_det_lem_16 Ψ diff_det_eq_of_matrix_lem_6 ρ hρ]
    exact ENNReal.mul_lt_top h_step_hyp_35148.lt_top (ENNReal.pow_lt_top (by simp))
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hlt
  apply hx0
  have prod_prop_lem : ∀ p, |(Ψ *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 prod_prop_lem)

end Box

section Field
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def matrixInfPlaceMatrixDef_2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (w : InfinitePlace F) :
    Matrix (Fin n) (Fin n) ℂ :=
  (G w).map w.embedding

def infPlaceMatrixDef_6 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F)
    (w : InfinitePlace F) : Equiv.Perm (Fin n) :=
  Classical.choose (Arithmetic2.Roth.Subspace2.abs_eq_lem_998 n (matrixInfPlaceMatrixDef_2 G w)
    fun i j => w.embedding (x i j))

theorem norm_eq_of_inf_place_matrix_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (w : InfinitePlace F) (z : Fin n → F) (r : Fin n) :
    ‖(matrixInfPlaceMatrixDef_2 G w *ᵥ fun l => w.embedding (z l)) r‖ = w ((G w *ᵥ z) r) := by
  have h : (matrixInfPlaceMatrixDef_2 G w *ᵥ fun l => w.embedding (z l)) r = w.embedding ((G w *ᵥ z) r) := by
    simp only [matrixInfPlaceMatrixDef_2, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rw [h, InfinitePlace.norm_embedding_eq]

theorem submodule_abs_lt_of_inf_place_lin_indep_lem (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (x : Fin n → Fin n → F) (hx : LinearIndependent F x) (lam : Fin n → ℝ) (hmono : Monotone lam)
    (val_fld_4140 : ∀ k, 0 ≤ lam k) (z : Fin n → F) (h_step_hyp_21172 : z ≠ 0)
    (prod_prop_lem : ∀ (w : InfinitePlace F) i, w ((G w *ᵥ z) (infPlaceMatrixDef_6 G x w i)) < lam i / (n * 2 ^ n)) :
    ∃ m : Fin n, z ∉ Submodule.span F (x '' {i | i < m}) ∧ infPlaceAbsInfPlaceDef G z < lam m := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact h_step_hyp_21172 (funext fun i => i.elim0)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let artin_galois_eq_lem_2998 : Module.Basis (Fin n) F (Fin n → F) :=
    basisOfLinearIndependentOfCardEqFinrank hx (by simp)
  have hbx : ⇑artin_galois_eq_lem_2998 = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := artin_galois_eq_lem_2998.repr z with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => h_step_hyp_21172 (by
    have := artin_galois_eq_lem_2998.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 matrix_linear_exists_lem_1318
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have h_mem_hyp_44 : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have h_submodule_hyp_30 : z ∉ Submodule.span F (x '' {i | i < m}) := by
    rw [← hbx, Module.Basis.mem_span_image]
    intro h
    exact lt_irrefl m (h (Finsupp.mem_support_iff.2 htm))
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have h_log_height_finrank_le_hyp : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (artin_galois_eq_lem_2998.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have core_arithmetic_eq_lem_7230 : ∀ (w : InfinitePlace F) j, w ((G w *ᵥ z) j) < lam m := by
    intro w j
    set π := infPlaceMatrixDef_6 G x w with hπ
    have hspec := Classical.choose_spec (Arithmetic2.Roth.Subspace2.abs_eq_lem_998 n
      (matrixInfPlaceMatrixDef_2 G w) fun i j => w.embedding (x i j))
    set U := matrixInfPlaceMatrixDef_2 G w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h_log_height_finrank_le_hyp, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [h_mem_hyp_44 i (Fin.lt_def.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, norm_eq_of_inf_place_matrix_lem]
      calc _ < lam i / (n * 2 ^ n) := prod_prop_lem w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono hi) hc.le
    have h_step_hyp_6654 : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by simp only [Nat.lt_add_one, ↓reduceIte]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have h_eq_hyp_8264 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left h_step_hyp_6654 (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push Not at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self (val_fld_4140 m) hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, norm_eq_of_inf_place_matrix_lem] at h
  refine ⟨m, h_submodule_hyp_30, ?_⟩
  unfold infPlaceAbsInfPlaceDef
  obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace F =>
    ⨆ r : Fin n, w ((G w *ᵥ z) r))
  rw [← hw₀]
  obtain ⟨j₀, prop_fld_236⟩ := exists_eq_ciSup_of_finite (f := fun r : Fin n => w₀ ((G w₀ *ᵥ z) r))
  rw [← prop_fld_236]
  exact core_arithmetic_eq_lem_7230 w₀ j₀

theorem finrank_card_eq_lem_2 : Fintype.card (mixedEmbedding.index F) = Module.finrank ℚ F := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F),
    NumberField.mixedEmbedding.finrank (K := F)]

end Field

end MatrixLinearBoxNs2

open MatrixLinearBoxNs2 in
theorem matrix_linear_exists_lem_676 : MatrixLinearBoxNs2 := by
  intro h_le_hyp_9956 F _ _ n Λ G x lam L _ _ hn hG hx hmono val_fld_4140 polynomial_rings_le_of_mvpoly_poly_lem_152 hL
  by_cases h0 : ∃ k, lam k = 0
  · obtain ⟨k, hk⟩ := h0
    have hp : ∏ k, lam k / (2 * n * 2 ^ n) = 0 := prod_eq_zero (mem_univ k) (by simp [hk])
    rw [hp, zero_pow Module.finrank_pos.ne']
    exact mul_nonneg (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (ZLattice.covolume_pos L _).le
  push Not at h0
  have hpos : ∀ k, 0 < lam k := fun k => (val_fld_4140 k).lt_of_ne (h0 k).symm
  set π := infPlaceMatrixDef_6 G x with hπ
  set G' : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => (G w).submatrix (π w) id
    with hG'
  obtain ⟨Ψ, h_step_hyp_55992, hΨ⟩ := h_le_hyp_9956 F n G'
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have h_le_hyp_5660 : 0 < c0 := by positivity
  set ρ : mixedEmbedding.index F × Fin n → ℝ := fun p => lam p.2 / c0 with hρ
  have h_lt_hyp_184 : ∀ p, 0 < ρ p := fun p => div_pos (hpos _) h_le_hyp_5660
  have prod_prop_lem : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0 := by
    intro y hy hb
    obtain ⟨z, h_step_hyp_29758, rfl⟩ := hL y hy
    by_contra hy0
    have h_step_hyp_21172 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    obtain ⟨m, hm, hlt⟩ := submodule_abs_lt_of_inf_place_lin_indep_lem G x hx lam hmono val_fld_4140 z h_step_hyp_21172 fun w i => by
      have h := hΨ z w i (lam i / c0) fun p _ => hb (p, i)
      have he : (G' w *ᵥ z) i = (G w *ᵥ z) (π w i) := rfl
      rw [he] at h
      calc _ < 2 * (lam i / c0) := h
        _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp
    exact absurd (polynomial_rings_le_of_mvpoly_poly_lem_152 m z h_step_hyp_29758 hm) (not_le.2 hlt)
  have h_eq_hyp_3550 : Ψ.det ≠ 0 := det_ne_zero_of_submodule_matrix_lem_2 L Ψ ρ h_lt_hyp_184 prod_prop_lem
  have h_eq_hyp_1326 := Arithmetic2.Roth.Subspace2.det_abs_le_of_submodule_matrix_lem L Ψ h_eq_hyp_3550 ρ h_lt_hyp_184 prod_prop_lem
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ F := by
    rw [Fintype.prod_prod_type]
    simp only [hρ]
    rw [prod_const, card_univ, finrank_card_eq_lem_2]
  have diff_det_eq_of_matrix_lem_6 : ∏ w : InfinitePlace F, w (G' w).det ^ w.mult =
      ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
    refine prod_congr rfl fun w _ => ?_
    rw [hG', Matrix.det_permute, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π w)) with h | h
    · simp [h]
    · have h1 : w (-1 : F) = 1 := by rw [← InfinitePlace.norm_embedding_eq w (-1)]; simp
      simp [h, h1]
  calc (∏ i, lam i / c0) ^ Module.finrank ℚ F = ∏ p, ρ p := mvpoly_poly_tot_deg_le_lem_206.symm
    _ ≤ |Ψ.det| * ZLattice.covolume L := h_eq_hyp_1326
    _ ≤ _ := by
      rw [← diff_det_eq_of_matrix_lem_6]
      exact mul_le_mul_of_nonneg_right h_step_hyp_55992 (ZLattice.covolume_pos L _).le

end Arithmetic2.FixedDegree

end
