module
public import Proofs.WittSubspace.CoreArithmeticNs1128WittSubspaceNs562
public import Proofs.WittSubspace.Bounded2IntegerAbsLe2418
public import Proofs.AbelianHeights.Bounded2ProdEq206
public import Proofs.WittSubspace.CoreArithmeticNs174PrimeSpectrumIdeal
public import Proofs.WittSubspace.CoreArithmeticNs174LogLe56
public import Proofs.WittSubspace.AbelianHeightsNs152MvpolyPolyFin

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
open Polynomial NumberField Height Module Real

namespace WittSubspaceNs562

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_le_of_fin_place_lem_38 (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases Arithmetic2.V.CoreArithmeticNs174.ideal_norm_ideal_eq_zero_of_fin_place_lem_2 Arithmetic2.V.CoreArithmeticNs174.prime_spectrum_ideal_val_ne_zero_lem w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem ideal_norm_ideal_le_of_fin_place_lem_26 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := ideal_norm_ideal_le_of_fin_place_lem_38 w h2
    linarith [posLog_nonneg (x := w x)]
  · have := ideal_norm_ideal_le_of_fin_place_lem_38 w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem sum_le_of_fin_place_lem_4 (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem matrix_linear_le_of_matrix_det_lem_44 (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((sumDef_62 b).coeff i) ≤ 1 := by
  rw [sumDef_62, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (sum_le_of_fin_place_lem_4 w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem deg_nat_deg_eq_lem_18 (M : ℕ) : (IsMvpolyPolyCoeffLtPred2 M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem deg_nat_deg_eq_lem_2 (M : ℕ) : (IsMvpolyPolyCoeffLtPred2 M).natDegree = M := by
  rw [IsMvpolyPolyCoeffLtPred2, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem poly_deriv_eq_lem_22 {M : ℕ} (b : Fin M → F) : (IsMvpolyPolyCoeffLtPred2 M).map (mvpolyPolyDef_808 b) = sumDef_62 b := by
  simp [IsMvpolyPolyCoeffLtPred2, sumDef_62, Polynomial.map_sum, mvpolyPolyDef_808]

theorem deriv_eq_lem_286 {M : ℕ} (b : Fin M → F) :
    resultant (sumDef_62 b) (derivative (sumDef_62 b)) = mvpolyPolyDef_808 b (derivDef_104 M) := by
  have IsPolyCoeffNatDegLePred6 : (sumDef_62 b).natDegree = (IsMvpolyPolyCoeffLtPred2 M).natDegree := by
    rw [← poly_deriv_eq_lem_22 b, (deg_nat_deg_eq_lem_18 M).natDegree_map]
  have h_finrank_le_hyp_42 : (derivative (sumDef_62 b)).natDegree = (derivative (IsMvpolyPolyCoeffLtPred2 M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, IsPolyCoeffNatDegLePred6]
  rw [derivDef_104, ← resultant_map_map (φ := mvpolyPolyDef_808 b), ← derivative_map, poly_deriv_eq_lem_22, IsPolyCoeffNatDegLePred6, h_finrank_le_hyp_42]

theorem log_height_finrank_sum_le_lem_6 {M : ℕ} (p : mvpolyPolyDef_108 M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (mvpolyPolyDef_808 b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := Arithmetic2.V.Bounded2.witt_subspace_eq_lem_2048 (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![mvpolyPolyDef_808 b p, 1] := by
    ext j; fin_cases j <;> simp [mvpolyPolyDef_808, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (Arithmetic2.V.Bounded2.log_height_sum_le_lem_16 _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem fin_place_finite_lem (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem fin_place_log_height_le_of_sum_lem_2 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem fin_place_log_height_le_of_sum_lem_6 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using fin_place_log_height_le_of_sum_lem_2 x⁻¹

end WittSubspaceNs562

theorem witt_subspace_eq_lem_2136 : WittSubspaceNs562 := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := WittSubspaceNs562.log_height_finrank_sum_le_lem_6 (derivDef_104 M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have log_height_abs_le_lem : (sumDef_62 b).natDegree = M := by
    rw [← WittSubspaceNs562.poly_deriv_eq_lem_22 b, (WittSubspaceNs562.deg_nat_deg_eq_lem_18 M).natDegree_map,
      WittSubspaceNs562.deg_nat_deg_eq_lem_2]
  have hΔ : resultant (sumDef_62 b) (derivative (sumDef_62 b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have core_arithmetic_le_lem_1142 : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (sumDef_62 b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [log_height_abs_le_lem]
    exact_mod_cast core_arithmetic_le_lem_1142.ne'
  set Δ := resultant (sumDef_62 b) (derivative (sumDef_62 b)) with h_step_hyp_61278
  set K : F := ((N * (sumDef_62 b).natDegree.factorial : ℕ) : F) with h_step_hyp_26958
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with h_step_hyp_50890
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [h_step_hyp_50890]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if ArtinGaloisNs20 N (sumDef_62 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with h_step_hyp_58940
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have core_arithmetic_ne_zero_lem_70 := posLog_nonneg (x := w K)
    have matrix_linear_le_lem_512 := posLog_nonneg (x := w K⁻¹)
    simp only [h_step_hyp_50890]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => h_step_hyp_58940 ⟨WittSubspaceNs562.matrix_linear_le_of_matrix_det_lem_44 w b hb, hd, hk⟩
        have := WittSubspaceNs562.ideal_norm_ideal_le_of_fin_place_lem_26 w hK hk
        linarith
      · have := WittSubspaceNs562.ideal_norm_ideal_le_of_fin_place_lem_26 w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := WittSubspaceNs562.ideal_norm_ideal_le_of_fin_place_lem_38 w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    WittSubspaceNs562.fin_place_finite_lem
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have h_finite_hyp_72 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have artinGaloisDef_710 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have h_finite_hyp_6 : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add h_finite_hyp_72
  have h_supp_eq_hyp_60 : Function.HasFiniteSupport g := h_finite_hyp_6.add artinGaloisDef_710
  have h_abs_exists_hyp : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if ArtinGaloisNs20 N (sumDef_62 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset h_supp_eq_hyp_60 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if ArtinGaloisNs20 N (sumDef_62 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [h_step_hyp_50890]
    rw [finsum_add_distrib h_finite_hyp_6 artinGaloisDef_710, finsum_add_distrib fb h_finite_hyp_72, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_2 (b j)
  have hD1 := WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_2 Δ
  have val_fld_5152 := WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_6 Δ
  have hK1 := WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_2 K
  have hK2 := WittSubspaceNs562.fin_place_log_height_le_of_sum_lem_6 K
  have h_diff_hyp_40 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [h_step_hyp_61278, WittSubspaceNs562.deriv_eq_lem_286]
    exact hc F b
  have h_ne_zero_hyp_754 : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [h_step_hyp_26958, log_height_abs_le_lem]
    exact Arithmetic2.AbelianHeightsNs152.log_height_eq_lem_16 F _ core_arithmetic_le_lem_1142
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum h_abs_exists_hyp h_supp_eq_hyp_60 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
