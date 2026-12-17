module
public import Proofs.NumberField.NumberFieldPlacePoly29
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe
public import Proofs.Finset.FinsetSumProdEq
public import Proofs.NumberField.NumberFieldPlaceValuation5
public import Proofs.NumberField.NumberFieldPlaceFinrankEq11
public import Proofs.NumberField.NumberFieldPlaceFinrankLe56

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
open Polynomial NumberField Height Module Real

namespace AuxNs3380

variable {F : Type} [Field F] [NumberField F]

theorem ideal_log_le_lem_8 (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases aux_sym_5167.V.aux_sym_286.aux_sym_6536 aux_sym_5167.V.aux_sym_286.aux_sym_5189 w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem ideal_log_le_of_place_lem_6 (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := ideal_log_le_lem_8 w h2
    linarith [posLog_nonneg (x := w x)]
  · have := ideal_log_le_lem_8 w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem sum_le_of_place_finset_lem (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aux_le_lem_9315 (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((polySumDef_5 b).coeff i) ≤ 1 := by
  rw [polySumDef_5, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (sum_le_of_place_finset_lem w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem poly_lem_136 (M : ℕ) : (mvpolySumDef_17 M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem poly_eq_lem_8 (M : ℕ) : (mvpolySumDef_17 M).natDegree = M := by
  rw [mvpolySumDef_17, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem aux_eq_lem_3439 {M : ℕ} (b : Fin M → F) : (mvpolySumDef_17 M).map (mvpolyRingHomAlgHomDef_13 b) = polySumDef_5 b := by
  simp [mvpolySumDef_17, polySumDef_5, Polynomial.map_sum, mvpolyRingHomAlgHomDef_13]

theorem poly_eq_lem_59 {M : ℕ} (b : Fin M → F) :
    resultant (polySumDef_5 b) (derivative (polySumDef_5 b)) = mvpolyRingHomAlgHomDef_13 b (polyDef_163 M) := by
  have aux_sym_8921 : (polySumDef_5 b).natDegree = (mvpolySumDef_17 M).natDegree := by
    rw [← aux_eq_lem_3439 b, (poly_lem_136 M).natDegree_map]
  have h_step_13311 : (derivative (polySumDef_5 b)).natDegree = (derivative (mvpolySumDef_17 M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, aux_sym_8921]
  rw [polyDef_163, ← resultant_map_map (φ := mvpolyRingHomAlgHomDef_13 b), ← derivative_map, aux_eq_lem_3439, aux_sym_8921, h_step_13311]

theorem number_field_finrank_le_lem_26 {M : ℕ} (p : mvpolyDef_22 M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (mvpolyRingHomAlgHomDef_13 b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := aux_sym_5167.V.aux_sym_388.aux_lem_19207 (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![mvpolyRingHomAlgHomDef_13 b p, 1] := by
    ext j; fin_cases j <;> simp [mvpolyRingHomAlgHomDef_13, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (aux_sym_5167.V.aux_sym_388.sum_le_lem_110 _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem aux_sym_3828 (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem place_sum_le_lem_3 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem place_log_le_lem_4 (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using place_sum_le_lem_3 x⁻¹

end AuxNs3380

theorem aux_lem_19939 : AuxNs3380 := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := AuxNs3380.number_field_finrank_le_lem_26 (polyDef_163 M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have aux_sym_1276 : (polySumDef_5 b).natDegree = M := by
    rw [← AuxNs3380.aux_eq_lem_3439 b, (AuxNs3380.poly_lem_136 M).natDegree_map,
      AuxNs3380.poly_eq_lem_8]
  have hΔ : resultant (polySumDef_5 b) (derivative (polySumDef_5 b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have aux_sym_1930 : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (polySumDef_5 b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [aux_sym_1276]
    exact_mod_cast aux_sym_1930.ne'
  set Δ := resultant (polySumDef_5 b) (derivative (polySumDef_5 b)) with h_step_54219
  set K : F := ((N * (polySumDef_5 b).natDegree.factorial : ℕ) : F) with h_step_23840
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with h_step_45057
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [h_step_45057]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if AuxNs168 N (polySumDef_5 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with h_step_52168
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have aux_sym_838 := posLog_nonneg (x := w K)
    have aux_sym_2364 := posLog_nonneg (x := w K⁻¹)
    simp only [h_step_45057]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => h_step_52168 ⟨AuxNs3380.aux_le_lem_9315 w b hb, hd, hk⟩
        have := AuxNs3380.ideal_log_le_of_place_lem_6 w hK hk
        linarith
      · have := AuxNs3380.ideal_log_le_of_place_lem_6 w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := AuxNs3380.ideal_log_le_lem_8 w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    AuxNs3380.aux_sym_3828
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have h_step_21083 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have aux_sym_4889 : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have h_step_1465 : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add h_step_21083
  have h_step_50163 : Function.HasFiniteSupport g := h_step_1465.add aux_sym_4889
  have h_step_13422 : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if AuxNs168 N (polySumDef_5 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset h_step_50163 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if AuxNs168 N (polySumDef_5 b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [h_step_45057]
    rw [finsum_add_distrib h_step_1465 aux_sym_4889, finsum_add_distrib fb h_step_21083, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => AuxNs3380.place_sum_le_lem_3 (b j)
  have hD1 := AuxNs3380.place_sum_le_lem_3 Δ
  have aux_sym_8433 := AuxNs3380.place_log_le_lem_4 Δ
  have hK1 := AuxNs3380.place_sum_le_lem_3 K
  have hK2 := AuxNs3380.place_log_le_lem_4 K
  have h_step_20393 : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [h_step_54219, AuxNs3380.poly_eq_lem_59]
    exact hc F b
  have h_step_21529 : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [h_step_23840, aux_sym_1276]
    exact aux_sym_5167.AuxNs1866.aux_lem_9705 F _ aux_sym_1930
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum h_step_13422 h_step_50163 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
