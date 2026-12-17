import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMatrixComplexEq5
import Proofs.Measure.MeasureIntegrableMvpoly
import Proofs.Measure.MeasureMatrixComplexLe3
import Proofs.Measure.MeasureIntegrableMatrixEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

variable {N n : ℕ}

open MeasureMatrixNs35 MeasureIntegrableNs7 MeasureMatrixNs37 MeasureIntegrableNs31

theorem aux_lem_29247 : auxDef_9409 := by
  intro _ h_step_40221 h_step_28269 _ aux_sym_9179 h_step_51424 h_step_48755 aux_sym_10797 h_step_39065 h_step_42105 h_step_47434 N n C δ φ hδ hsup
  have hφ : auxDef_262 φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_step_48755 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨aux_sym_6854, h_step_30236⟩ := h_step_51424 N n C.toCone T
  obtain ⟨aux_sym_3127, h_step_7668⟩ := hA₀ aux_sym_6854
  obtain ⟨ρ, hρ, h_step_29162, hT₄⟩ := aux_sym_10797 N n C.toCone (max aux_sym_6854 (3 * |aux_sym_3127| + 2 * aux_sym_3127 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨h_step_14528, h_step_6669⟩ := h_step_47434 N (max (max aux_sym_6854 (3 * |aux_sym_3127| + 2 * aux_sym_3127 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * aux_sym_6854))
  set aux_sym_10369 := 3 * |aux_sym_3127| + 2 * aux_sym_3127 ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with h_step_52567
  set aux_sym_5919 := max (max aux_sym_6854 aux_sym_10369) (N * aux_sym_6854) with h_step_39840
  set aux_sym_1862 := max (max aux_sym_5919 h_step_29162) h_step_14528 with h_step_17829
  have h_step_32505 : aux_sym_6854 ≤ aux_sym_1862 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_34392 : aux_sym_10369 ≤ aux_sym_1862 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_33171 : h_step_29162 ≤ aux_sym_1862 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_37302 : h_step_14528 ≤ aux_sym_1862 := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_step_30430
  have aux_sym_600 : 0 < η' := by positivity
  have aux_sym_398 := ((h_step_39065 N n C δ φ ρ aux_sym_1862 hφ hρ η' aux_sym_600).and (h_step_42105 N n C.toCone ρ aux_sym_1862 hρ η' aux_sym_600)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_step_2048⟩, hs⟩ := aux_sym_398.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L h_step_55304 hadm hmax
  obtain ⟨h_step_565, L', aux_sym_6897, aux_sym_2568, h_step_46513, aux_sym_9403⟩ := h_step_30236 X B L h_step_55304
  set X₁ : ℂ → AuxStruct22 N := fun z => exp (h_step_565 z) • X z with hX₁
  have h_step_5195 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_step_55304.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060 := fun z hz => (h_step_55304.1 z hz).1.1
  have h_step_13579 : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := aux_sym_2568.2.1.1
  have h_step_2603 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.aux_sym_8060 := fun z hz => (aux_sym_2568.1 z hz).1.1
  obtain ⟨h_step_52371, h_step_44379, h_step_21715⟩ := complex_deriv_eq_of_dist_lem aux_sym_9179 h_step_28269 C (δ := δ) hφ h_step_5195 (e := fun z => exp (h_step_565 z))
    (fun z hz => (aux_sym_6897 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_step_48662 : C.AuxNs331 x X₁ := h_step_52371 x ⟨c₀, hc₀⟩
  have h_step_19123 : C.aux_sym_5421 δ φ ε X ≤ C.aux_sym_5421 δ φ ε X₁ := by
    simp only [aux_sym_1527.aux_sym_5421]
    have h3 : aux_decl_566 (X₁ 0) (deriv X₁ 0) = aux_decl_566 (X 0) (deriv X 0) := h_step_21715
    have h2 : C.integralComplexDerivDef_2 δ φ X₁ = C.integralComplexDerivDef_2 δ φ X := h_step_44379
    rw [h3, h2]
    nlinarith [aux_sym_9403, hε]
  have h_step_21920 : ∀ Y, C.AuxNs331 x Y → C.aux_sym_5421 δ φ ε Y ≤ C.aux_sym_5421 δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_step_12549, hbF, h_step_23559, h_step_32617⟩ := h_step_7668 X₁ B L' aux_sym_2568 h_step_46513
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_step_12549.1
  have h_step_43963 : ∀ y : AuxStruct22 N, y ≠ 0 → ∀ V, 0 ≤ aux_decl_566 y V := fun y hy V => ((h_step_28269 N 0).2 y hy).2 V |>.2.1
  have h_step_40912 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (h_step_2603 z hz).1
  have h_step_10964 : A₀ ≤ max A₀ 0 := le_max_left _ _
  have h_step_12375 : ∀ j, integralComplexDerivDef_12 aux_sym_1862 (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨of_complex_norm_lem_11 (measure_complex_eq_lem h_step_12549 j).1 h_step_34392, (measure_complex_eq_lem h_step_12549 j).2⟩
  have h_step_43910 : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs410 (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have h_step_35238 : C.auxDef_5547 aux_sym_1862 X₁ B L' := of_complex_lem_38 aux_sym_2568 h_step_32505
  have h_step_23602 : ∀ j, ∃ Y, C.aux_decl_738 ρ h_step_29162 X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (of_complex_lem_38 aux_sym_2568 (le_max_left _ _)) (of_complex_norm_lem_11 (measure_complex_eq_lem h_step_12549 j).1 (le_max_right _ _))
      (by simp) (h_step_43910 j)
  choose Y hY using h_step_23602
  have h_step_6022 : ∀ j, C.aux_decl_738 ρ aux_sym_1862 X₁ (fun z => z • b z j) (Y j) := fun j => of_complex_lem_209 (hY j) h_step_33171
  have h_step_20680 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ aux_sym_5919 * ‖X₁ z‖ := fun z hz =>
    (norm_le_of_complex_lem_42 aux_sym_2568 z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h_step_25504 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_step_14528 ∧
      integralComplexDerivDef_10 X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, aux_sym_3547 (fun t => aux_decl_566 (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * aux_sym_1195 X₁ := by
    intro j
    refine h_step_6669 X₁ (fun z => z • b z j) (max A₀ 0) (of_complex_norm_lem_11 aux_sym_2568.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (of_complex_norm_lem_11 (measure_complex_eq_lem h_step_12549 j).1 ((le_max_right _ _).trans (le_max_left _ _))) h_step_20680 ?_
    intro z hz
    refine ⟨h_step_46513 z hz, ?_⟩
    have aux_sym_10234 : ‖z‖ = 1 := by simpa using hz
    have aux_sym_1439 := sphere_subset_closedBall hz
    rw [eq_of_complex_lem_241, aux_sym_10234, one_pow, one_mul]
    refine le_trans ?_ ((h_step_23559 z hz).2.1.trans h_step_10964)
    exact Finset.single_le_sum (f := fun j => aux_decl_566 (X₁ z) (b z j)) (fun i _ => h_step_43963 _ (h_step_40912 z aux_sym_1439) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_step_25504
  have aux_sym_5024 : ∀ j, aux_decl_566 (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.aux_sym_198 δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (integralComplexDerivDef_10 X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨h_step_51065, h_step_54585⟩ := hsC X₁ B L' _ (Y j) h_step_35238 (h_step_12375 j).1 (h_step_6022 j)
    obtain ⟨heI, h_step_39651⟩ := h_step_2048 X₁ B L' _ (Y j) (a j) h_step_35238 (h_step_12375 j).1 (h_step_6022 j) (ha₁ j) ((ha₂ j).trans h_step_37302)
    have key := le_of_complex_lem_22 (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.aux_sym_5421 δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_step_51065 heI ?_ h_step_54585 h_step_39651
    · simp only [aux_sym_1527.aux_sym_5421] at key
      have aux_sym_4074 : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (aux_decl_566 (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (integralComplexDerivDef_10 X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_step_30321 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_step_46113, h_step_16762, h_step_33655, h_step_53363⟩ := complex_deriv_eq_lem_2 (h_step_6022 j) h_step_30321
    obtain ⟨aux_sym_10234, hz2, hz3⟩ := complex_deriv_eq_of_dist_lem aux_sym_9179 h_step_28269 C (δ := δ) hφ h_step_46113 (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) h_step_16762
    have h_step_2141 := aux_sym_10234 x ⟨exp (h_step_565 0) * c₀, by rw [h_step_33655]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := h_step_21920 _ h_step_2141
    simp only [aux_sym_1527.aux_sym_5421] at hg
    have e2 : C.integralComplexDerivDef_2 δ φ (fun z => exp (-t * a j z) • Y j t z) = C.integralComplexDerivDef_2 δ φ (Y j t) := hz2
    have aux_sym_7858 : aux_decl_566 ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        aux_decl_566 (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, h_step_33655, h_step_53363,
        (h_step_12375 j).2]
    rw [e2, aux_sym_7858] at hg
    simpa [aux_sym_1527.aux_sym_5421] using hg
  have h_step_21604 := sum_le_of_complex_dist_lem aux_sym_9179 C (δ := δ) hφ h_step_13579 hba h_step_2603 (fun z hz => (h_step_23559 z hz).1)
  have aux_sym_4735 := aux_le_lem_10644 X₁
  have h_step_54773 : ∑ j, integralComplexDerivDef_10 X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + aux_sym_1195 X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right h_step_10964 (by linarith : (0:ℝ) ≤ 1 + aux_sym_1195 X₁), mul_nonneg hA₁ aux_sym_4735]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => aux_sym_5024 j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.aux_sym_198 δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (integralComplexDerivDef_10 X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.aux_sym_198 δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, integralComplexDerivDef_10 X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have h_step_5580 := mul_le_mul_of_nonneg_left h_step_54773 hε.le
  have h_step_266 : (2 * n + 1) * max A₀ 0 * (1 + aux_sym_1195 X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + aux_sym_1195 X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_step_23833 := mul_le_mul_of_nonneg_left h_step_266 hε.le
  have h_step_30893 : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [h_step_30430]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h_step_44196 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < aux_decl_156 (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → AuxStruct22 N) :=
    ((h_step_28269 N (n + 1)).1 _).2.1.2 (hbF 0 h_step_44196).2.2
  have h_step_32240 := log_sum_le_lem_40 h_step_28269 (h_step_40912 0 h_step_44196) hg0
  have aux_sym_8976 := log_le_of_complex_dist_lem aux_sym_9179 C hφ h_step_13579 hba hbF (fun z hz => ⟨h_step_46513 z hz, (h_step_23559 z hz).2.2⟩)
  have hcmp := le_of_complex_dist_lem_6 aux_sym_9179 h_step_28269 h_step_40221 C hδ hφ h_step_13579 h_step_2603
  have h_step_46656 : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 h_step_44196).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (h_step_565 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.integralComplexDerivDef_2 δ φ X₁ = C.integralComplexDerivDef_2 δ φ X := h_step_44379
  rw [h_step_46656] at aux_sym_8976
  have hfin : (n : ℝ) - ∑ j, aux_decl_566 (X₁ 0) (b 0 j) ≤ φ x + C.integralComplexDerivDef_2 δ φ X := by
    linarith [h_step_32240, aux_sym_8976, hcmp, h2]
  linarith [hS, h_step_21604, h_step_5580, h_step_23833, h_step_30893, hfin]

end aux_sym_5167.AuxNs5459
