import Proofs.MatrixLinear.ArtinGaloisNs780MatrixLinearLt

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

theorem abs_eq_zero_lem_306 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem core_arithmetic_eq_lem_21836 (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (σ k)) i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem core_arithmetic_eq_lem_11362 (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    norm_le_lem w (fun k => u k * a (σ k)) = norm_le_lem w a ∧ tensor_liouville_eq_lem D w (fun k => u k * a (σ k)) = tensor_liouville_eq_lem D w a := by
  have core_arithmetic_eq_lem_15176 : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : norm_le_lem w (fun k => u k * a (σ k)) = norm_le_lem w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [core_arithmetic_eq_lem_15176]; exact core_arithmetic_le_lem_2832 w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := core_arithmetic_le_lem_2832 w (fun k => u k * a (σ k)) (τ i)
      simp only [core_arithmetic_eq_lem_15176] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold tensor_liouville_eq_lem; rw [hn]; congr 1
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (σ k)) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) := fun i j => by
    rw [core_arithmetic_eq_lem_21836 a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≤ _
    calc w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) = w (mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem core_arithmetic_eq_lem_9896 {a : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) : ArtinGaloisNs1284.CoreArithmeticOneNs D (core_arithmetic_prop_lem_170 a) := by
  obtain ⟨e, n, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l artin_galois_exists_lem_838 => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [core_arithmetic_prop_lem_170, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact matrix_linear_le_lem_2040 (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => polynomial_rings_le_lem_1078 h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact core_arithmetic_le_lem_1400 (by linear_combination e + h)
  · have : mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) k l = mvpoly_poly_coeff_ne_zero_lem D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, core_arithmetic_prop_lem_170]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem core_arithmetic_eq_zero_lem_794 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [abs_lt_lem_408 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have h_step_hyp_21172 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have h_dvd_hyp_98 : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 h_step_hyp_21172)
  exact (mul_eq_zero.1 h).resolve_left h_dvd_hyp_98

theorem core_arithmetic_eq_lem_6192 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact abs_eq_zero_lem_306 (by norm_num) h

theorem core_arithmetic_exists_lem_1332 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [ArtinGaloisNs1284.complex_analytic_eq_lem_4, ArtinGaloisNs1284.fourCycleEndpoints, ArtinGaloisNs1284.lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem core_arithmetic_ne_zero_lem_668 (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : norm_le_lem w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (core_arithmetic_le_lem_2832 w c 0))

theorem core_arithmetic_ne_zero_lem_550 (w : Valuation F Γ) {c : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D c) : tensor_liouville_eq_lem D w c ≠ 0 := by
  unfold tensor_liouville_eq_lem
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.core_arithmetic_exists_lem_1016 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (core_arithmetic_ne_zero_lem_668 w s.ne)

theorem core_arithmetic_ne_zero_lem_314 (w : Valuation F Γ) {c : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D c) : ArtinGaloisNs1284.suppCoeffSumDef_2 D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.core_arithmetic_exists_lem_1016 0 1 (by decide))) (pow_ne_zero 2 (core_arithmetic_ne_zero_lem_668 w s.ne))

theorem core_arithmetic_le_lem_4978 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (hO : ArtinGaloisNs1284.CoreArithmeticNs96 D w δ a ζ X) :
    (∀ q, ¬ ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) < 1) ∧ tensor_liouville_eq_lem D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := core_arithmetic_eq_zero_lem_794 hz
  have hwz := core_arithmetic_eq_lem_6192 w hz
  have h_exists_hyp_20 : ∀ q, ArtinGaloisNs1284.CoreArithmeticOneNs D (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact core_arithmetic_prop_lem_1364 hz hDz s i
    · exact core_arithmetic_eq_lem_9896 (core_arithmetic_prop_lem_1364 hz hDz s i)
  have hep : ∀ q, tensor_liouville_eq_lem D w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) = tensor_liouville_eq_lem D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := core_arithmetic_exists_lem_1332 a ζ q
    rw [e]
    refine (core_arithmetic_eq_lem_11362 w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, abs_exists_lem_488⟩ := hO
  have h_det_hyp_6 : ¬ ∃ q, ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ q) < 1 := by
    intro hq
    unfold ArtinGaloisNs1284.IsCoreArithmeticExistsPred278 at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold ArtinGaloisNs1284.matrix_linear_eq_lem_166 at abs_exists_lem_488
    rw [dif_neg hnR, dif_pos hq] at abs_exists_lem_488
    have hem : ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) < 1 := hq.choose_spec
    have finrank_le_lem_260 := h_exists_hyp_20 hq.choose
    have h_step_hyp_8202 := hep hq.choose
    have hmax := abs_eq_zero_lem_306 two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (core_arithmetic_ne_zero_lem_314 w finrank_le_lem_260) (core_arithmetic_ne_zero_lem_550 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ ArtinGaloisNs1284.CombinatoricsGraphNs72 D w δ (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold ArtinGaloisNs1284.CombinatoricsGraphNs72 at hR
    rw [if_pos hem, h_step_hyp_8202] at hR
    have hsq : (ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) * tensor_liouville_eq_lem D w a) ^ 2 ≤ X := by
      by_cases hp : ArtinGaloisNs1284.suppCoeffSumDef_2 D w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) < ArtinGaloisNs1284.IsCoreArithmeticEqPred w (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) * tensor_liouville_eq_lem D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : ArtinGaloisNs1284.coreArithmeticDef_458 D w δ (ArtinGaloisNs1284.complex_analytic_eq_lem_4 a ζ hq.choose) < X :=
      lt_of_le_of_lt abs_exists_lem_488 (by simpa using matrix_linear_lt_lem_204 h2 hX)
    obtain ⟨r1, r2⟩ := matrix_linear_lt_lem_250 w δ finrank_le_lem_260 hem (by rw [h_step_hyp_8202]; exact hsq)
      (by rw [h_step_hyp_8202]; exact hmax ▸ le_max_left _ _) h3
    rw [h_step_hyp_8202] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => h_det_hyp_6 ⟨q, h⟩, ?_⟩
  unfold ArtinGaloisNs1284.IsCoreArithmeticExistsPred278 at hxi
  rw [dif_neg hnR, dif_neg h_det_hyp_6] at hxi
  have h4 : (max (tensor_liouville_eq_lem D w a) (ArtinGaloisNs1284.matrix_linear_ne_zero_lem_760 D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := abs_eq_zero_lem_306 two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem core_arithmetic_eq_lem_7830 : CoreArithmeticNs3856.PolynomialRingsNs244 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact core_arithmetic_le_lem_4978 w δ h2 hz s hO

end
end Arithmetic2.ArtinGaloisNs780
