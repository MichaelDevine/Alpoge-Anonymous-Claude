module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation64
public import Proofs.NumberField.NumberFieldPolyFinrankLe14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

def auxDef_621 (g : ℕ) : ℕ := auxDef_9090 (auxDef_9090 g) * auxDef_9090 g * (g + 2)

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private lemma aux_le_lem_3525 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma aux_eq_zero_lem_2071 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma aux_eq_zero_lem_98 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma aux_eq_lem_6731 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma aux_le_lem_773 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma aux_le_lem_5666 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_8248 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma aux_sym_2843 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [aux_eq_zero_lem_2071]
  | succ n ih =>
    have h := aux_le_lem_5666 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [aux_eq_zero_lem_98] at h
    push_cast
    linarith

private lemma coeff_le_of_poly_lem_8 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ aux_decl_136 P := by
  have hnn : 0 ≤ aux_decl_136 P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => aux_le_lem_3525 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold aux_decl_136
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => aux_le_lem_3525 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => aux_le_lem_3525 _) hi
    · rw [notMem_support_iff.mp hj, aux_eq_zero_lem_2071]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, aux_eq_zero_lem_2071]
    exact hnn

private lemma aux_le_lem_3878 {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (aux_le_lem_773 _ _).trans (add_le_add hx (aux_sym_2843 k))

end AuxNs1028

section AuxNs6858
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private lemma aux_lem_27710 {t y f : K} {g : ℕ} {H : ℝ} (h : aux_sym_96 F t y g H f) : aux_sym_96 F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, h_step_14542,
    fun i j => ?_, h_step_4549, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, aux_eq_lem_6731]
    exact h_step_17840 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma alg_hom_eval_of_poly_lem {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : auxDef_682 A g)
    (h_step_17840 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    aux_sym_96 F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, h_step_17840, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [aux_eq_zero_lem_98]; exact hH
  · rw [aux_eq_zero_lem_2071]; exact hH

end AuxNs6858

section Differentiation
variable {F : Type} [Field F]

private def coeffSumDef_7 (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma coeff_eq_lem_186 (P : F[X][X]) (i : ℕ) :
    (coeffSumDef_7 P).coeff i = derivative (P.coeff i) := by
  unfold coeffSumDef_7
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma of_poly_lem_176 {P : F[X][X]} {g : ℕ} (h : auxDef_682 P g) :
    auxDef_682 (coeffSumDef_7 P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [coeff_eq_lem_186, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [coeff_eq_lem_186]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma of_poly_lem_44 {P : F[X][X]} {g : ℕ} (h : auxDef_682 P g) :
    auxDef_682 (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma poly_alg_hom_lem_4 (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (coeffSumDef_7 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, coeffSumDef_7, eval₂_finsetSum, eval₂_finsetSum, map_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD, map_mul, map_natCast,
    eval₂_natCast,
    smul_eq_mul, nsmul_eq_mul]
  ring

end Differentiation

section Separable
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private lemma poly_alg_hom_ne_zero_lem_15 {P Q : F[X][X]} {t y : K} (hP : AuxNs6188 P t y)
    (hQ : Q ≠ 0) (aux_sym_8921 : Q.natDegree < P.natDegree) :
    Q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  intro h0
  let ψ : F[X] →+* F⟮t⟯ := (aeval (⟨t, mem_adjoin_simple_self F t⟩ : F⟮t⟯)).toRingHom
  have hcomp : (algebraMap F⟮t⟯ K).comp ψ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ψ]
    · simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra aux_sym_8036
    apply hP.transcendental
    refine ⟨p, aux_sym_8036, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have aux_sym_5102 : aeval y (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact h0
  have hpos : 0 < finrank F⟮t⟯ K := hP.natDegree_eq ▸ hP.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hint : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hP.adjoin_eq
  have hfin : finrank F⟮t⟯ K = (minpoly F⟮t⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have hle : (minpoly F⟮t⟯ y).natDegree ≤ (Q.map ψ).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y aux_sym_5102) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem of_number_field_derivation_lem_4 (hinv : numberFieldPolyDef_7) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : AuxNs6188 P t y) (hD : D t = 1) (aux_sym_8921 : auxDef_682 P g) (hH : aux_decl_136 P ≤ H) :
    aux_sym_96 F t y (auxDef_621 g) (auxDef_621 g * (1 + H)) (D y) := by
  have h_step_36023 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (coeff_le_of_poly_lem_8 P i j).trans hH
  have h_step_8519 : 0 ≤ H := (aux_le_lem_3525 _).trans (h_step_36023 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_21331 : ∀ i j, ht (((coeffSumDef_7 P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_eq_lem_186, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := aux_le_lem_3878 (h_step_36023 i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((aux_sym_8921.2 i).trans_lt (by omega)), zero_mul, aux_eq_zero_lem_2071]
      linarith
  have h_step_11823 : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := aux_le_lem_3878 (h_step_36023 (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (aux_sym_8921.1.trans_lt (by omega)), coeff_zero, zero_mul,
        aux_eq_zero_lem_2071]
      linarith
  have hT := alg_hom_eval_of_poly_lem (t := t) (y := y) (of_poly_lem_176 aux_sym_8921) h_step_21331 (by linarith)
  have hY := alg_hom_eval_of_poly_lem (t := t) (y := y) (of_poly_lem_44 aux_sym_8921) h_step_11823 (by linarith)
  have h_step_5230 : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have h_step_55943 : derivative P ≠ 0 := fun h => h_step_5230 (derivative_eq_zero.mp h)
  have aux_sym_8036 := poly_alg_hom_ne_zero_lem_15 hP h_step_55943 (natDegree_derivative_lt h_step_5230)
  have h_step_12033 : D y = -((coeffSumDef_7 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := poly_alg_hom_lem_4 D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ auxDef_9090 g := Nat.one_le_iff_ne_zero.mpr (by unfold auxDef_9090; positivity)
  have hgs : g ≤ auxDef_9090 g := by
    unfold auxDef_9090
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_16342 := hinv F K P t y g (H + g) _ hP aux_sym_8921 (by linarith) hY
  have h_step_28023 : (1 : ℝ) ≤ auxDef_9090 g := by exact_mod_cast hs1
  have hT' := aux_lem_21971 hT hgs (show H + g ≤ auxDef_9090 g * (1 + (H + g)) by nlinarith)
  have aux_sym_8200 := (aux_lem_18392 F K t y _ _ _ _ hT' h_step_16342).2
  rw [h_step_12033]
  have hr1 : 1 ≤ auxDef_9090 (auxDef_9090 g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold auxDef_9090; positivity)
  refine aux_lem_21971 (aux_lem_27710 aux_sym_8200) ?_ ?_
  · unfold auxDef_621
    calc auxDef_9090 (auxDef_9090 g) = auxDef_9090 (auxDef_9090 g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold auxDef_621
    push_cast
    have h_step_39528 : (1 : ℝ) ≤ auxDef_9090 (auxDef_9090 g) := by exact_mod_cast hr1
    set r : ℝ := ((auxDef_9090 (auxDef_9090 g) : ℕ) : ℝ)
    set s : ℝ := ((auxDef_9090 g : ℕ) : ℝ)
    have h_step_53213 : 0 ≤ s * H := mul_nonneg (by linarith) h_step_8519
    have h_step_27124 : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) h_step_8519
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end AuxNs3019.AuxNs6255
