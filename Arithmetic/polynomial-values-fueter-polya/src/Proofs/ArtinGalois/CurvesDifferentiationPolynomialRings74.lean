module
public import Proofs.ArtinGalois.CurvesLogStruct42
public import Proofs.AbelianHeights.CurvesLogHeightLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

def polynomialRingsDef_74 (g : ℕ) : ℕ := artinGaloisDef_1062 (artinGaloisDef_1062 g) * artinGaloisDef_1062 g * (g + 2)

section Heights
variable {F : Type} [Field F] [NumberField F]

private lemma log_height_le_lem_50 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma log_height_eq_zero_lem_42 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma log_height_eq_zero_lem : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private lemma log_height_le_lem_60 (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

private lemma log_height_eq_zero_lem_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma log_le_lem_886 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have absDef_436 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [absDef_436] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma log_le_lem_392 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [log_height_eq_zero_lem_42]
  | succ n ih =>
    have h := log_le_lem_886 (n : F) 1
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [log_height_eq_zero_lem] at h
    push_cast
    linarith

private lemma coeff_le_lem_48 (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height_2 P := by
  have hnn : 0 ≤ height_2 P := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_50 _
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · unfold height_2
      calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun j _ => log_height_le_lem_50 _) hj
        _ ≤ ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
              (fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_50 _) hi
    · rw [notMem_support_iff.mp hj, log_height_eq_zero_lem_42]
      exact hnn
  · rw [notMem_support_iff.mp hi, coeff_zero, log_height_eq_zero_lem_42]
    exact hnn

private lemma artin_galois_le_lem_1344 {x : F} {H : ℝ} (hx : ht x ≤ H) (k : ℕ) :
    ht (x * (k : F)) ≤ H + k :=
  (log_height_eq_zero_lem_2 _ _).trans (add_le_add hx (log_le_lem_392 k))

end Heights

section ConvexMeasureNs2232
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private lemma convex_measure_eq_lem_6374 {t y f : K} {g : ℕ} {H : ℝ} (h : CoreArithmeticNs42 F t y g H f) : CoreArithmeticNs42 F t y g H (-f) := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  refine ⟨-A, B, hB, ⟨by rw [natDegree_neg]; exact hA.1, fun i => ?_⟩, h_step_hyp_16512,
    fun i j => ?_, h_mvpoly_poly_ne_zero_hyp, ?_⟩
  · rw [coeff_neg, natDegree_neg]
    exact hA.2 i
  · rw [coeff_neg, coeff_neg, log_height_le_lem_60]
    exact h_step_hyp_20170 i j
  · rw [eval₂_neg, mul_neg, he]

private lemma artin_galois_prop_of_coeff_lem_12 {t y : K} {A : F[X][X]} {g : ℕ} {H : ℝ} (hA : DegreeLe A g)
    (h_step_hyp_20170 : ∀ i j, ht ((A.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) :
    CoreArithmeticNs42 F t y g H (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
  refine ⟨A, 1, one_ne_zero, hA, by simp, h_step_hyp_20170, fun j => ?_, by simp⟩
  rw [coeff_one]
  split_ifs
  · rw [log_height_eq_zero_lem]; exact hH
  · rw [log_height_eq_zero_lem_42]; exact hH

end ConvexMeasureNs2232

section Differentiation
variable {F : Type} [Field F]

private def mvpolyPolySuppDef_50 (P : F[X][X]) : F[X][X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (derivative (P.coeff i)) * X ^ i

private lemma coeff_eq_of_mvpoly_poly_lem_388 (P : F[X][X]) (i : ℕ) :
    (mvpolyPolySuppDef_50 P).coeff i = derivative (P.coeff i) := by
  unfold mvpolyPolySuppDef_50
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), derivative_zero]

private lemma artin_galois_prop_lem_1866 {P : F[X][X]} {g : ℕ} (h : DegreeLe P g) :
    DegreeLe (mvpolyPolySuppDef_50 P) g := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun i => ?_⟩
  · rw [coeff_eq_of_mvpoly_poly_lem_388, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hN), derivative_zero]
  · rw [coeff_eq_of_mvpoly_poly_lem_388]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

private lemma deriv_coeff_eq_lem_10 {P : F[X][X]} {g : ℕ} (h : DegreeLe P g) :
    DegreeLe (derivative P) g := by
  refine ⟨(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

variable {K : Type} [Field K] [Algebra F K]

private lemma deriv_eq_lem_110 (D : Derivation F K K) {t : K} (y : K) (hD : D t = 1) (P : F[X][X]) :
    D (P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) =
      (mvpolyPolySuppDef_50 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
        (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  have hdP : derivative P = ∑ a ∈ Finset.range (P.natDegree + 1),
      C (P.coeff a * (a : F[X])) * X ^ (a - 1) := by
    rw [derivative_apply, sum_over_range]
    intro n
    simp
  rw [hdP, eval₂_eq_sum_range, mvpolyPolySuppDef_50, eval₂_finsetSum, eval₂_finsetSum, map_sum,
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

private lemma artin_galois_ne_zero_of_nat_deg_lem {P Q : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hQ : Q ≠ 0) (IsPolyCoeffNatDegLePred6 : Q.natDegree < P.natDegree) :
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
    by_contra coeff_ne_zero_of_val_lem
    apply hP.transcendental
    refine ⟨p, coeff_ne_zero_of_val_lem, ?_⟩
    have := congrArg (algebraMap F⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, hcomp] at this
    simpa using this
  have hQ' : Q.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff hψ).mpr hQ
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval y (Q.map ψ) = 0 := by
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
    natDegree_le_of_dvd (minpoly.dvd F⟮t⟯ y witt_subspace_prop_of_mvpoly_poly_lem_138) hQ'
  rw [natDegree_map_eq_of_injective hψ] at hle
  have := hP.natDegree_eq
  omega

end Separable

theorem artin_galois_prop_lem_2918 (hinv : ArtinGaloisStruct324) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {P : F[X][X]} {t y : K} {D : Derivation F K K} {g : ℕ} {H : ℝ}
    (hP : IsModel P t y) (hD : D t = 1) (IsPolyCoeffNatDegLePred6 : DegreeLe P g) (hH : height_2 P ≤ H) :
    CoreArithmeticNs42 F t y (polynomialRingsDef_74 g) (polynomialRingsDef_74 g * (1 + H)) (D y) := by
  have h_step_hyp_40776 : ∀ i j, ht ((P.coeff i).coeff j) ≤ H := fun i j =>
    (coeff_le_lem_48 P i j).trans hH
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_50 _).trans (h_step_hyp_40776 0 0)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_hyp_24066 : ∀ i j, ht (((mvpolyPolySuppDef_50 P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_eq_of_mvpoly_poly_lem_388, coeff_derivative]
    by_cases hj : j + 1 ≤ g
    · have h := artin_galois_le_lem_1344 (h_step_hyp_40776 i (j + 1)) (j + 1)
      push_cast at h
      have : ((j : ℝ) + 1) ≤ g := by exact_mod_cast hj
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt ((IsPolyCoeffNatDegLePred6.2 i).trans_lt (by omega)), zero_mul, log_height_eq_zero_lem_42]
      linarith
  have h_step_hyp_13412 : ∀ i j, ht (((derivative P).coeff i).coeff j) ≤ H + g := by
    intro i j
    rw [coeff_derivative, show ((i : F[X]) + 1) = C ((i : F) + 1) by simp, coeff_mul_C]
    by_cases hi : i + 1 ≤ g
    · have h := artin_galois_le_lem_1344 (h_step_hyp_40776 (i + 1) j) (i + 1)
      push_cast at h
      have : ((i : ℝ) + 1) ≤ g := by exact_mod_cast hi
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (IsPolyCoeffNatDegLePred6.1.trans_lt (by omega)), coeff_zero, zero_mul,
        log_height_eq_zero_lem_42]
      linarith
  have hT := artin_galois_prop_of_coeff_lem_12 (t := t) (y := y) (artin_galois_prop_lem_1866 IsPolyCoeffNatDegLePred6) h_step_hyp_24066 (by linarith)
  have hY := artin_galois_prop_of_coeff_lem_12 (t := t) (y := y) (deriv_coeff_eq_lem_10 IsPolyCoeffNatDegLePred6) h_step_hyp_13412 (by linarith)
  have h_lt_hyp_200 : P.natDegree ≠ 0 := hP.natDegree_pos.ne'
  have h_mem_hyp_4368 : derivative P ≠ 0 := fun h => h_lt_hyp_200 (derivative_eq_zero.mp h)
  have coeff_ne_zero_of_val_lem := artin_galois_ne_zero_of_nat_deg_lem hP h_mem_hyp_4368 (natDegree_derivative_lt h_lt_hyp_200)
  have h_step_hyp_13630 : D y = -((mvpolyPolySuppDef_50 P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y *
      ((derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)⁻¹) := by
    have h0 := deriv_eq_lem_110 D y hD P
    rw [hP.root, D.map_zero] at h0
    field_simp
    linear_combination -h0
  have hs1 : 1 ≤ artinGaloisDef_1062 g := Nat.one_le_iff_ne_zero.mpr (by unfold artinGaloisDef_1062; positivity)
  have hgs : g ≤ artinGaloisDef_1062 g := by
    unfold artinGaloisDef_1062
    calc g ≤ 4 * (g + 1) := by omega
      _ = (4 * (g + 1)) ^ 1 := (pow_one _).symm
      _ ≤ (4 * (g + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_eq_hyp_2834 := hinv F K P t y g (H + g) _ hP IsPolyCoeffNatDegLePred6 (by linarith) hY
  have h_ne_zero_hyp_1010 : (1 : ℝ) ≤ artinGaloisDef_1062 g := by exact_mod_cast hs1
  have hT' := artin_galois_prop_lem_2054 hT hgs (show H + g ≤ artinGaloisDef_1062 g * (1 + (H + g)) by nlinarith)
  have mvpoly_poly_tot_deg_le_lem_206 := (abelian_heights_eq_lem_1774 F K t y _ _ _ _ hT' h_eq_hyp_2834).2
  rw [h_step_hyp_13630]
  have hr1 : 1 ≤ artinGaloisDef_1062 (artinGaloisDef_1062 g) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold artinGaloisDef_1062; positivity)
  refine artin_galois_prop_lem_2054 (convex_measure_eq_lem_6374 mvpoly_poly_tot_deg_le_lem_206) ?_ ?_
  · unfold polynomialRingsDef_74
    calc artinGaloisDef_1062 (artinGaloisDef_1062 g) = artinGaloisDef_1062 (artinGaloisDef_1062 g) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hs1) (by omega)
  · unfold polynomialRingsDef_74
    push_cast
    have h_le_hyp_11036 : (1 : ℝ) ≤ artinGaloisDef_1062 (artinGaloisDef_1062 g) := by exact_mod_cast hr1
    set r : ℝ := ((artinGaloisDef_1062 (artinGaloisDef_1062 g) : ℕ) : ℝ)
    set s : ℝ := ((artinGaloisDef_1062 g : ℕ) : ℝ)
    have h_exp_le_hyp_142 : 0 ≤ s * H := mul_nonneg (by linarith) h_ne_zero_hyp_280
    have h_le_hyp_7592 : 0 ≤ s * g * H := mul_nonneg (mul_nonneg (by linarith) hg0) h_ne_zero_hyp_280
    have key : 1 + s * (1 + (H + g)) ≤ s * (g + 2) * (1 + H) := by nlinarith
    calc r * (1 + s * (1 + (H + g))) ≤ r * (s * (g + 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_left key (by linarith)
      _ = r * s * (g + 2) * (1 + H) := by ring

end Corollaries.Curves
