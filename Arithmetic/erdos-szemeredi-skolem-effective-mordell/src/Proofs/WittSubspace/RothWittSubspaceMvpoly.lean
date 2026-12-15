module
public import Proofs.PolynomialRings.RothMvpolyPolySqrt
public import Proofs.WittSubspace.WittSubspaceNs1056WeightedHomogSum

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem witt_subspace_prop_of_mvpoly_poly_lem_320 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : WittSubspaceNs82 d F) (hd : 3 ≤ d) :
    Data2 1 1 d F where
  pos := one_pos
  le := le_rfl
  core_arithmetic_eq_of_prime_lem_4 := Nat.coprime_one_left 1
  matrix_linear_mem_of_mvpoly_poly_lem_134 := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  polynomial_rings_prop_of_prime_lem_38 := hF.2
  mvpoly_poly_ideal_eq_zero_lem_18 := Or.inl ⟨rfl, rfl⟩

theorem prime_lt_lem : wittMvpolyPolyDef_68 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [wittMvpolyPolyDef_68]

theorem witt_subspace_mem_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : WittSubspaceNs1056.ArtinGaloisNs444 p) (hQ : WittSubspaceNs1056.IsWeightedHomogCoeffEqZeroPred p a b E Q) :
    WittSubspaceNs1056.IsCoreArithmeticEqPred10 p a b Q ∈ submoduleAbsDef_16 p wittPrimeDef_4 (MatrixLinearNs370.AlgClosureLoc6 p) (wittMvpolyPolyDef_68 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (WittSubspaceNs1056.IsCoreArithmeticEqPred10 p a b Q).IsWeightedHomogeneous (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v)
      ((E : ℝ) / p) := by
    rw [WittSubspaceNs1056.IsCoreArithmeticEqPred10, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine WittSubspaceNs1056.weighted_homog_sum_mem_of_mvpoly_poly_lem _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (WittSubspaceNs1056.weighted_homog_eq_of_prime_lem a b _ (hQ j).1).mul ((WittSubspaceNs1056.weighted_homog_eq_of_prime_lem_2 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact supp_iff_lem_32.2 fun m hm => hh (mem_support_iff.1 hm)

theorem witt_subspace_eq_of_prime_lem_94 (p : ℕ) [Fact p.Prime] :
    IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) = X (WittSubspaceNs1056.IsNormLePred22 1 0) ^ p := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show wittPrimeDef_20 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem witt_subspace_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (K : ℕ) :
    IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K ∈ submoduleAbsDef_16 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p)
    (fun v : ConvexMeasureNs106 (wittPrimeDef_20 2) => (1 : Fin 2 → ℝ) v.1.1 * val_iff_lem_160 p v) (WittSubspaceNs1056.IsNormLePred22 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (WittSubspaceNs1056.IsNormLePred22 1 0).1.1 * val_iff_lem_160 p (WittSubspaceNs1056.IsNormLePred22 1 0))) = (K : ℝ) := by
    have hd : val_iff_lem_160 p (WittSubspaceNs1056.IsNormLePred22 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [witt_subspace_eq_of_prime_lem_94]
  exact supp_iff_lem_32.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeff_mem_of_witt_prime_lem_4 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (CoreArithmeticNs16 K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ idealWittPrimeDef p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : ConvexMeasureNs106 (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : ConvexMeasureNs106 (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : ConvexMeasureNs106 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * val_iff_lem_160 p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : ConvexMeasureNs106 (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * val_iff_lem_160 p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * val_iff_lem_160 p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * val_iff_lem_160 p v₁) =
        (ν : ℝ) := by
      have h0 : val_iff_lem_160 p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : val_iff_lem_160 p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact supp_iff_lem_72.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, ideal_eq_lem_354, ideal_eq_lem_354]

theorem witt_subspace_prop_lem_844 (h2 : WittSubspaceNs1056.IsMvpolyPolySqrtExistsPred) (hS : WittSubspaceNs1056.IsMvpolyPolyPrimeEqZeroPred2) (hD : WittSubspaceNs1056.IsMvpolyPolyWeightedHomogExistsPred24) (hE : WittSubspaceNs1056.IsPrimeMemPred18) (h3 : WittSubspaceNs1056.IsMvpolyPolyPrimeExistsPred26)
    (IsConvexMeasureExistsPred82 : WittSubspaceNs1056.IsPolyPrimeEqPred2) : IsMvpolyPolySqrtExistsPred2 := by
  intro p _ d ν F x y hF hd hν hp h_step_hyp_58940 hxy
  have hΦ : Data2 1 1 d F := witt_subspace_prop_of_mvpoly_poly_lem_320 hF hd
  have prop_fld_1748 : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ h_step_hyp_58940 prop_fld_1748
  obtain ⟨Q, E, T, hT, h_le_hyp_12414, hiso, h_mem_hyp_680, hind, coeff_ne_zero_of_val_lem⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ h_step_hyp_58940 hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ h_step_hyp_58940 hν hp hT h_le_hyp_12414 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ h_step_hyp_58940 prop_fld_1748 hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, WittSubspaceNs1056.IsCoreArithmeticEqPred10 p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have h_exp_le_hyp_114 : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at h_mem_hyp_680
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at h_mem_hyp_680
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [prime_lt_lem] at h
  · have hq := witt_subspace_mem_of_prime_lem_6 p 1 1 E Q hiso
    rw [prime_lt_lem] at hq
    exact witt_subspace_mem_lem_150 (witt_subspace_mem_of_prime_lem p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) ^ K' * WittSubspaceNs1056.IsCoreArithmeticEqPred10 p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (wittIdealPrimeDef p 2 F).coeff 0 ^ (p * (ν - j)) * (wittIdealPrimeDef p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeff_mem_of_witt_prime_lem_4 p (wittIdealPrimeDef p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p (wittPrimeDef_20 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X 1) = WittSubspaceNs1056.IsCoreArithmeticEqPred10 p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [witt_subspace_eq_of_prime_lem_94, WittSubspaceNs1056.IsCoreArithmeticEqPred10, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (WittSubspaceNs1056.IsNormLePred22 1 0) ^ p = WittSubspaceNs1056.lo p (X 1 ^ p)
      rw [map_pow, WittSubspaceNs1056.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [h_step_hyp_40868, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) coeff_ne_zero_of_val_lem
    show WittSubspaceNs1056.artin_galois_mem_of_mvpoly_poly_lem_22 p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [IsConvexMeasureExistsPred82]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p y).1 h)

end Arithmetic2.Roth
