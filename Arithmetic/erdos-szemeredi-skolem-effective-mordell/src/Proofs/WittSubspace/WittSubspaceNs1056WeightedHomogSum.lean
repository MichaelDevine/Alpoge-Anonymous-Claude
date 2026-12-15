module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem weighted_homog_sum_mem_of_mvpoly_poly_lem {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi coeff_ne_zero_of_val_lem

theorem weighted_homog_prop_of_mvpoly_poly_lem_8 {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem weighted_homog_prop_of_mvpoly_poly_lem_60 {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem prime_lt_lem_22 (a b : ℕ) (i : Fin 2) : wittMvpolyPolyDef_68 a b i = (Arithmetic2.Roth.wt a b i : ℝ) := by
  fin_cases i <;> simp [wittMvpolyPolyDef_68, Arithmetic2.Roth.wt]

theorem witt_subspace_eq_of_prime_lem_68 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    wittMvpolyPolyDef_68 a b i * val_iff_lem_160 p (IsNormLePred22 i 0) = (Arithmetic2.Roth.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : val_iff_lem_160 p (IsNormLePred22 i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, prime_lt_lem_22]
  field_simp <;> ring

theorem witt_subspace_eq_of_prime_lem_116 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    wittMvpolyPolyDef_68 a b i * val_iff_lem_160 p (IsNormLePred22 i 1) = (Arithmetic2.Roth.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : val_iff_lem_160 p (IsNormLePred22 i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, prime_lt_lem_22]

theorem witt_subspace_eq_of_prime_lem_46 (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (m.mapDomain fun i => IsNormLePred22 i 0) =
      (Finsupp.weight (Arithmetic2.Roth.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : wittMvpolyPolyDef_68 a b (IsNormLePred22 i 0).1.1 * val_iff_lem_160 p (IsNormLePred22 i 0) = (Arithmetic2.Roth.wt a b i : ℝ) / p :=
      witt_subspace_eq_of_prime_lem_68 p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem weighted_homog_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : MatrixLinearNs1918 p}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine weighted_homog_sum_mem_of_mvpoly_poly_lem _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [witt_subspace_eq_of_prime_lem_46, hf (mem_support_iff.1 hm)]

theorem weighted_homog_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (MatrixLinearNs2518 p a b).IsWeightedHomogeneous (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (b : CoreArithmeticNs2718 p)).mul
    ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (IsNormLePred22 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (IsNormLePred22 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (a : CoreArithmeticNs2718 p)).mul
    ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (IsNormLePred22 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) (IsNormLePred22 1 1))
  have h0 : (Arithmetic2.Roth.wt a b 0 : ℝ) = a := by simp [Arithmetic2.Roth.wt]
  have h1 : (Arithmetic2.Roth.wt a b 1 : ℝ) = b := by simp [Arithmetic2.Roth.wt]
  have e1 : (0 : ℝ) + p • (wittMvpolyPolyDef_68 a b 1 * val_iff_lem_160 p (IsNormLePred22 1 0)) + wittMvpolyPolyDef_68 a b 0 * val_iff_lem_160 p (IsNormLePred22 0 1) = a + b := by
    rw [witt_subspace_eq_of_prime_lem_68, witt_subspace_eq_of_prime_lem_116, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (wittMvpolyPolyDef_68 a b 0 * val_iff_lem_160 p (IsNormLePred22 0 0)) + wittMvpolyPolyDef_68 a b 1 * val_iff_lem_160 p (IsNormLePred22 1 1) = a + b := by
    rw [witt_subspace_eq_of_prime_lem_68, witt_subspace_eq_of_prime_lem_116, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold MatrixLinearNs2518
  exact weighted_homog_prop_of_mvpoly_poly_lem_8 (weighted_homog_prop_of_mvpoly_poly_lem_60 t1 e1) (weighted_homog_prop_of_mvpoly_poly_lem_60 t2 e2)

theorem witt_subspace_ne_zero_lem_292 : IsPrimeMemPred18 := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (IsCoreArithmeticEqPred10 p a b Q).IsWeightedHomogeneous (fun v : ConvexMeasureNs106 wittPrimeDef_4 => wittMvpolyPolyDef_68 a b v.1.1 * val_iff_lem_160 p v) ((E : ℝ) / p) := by
    rw [IsCoreArithmeticEqPred10, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine weighted_homog_sum_mem_of_mvpoly_poly_lem _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (weighted_homog_eq_of_prime_lem a b _ (hQ j).1).mul ((weighted_homog_eq_of_prime_lem_2 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact supp_iff_lem_50.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end Arithmetic2.Roth.WittSubspaceNs1056
