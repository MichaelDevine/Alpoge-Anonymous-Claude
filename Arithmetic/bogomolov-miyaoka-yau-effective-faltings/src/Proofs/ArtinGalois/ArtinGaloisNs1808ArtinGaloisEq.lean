import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.ArtinGaloisNs1808

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_654 (v : k → ℝ) (hm : ∀ a a', v (a * a') = v a * v a') (a : k) (n : ℕ) :
    v (a ^ (n + 1)) = v a ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hm, ih]; ring

theorem sum_mem_lem_46 (X : Frame k K) (hx : Transcendental k X.x) (ψ : K) (c : k)
    (h1 : IsArtinGaloisEqPred242 X ψ) (h2 : IsArtinGaloisEqPred242 X (c • ψ)) : mvpoly_poly_eq_lem_4 X (c • ψ) = C c * mvpoly_poly_eq_lem_4 X ψ := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k X.x) : k[X] → k⟮X.x⟯) := by
    intro p q hpq
    have h := congrArg (algebraMap k⟮X.x⟯ K) hpq
    rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at h
    exact (transcendental_iff_injective.mp hx) h
  apply hinj
  rw [h2, map_mul, aeval_C, h1, LinearMap.map_smul_of_tower, Algebra.smul_def]

theorem artin_galois_eq_lem_1432 (v : k → ℝ) (core_arithmetic_eq_lem_15176 : ∀ a, 0 ≤ v a) (hm : ∀ a a', v (a * a') = v a * v a')
    (a : k) (p : k[X]) (c : k) (ρ : ℝ) : matrix_linear_dvd_of_ideal_prime_lem v (C a * p) c ρ = v a * matrix_linear_dvd_of_ideal_prime_lem v p c ρ := by
  unfold matrix_linear_dvd_of_ideal_prime_lem
  rw [Real.mul_iSup_of_nonneg (core_arithmetic_eq_lem_15176 a)]
  congr 1
  ext j
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, hm, mul_assoc]

theorem core_arithmetic_le_lem_5462 (v : k → ℝ) (core_arithmetic_eq_lem_15176 : ∀ a, 0 ≤ v a) (p : k[X]) (c : k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ matrix_linear_dvd_of_ideal_prime_lem v p c ρ :=
  Real.iSup_nonneg fun j => mul_nonneg (core_arithmetic_eq_lem_15176 _) (pow_nonneg hρ j)

end Arithmetic2.Parshin.Val.ArtinGaloisNs1808

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial ArtinGaloisNs1808
open scoped NNReal Classical

theorem polynomial_rings_eq_lem_1614 : IsCoreArithmeticEqPred642 := by
  intro hO hF k K _ _ _ _ X s b hb v core_arithmetic_eq_lem_15176 _ hm w φ hφ a
  have hx : Transcendental k X.x := (hO k K X s b hb).1
  have hfac : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ →
      (0 ≤ ⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem v (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) ∧
      (⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem v (mvpoly_poly_eq_lem_4 X ((a • φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) =
        v a * ⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem v (mvpoly_poly_eq_lem_4 X ((φ * derivDef_8 X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ)) := by
    intro c ρ hρ
    refine ⟨Real.iSup_nonneg fun i => Real.rpow_nonneg (core_arithmetic_le_lem_5462 v core_arithmetic_eq_lem_15176 _ c hρ) _, ?_⟩
    rw [Real.mul_iSup_of_nonneg (core_arithmetic_eq_lem_15176 a)]
    congr 1
    ext i
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (a • φ * derivDef_8 X b ^ w) ^ (i.1 + 1) = a ^ (i.1 + 1) • (φ * derivDef_8 X b ^ w) ^ (i.1 + 1) := by
      rw [smul_mul_assoc, _root_.smul_pow]
    have h1 := (hF k K X s b hb w φ hφ (i.1 + 1)).1
    have h2 := (hF k K X s b hb w (a • φ) ((X.R w 0).smul_mem a hφ) (i.1 + 1)).1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h2 ⊢
    rw [sum_mem_lem_46 X hx _ _ h1 h2, artin_galois_eq_lem_1432 v core_arithmetic_eq_lem_15176 hm, artin_galois_eq_lem_654 v hm,
      Real.mul_rpow (pow_nonneg (core_arithmetic_eq_lem_15176 a) _) (core_arithmetic_le_lem_5462 v core_arithmetic_eq_lem_15176 _ c hρ)]
    congr 1
    have he : (1 / (i.1 + 1 : ℝ)) = ((i.1 + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [he, Real.pow_rpow_inv_natCast (core_arithmetic_eq_lem_15176 a) (Nat.succ_ne_zero _)]
  have hq : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ (ρ / ∏ j, max ρ (v (c - b j))) ^ w := fun c ρ hρ =>
    pow_nonneg (div_nonneg hρ (Finset.prod_nonneg fun j _ => le_max_of_le_left hρ)) w
  have hgs : ∀ (c : k) (ρ : ℝ), 0 ≤ ρ → 0 ≤ subsetLogPrice v X b w φ c ρ ∧ subsetLogPrice v X b w (a • φ) c ρ = v a * subsetLogPrice v X b w φ c ρ := by
    intro c ρ hρ
    unfold subsetLogPrice
    refine ⟨mul_nonneg (hfac c ρ hρ).1 (hq c ρ hρ), ?_⟩
    rw [(hfac c ρ hρ).2, mul_assoc]
  refine ⟨hgs, Real.iSup_nonneg fun π => (hgs _ _ (core_arithmetic_eq_lem_15176 _)).1, ?_⟩
  unfold mkPlacedTensor
  rw [Real.mul_iSup_of_nonneg (core_arithmetic_eq_lem_15176 a)]
  congr 1
  ext π
  exact (hgs _ _ (core_arithmetic_eq_lem_15176 _)).2

end Arithmetic2.Parshin.Val
