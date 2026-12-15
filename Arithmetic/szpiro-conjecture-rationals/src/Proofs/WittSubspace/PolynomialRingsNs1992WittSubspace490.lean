import Proofs.PolynomialRings.PolynomialRingsNs1992CoreArithmeticValuesPart2

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def wittSubspaceDef_490 (m : ℕ) : ConvexMeasureNs106 (primeDef_54 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem witt_subspace_eq_lem_1772 {m : ℕ} {v : ConvexMeasureNs106 (primeDef_54 1 (m + 1))} (h : v.1.2 = 0) : v = wittSubspaceDef_490 m := by
  obtain ⟨⟨l, j⟩, core_arithmetic_eq_lem_15176⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem poly_coeff_eq_lem_38 {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (wittSubspaceDef_490 m) : CoreArithmeticNs16 K (primeDef_54 1 (m + 1))) g).coeff (single (wittSubspaceDef_490 m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem witt_subspace_eq_of_prime_lem_134 (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    deg_ne_lem p 1 (single (wittSubspaceDef_490 m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, weight_single, val_iff_lem_160, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [wittSubspaceDef_490, primeDef_54, zero_add, pow_succ]
  field_simp

theorem witt_subspace_eq_lem_738 : IsPrimeSuppAbsEqZeroPred := by
  intro p _ K _ _ m B θ R hB hθ hR IsPolyCoeffNatDegLePred6 hind
  set v0 := wittSubspaceDef_490 m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_step_hyp_3754
  have h_poly_hyp_88 : Polynomial.aeval (X v0 : CoreArithmeticNs16 K (primeDef_54 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : CoreArithmeticNs16 K (primeDef_54 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : CoreArithmeticNs16 K (primeDef_54 1 (m + 1)) →ₐ[K] CoreArithmeticNs16 K (primeDef_54 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_step_hyp_3754] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [witt_subspace_eq_lem_1772 hi']
      simp [v0]
  by_contra coeff_ne_zero_of_val_lem
  have hf : f ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [← h_poly_hyp_88, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h_nat_deg_le_hyp_6 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_poly_hyp_88, poly_coeff_eq_lem_38]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 IsPolyCoeffNatDegLePred6) hmem
    rw [Set.mem_ofPred_eq, witt_subspace_eq_of_prime_lem_134, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with h_step_hyp_58644
  have hk : (p : ℝ) ^ m * θ < k := by rw [h_step_hyp_58644, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [submoduleDef_36, Submodule.mem_comap] at hi
    have matrix_linear_mem_lem_1702 : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : CoreArithmeticNs16 K (primeDef_54 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_poly_hyp_88, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (wittDef_82 p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [wittDef_82]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [mvpoly_poly_eq_lem_4, ev, aeval_X]
      change ((ArtinGaloisNs1088.map (C : K →+* CoreArithmeticNs16 K (primeDef_54 1 (m + 1))) (wittDef_82 p K fun _ => ((i : ℕ) : ℤ)) +
        threeSiteGhzOrWittVar p (primeDef_54 1 (m + 1)) K : ArtinGaloisNs1088 p (Fin 1) (CoreArithmeticNs16 K (primeDef_54 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, ArtinGaloisNs1088.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, matrix_linear_mem_lem_1702] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_step_hyp_6248 : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : CoreArithmeticNs16 K (primeDef_54 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, poly_coeff_eq_lem_38]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, witt_subspace_eq_of_prime_lem_134, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_step_hyp_6248).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd mvpoly_poly_tot_deg_le_lem_206 hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_le_hyp_1468 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end Arithmetic2.PolynomialRingsNs1992
