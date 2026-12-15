module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Proofs.MatrixLinear.PolynomialRingsNs940PointMatrixLinearMem

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_subspace_ne_zero_lem_140 (i : Fin 2) : val_iff_lem_160 p (IsNormLePred22 i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem witt_subspace_ne_zero_lem_12 (i : Fin 2) : val_iff_lem_160 p (IsNormLePred22 i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem witt_subspace_mem_lem_176 (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (IsNormLePred22 i 0) ^ k : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4) ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (k * (wittMvpolyPolyDef_68 a b i / p)) := by
  have h := supp_abs_exists_lem_4 (PolynomialRingsNs940.mvpoly_poly_supp_mem_lem_18 (p := p) (K := CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (IsNormLePred22 i 0)) k
  rw [witt_subspace_ne_zero_lem_140, mul_one_div] at h
  exact h

theorem witt_subspace_mem_lem_406 (a b : ℕ) (i : Fin 2) :
    (X (IsNormLePred22 i 1) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4) ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (wittMvpolyPolyDef_68 a b i) := by
  have h := PolynomialRingsNs940.mvpoly_poly_supp_mem_lem_18 (p := p) (K := CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (IsNormLePred22 i 1)
  rw [witt_subspace_ne_zero_lem_12, mul_one] at h
  exact h

theorem witt_subspace_mem_of_weighted_homog_lem_2 {a b w : ℕ} {f : MatrixLinearNs1918 p} (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) w) :
    lo p f ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (Arithmetic2.Roth.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [Arithmetic2.Roth.wt]
  have h_step_hyp_18768 : lo p (monomial m (f.coeff m)) = f.coeff m • (X (IsNormLePred22 0 0) ^ m 0 * X (IsNormLePred22 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [h_step_hyp_18768]
  refine Submodule.smul_mem _ _ ?_
  have h := witt_subspace_mem_lem_150 (witt_subspace_mem_lem_176 p a b 0 (m 0)) (witt_subspace_mem_lem_176 p a b 1 (m 1))
  have e0 : wittMvpolyPolyDef_68 a b 0 = (a : ℝ) := rfl
  have e1 : wittMvpolyPolyDef_68 a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (wittMvpolyPolyDef_68 a b 0 / p) + (m 1 : ℝ) * (wittMvpolyPolyDef_68 a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem witt_subspace_ne_zero_lem_294 (a b : ℕ) : MatrixLinearNs2518 p a b ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (IsNormLePred22 i 0) ^ p * X (IsNormLePred22 j 1) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4) ∈
      submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (wittMvpolyPolyDef_68 a b i + wittMvpolyPolyDef_68 a b j) := by
    intro i j
    have h := witt_subspace_mem_lem_150 (witt_subspace_mem_lem_176 p a b i p) (witt_subspace_mem_lem_406 p a b j)
    have hd : wittMvpolyPolyDef_68 a b i + wittMvpolyPolyDef_68 a b j = (p : ℝ) * (wittMvpolyPolyDef_68 a b i / p) + wittMvpolyPolyDef_68 a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = wittMvpolyPolyDef_68 a b 1 + wittMvpolyPolyDef_68 a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = wittMvpolyPolyDef_68 a b 0 + wittMvpolyPolyDef_68 a b 1 := rfl
  unfold MatrixLinearNs2518
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem poly_mem_lem_14 (a b : ℕ) (f : MatrixLinearNs1918 p) : IsCoreArithmeticEqPred10 p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (MatrixLinearNs2518 p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem witt_subspace_mem_of_prime_lem_6 {a b E : ℕ} {Q : ArtinGaloisNs444 p} (hQ : IsWeightedHomogCoeffEqZeroPred p a b E Q) :
    IsCoreArithmeticEqPred10 p a b Q ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (MatrixLinearNs2518 p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := witt_subspace_mem_lem_150 (witt_subspace_mem_of_weighted_homog_lem_2 p (hQ i).1) (supp_abs_exists_lem_4 (witt_subspace_ne_zero_lem_294 p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem mvpoly_poly_weighted_homog_prop_lem_4 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homog_prop_of_mvpoly_poly_lem_80 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem weighted_homog_prop_of_mvpoly_poly_lem_72 (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (mvpolyPolySuppDef_86 p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := weighted_homog_prop_of_mvpoly_poly_lem_80 p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : mvpolyPolySuppDef_86 p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold mvpolyPolySuppDef_86
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_mem_of_mvpoly_poly_lem_48 (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) :
    (wittMvpolyPolyDef_52 p Φ).coeff 0 ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) ((δ : ℝ) / p) := by
  rw [h_step_hyp_43056 p Φ]
  exact witt_subspace_mem_of_weighted_homog_lem_2 p (mvpoly_poly_weighted_homog_prop_lem_4 _ hΦ)

theorem coeff_mem_of_mvpoly_poly_lem_10 (h_step_hyp_4980 : IsMvpolyPolyDerivEqPred) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) :
    (wittMvpolyPolyDef_52 p Φ).coeff 1 ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_hyp_11622 : (mvpolyPolyMvpolyDef_204 p Φ).IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) δ := mvpoly_poly_weighted_homog_prop_lem_4 _ hΦ
  have h_abs_hyp_36 : ∀ i : Fin 2, Arithmetic2.Roth.wt a b i ≤ δ →
      lo p (pderiv i (mvpolyPolyMvpolyDef_204 p Φ)) ^ p * X (IsNormLePred22 i 1) ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (δ : ℝ) := by
    intro i hi
    have h := witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 (witt_subspace_mem_of_weighted_homog_lem_2 p (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem h_step_hyp_11622 i)) p)
      (witt_subspace_mem_lem_406 p a b i)
    have hwi : wittMvpolyPolyDef_68 a b i = (Arithmetic2.Roth.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - Arithmetic2.Roth.wt a b i : ℕ) : ℝ) / p) + wittMvpolyPolyDef_68 a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (mvpolyPolyMvpolyDef_56 p Φ) ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (δ : ℝ) := by
    have h := witt_subspace_mem_of_weighted_homog_lem_2 p (mvpoly_poly_weighted_homog_prop_lem_4 (Int.castRingHom (CoreArithmeticNs2718 p)) (weighted_homog_prop_of_mvpoly_poly_lem_72 p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [h_step_hyp_4980 p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (h_abs_hyp_36 0 ha) (h_abs_hyp_36 1 hb)) hc

theorem poly_eq_of_mvpoly_lem_44 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : MatrixLinearNs1918 p, polyZmodMvpolyDef p a b l m Ψ = Polynomial.C (CoreArithmeticNs2920 p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (CoreArithmeticNs2718 p)) p
  refine ⟨C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p Ψ) -
    C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * (C (a : CoreArithmeticNs2718 p) * X 0 ^ p * mvpolyPolyMvpolyDef_56 p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) c) : MatrixLinearNs1918 p) ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : CoreArithmeticNs2920 p l m Ψ ^ p = C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * pderiv 0 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p +
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * pderiv 1 (mvpolyPolyMvpolyDef_204 p Ψ) ^ p := by
    unfold CoreArithmeticNs2920
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [polyZmodMvpolyDef, mvpolyPolyDerivDef_54, mvpolyPolyDerivDef_80, map_add, map_sub, map_mul, map_neg]
  ring

theorem witt_subspace_eq_lem_2702 (i : Fin 2) : IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (X i) = X (IsNormLePred22 i 0) ^ p := by
  rw [IsPolynomialRingsExistsPred102, aeval_X]
  show (threeSiteGhzOrWittVar p wittPrimeDef_4 (CoreArithmeticNs2718 p) i).coeff 0 ^ p ^ 1 = X (IsNormLePred22 i 0) ^ p
  rw [pow_one]
  rfl

private theorem witt_subspace_eq_of_prime_lem_108 (i : Fin 2) : lo p (X i) = X (IsNormLePred22 i 0) := rename_X _ _

theorem sum_mem_of_mvpoly_poly_lem_14 (h_step_hyp_47802 : IsPolyWeightedHomogPrimeExistsPred2) (h_step_hyp_51784 : IsPolyPrimeNatDegLePred) (h_step_hyp_49810 : SumStruct62) (h_step_hyp_26398 : IsMvpolyPolyWeightedHomogEqPred)
    (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : ArtinGaloisNs444 p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (CoreArithmeticNs2920 p l m Φ) (mvpolyPolyMvpolyDef_204 p Φ)) (hI : IsPolyWeightedHomogPrimeExistsPred p a b (mvpolyPolyMvpolyDef_204 p Φ) (polyZmodMvpolyDef p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4, lo p ((CoreArithmeticNs2920 p l m Φ ^ p) ^ T) * IsCoreArithmeticEqPred10 p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((wittMvpolyPolyDef_52 p Φ).coeff 0 ^ p) ^ (ν - j) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := poly_eq_of_mvpoly_lem_44 p a b l m Φ
  rw [core_arithmetic_eq_lem_15176] at hI
  obtain ⟨c, hc, -⟩ := h_step_hyp_47802 p a b 0 T 0 (CoreArithmeticNs2920 p l m Φ ^ p) v Q hT
  have log_height_le_lem_26 := h_step_hyp_51784 p a b (p * ν) T (mvpolyPolyMvpolyDef_204 p Φ) (CoreArithmeticNs2920 p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : MatrixLinearNs1918 p, j ≤ T → c j = mvpolyPolyMvpolyDef_204 p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := log_height_le_lem_26 j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := h_step_hyp_26398 p a b δ Φ hΦ
  have hom : IsCoreArithmeticEqPred10 p a b (Polynomial.C (CoreArithmeticNs2920 p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (b : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 0) ^ p -
          C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * C (a : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 0) ^ p) * (wittMvpolyPolyDef_52 p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * C (δ : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 1) -
          C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (δ : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 1)) * (wittMvpolyPolyDef_52 p Φ).coeff 0 ^ p := by
    rw [← core_arithmetic_eq_lem_15176, polyZmodMvpolyDef, map_sub, map_mul, map_mul, hX, hY, poly_mem_lem_14, poly_mem_lem_14]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := h_step_hyp_49810 (CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4) ((wittMvpolyPolyDef_52 p Φ).coeff 0 ^ p) ((wittMvpolyPolyDef_52 p Φ).coeff 1)
    (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (b : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 0) ^ p -
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * C (a : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 0) ^ p)
    (C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) m) * C (δ : CoreArithmeticNs2718 p) * X (IsNormLePred22 0 1) -
      C (algebraMap (ZMod p) (CoreArithmeticNs2718 p) l) * C (δ : CoreArithmeticNs2718 p) * X (IsNormLePred22 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← poly_mem_lem_14 p a b ((CoreArithmeticNs2920 p l m Φ ^ p) ^ T), ← map_mul (IsCoreArithmeticEqPred10 p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_step_hyp_26426 : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((wittMvpolyPolyDef_52 p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j h_step_hyp_26426, map_mul, map_pow, ← h_step_hyp_43056 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, poly_mem_lem_14, hom, hcj]

end

theorem witt_subspace_ne_zero_lem_208 (h_step_hyp_57804 : IsMvpolyPolyDvdPred) (h_step_hyp_47802 : IsPolyWeightedHomogPrimeExistsPred2) (h_step_hyp_51784 : IsPolyPrimeNatDegLePred) (h_step_hyp_49810 : SumStruct62) (h_step_hyp_1552 : IdealMatrixDetStruct) (h_step_hyp_32628 : IsMvpolyPolyWeightedHomogExistsPred24) (h_step_hyp_26398 : IsMvpolyPolyWeightedHomogEqPred) (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) (h_step_hyp_4980 : IsMvpolyPolyDerivEqPred) (h_step_hyp_11842 : IsPrimeSumExistsPred6) (h_step_hyp_22032 : IsPrimeMemPred18) (h_step_hyp_52910 : IsMvpolyPolyWeightedHomogEqZeroPred4) : IsMvpolyPolyPrimeExistsPred26 := by
  intro p _ a b δ ν E T Φ Q hΦ h_step_hyp_58940 hν h_step_hyp_50076 hT h_le_hyp_12414 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_mem_hyp_3054 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have h_eq_hyp_6070 := hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    h_step_hyp_32628 p a b δ Φ hΦ h_step_hyp_58940 h_mem_hyp_3054
  obtain ⟨A₁, h₁⟩ := sum_mem_of_mvpoly_poly_lem_14 p h_step_hyp_47802 h_step_hyp_51784 h_step_hyp_49810 h_step_hyp_26398 h_step_hyp_43056 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := sum_mem_of_mvpoly_poly_lem_14 p h_step_hyp_47802 h_step_hyp_51784 h_step_hyp_49810 h_step_hyp_26398 h_step_hyp_43056 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ Arithmetic2.Roth.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < Arithmetic2.Roth.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have matrix_linear_eq_lem_9940 : p * (2 * δ * T) ≤ Arithmetic2.Roth.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have matrix_linear_eq_lem_662 : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := h_step_hyp_1552 p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.core_arithmetic_eq_of_prime_lem_4 hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (X i) ^ (2 * δ * T) * IsCoreArithmeticEqPred10 p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((wittMvpolyPolyDef_52 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [witt_subspace_eq_lem_2702, ← pow_mul, ← witt_subspace_eq_of_prime_lem_108 p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have h_step_hyp_7622 := coeff_mem_of_mvpoly_poly_lem_48 p h_step_hyp_43056 hΦ.iso
  have h_le_hyp_2018 := coeff_mem_of_mvpoly_poly_lem_10 p h_step_hyp_4980 (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have h_diff_hyp_104 : IsPolynomialRingsExistsPred102 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (X i) ^ (2 * δ * T) * IsCoreArithmeticEqPred10 p a b Q ∈
      submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (((2 * δ * T : ℕ) : ℝ) * wittMvpolyPolyDef_68 a b i + (E : ℝ) / p) := by
    refine witt_subspace_mem_lem_150 ?_ (witt_subspace_mem_of_prime_lem_6 p hiso)
    rw [witt_subspace_eq_lem_2702, ← pow_mul]
    have h := witt_subspace_mem_lem_176 p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * wittMvpolyPolyDef_68 a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (wittMvpolyPolyDef_68 a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (wittMvpolyPolyDef_52 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j ∈
      submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) (wittMvpolyPolyDef_68 a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 h_step_hyp_7622 _) (supp_abs_exists_lem_4 h_le_hyp_2018 _)
  obtain ⟨A', h_step_hyp_20664, hA'⟩ := h_step_hyp_11842 p (wittMvpolyPolyDef_68 a b) ν _
    (fun j => (wittMvpolyPolyDef_52 p Φ).coeff 0 ^ (p * (ν - j)) * (wittMvpolyPolyDef_52 p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * wittMvpolyPolyDef_68 a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) h_diff_hyp_104 hG hF
  refine ⟨2 * δ * T, A', h_le_hyp_12414, fun j => ?_, hA'⟩
  refine PolynomialRingsNs940.matrix_linear_mem_lem_974 (fun _ => le_rfl) ?_ (h_step_hyp_20664 j)
  show ((2 * δ * T : ℕ) : ℝ) * wittMvpolyPolyDef_68 a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + wittMvpolyPolyDef_68 a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end Arithmetic2.Roth.WittSubspaceNs1056
