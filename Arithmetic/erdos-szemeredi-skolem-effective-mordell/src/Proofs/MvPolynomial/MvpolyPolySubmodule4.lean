module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq23
public import Proofs.MvPolynomial.MvpolyPolyAlgHom13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51

variable {g : ℕ}

private theorem poly_complex_lem_2 {σ : Type*} (v : σ → ℂ) (m : σ →₀ ℕ) (c : ℚ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) (monomial m c) : Polynomial ℂ) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ m.degree := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, Finset.prod_pow_eq_pow_sum,
    Polynomial.algebraMap_apply, map_mul, map_prod, mul_assoc]

private theorem poly_complex_of_mvpoly_lem_2 {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).coeff k =
      aeval v (homogeneousComponent k P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [poly_complex_lem_2, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.degree = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem poly_complex_of_mvpoly_lem {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (t : ℂ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).eval t =
      aeval (fun a => t * v a) P := by
  have h := comp_aeval_apply (f := fun a => Polynomial.C (v a) * Polynomial.X)
    ((Polynomial.aeval t).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun w => aeval w P) (funext fun a => ?_)
  simp only [AlgHom.restrictScalars_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

private theorem aeval_of_mvpoly_lem_12 {M : ℕ} (P : MvPolynomial (aux_sym_10374 g M) ℚ) (x : aux_sym_1936 g) :
    (aeval (aux_sym_3115 M) P).1 x = aeval (fun a => x.1 none * matrixComplexDef_138 M (matrixDef_67 x.1) a) P := by
  have h := comp_aeval_apply (f := aux_sym_3115 (g := g) M) ((AuxNs6910.aux_sym_42 x).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply] at h
  change AuxNs6910.aux_sym_42 x _ = _
  rw [h]
  exact congrArg (fun w => aeval w P) (funext fun a => aux_eq_lem_710 M a x)

private theorem mvpoly_poly_eq_zero_of_submodule_lem {M : ℕ} {s : Finset (aux_sym_765 g)}
    (hs : (aux_sym_7552 g M : Set (aux_sym_765 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))) (s : Set (aux_sym_765 g)))
    (f : Frame g M) :
    ∃ q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (auxDef_4242 g * (q.natDegree - i))) ∧
      ∀ τ, AuxNs1421 τ →
        (q.map (aeval (R := ℚ) (matrixComplexDef_138 M τ)).toRingHom).eval (auxDef_8630 M τ f) = 0 := by
  classical
  set A := Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M))
  have hint : IsIntegral A (auxDef_10476 M f) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.span A (s : Set (aux_sym_765 g))) ?_
      (Submodule.fg_span s.finite_toSet) _ fun n hn => ?_
    · intro h
      have h1 : (1 : aux_sym_765 g) ∈ (aux_sym_7552 g M : Set (aux_sym_765 g)) := (aux_sym_7552 g M).one_mem
      rw [hs, h] at h1
      exact one_ne_zero ((Submodule.mem_bot A).mp h1)
    · have hn' : n ∈ (aux_sym_7552 g M : Set (aux_sym_765 g)) := by rw [hs]; exact hn
      rw [← SetLike.mem_coe, ← hs, smul_eq_mul]
      exact (aux_sym_7552 g M).mul_mem (aux_mem_lem_1733                  M f) hn'
  obtain ⟨p, aux_sym_6094, hp⟩ := hint
  have hrep : ∀ i, ∃ P : MvPolynomial (aux_sym_10374 g M) ℚ,
      aeval (aux_sym_3115 M) P = ((p.coeff i : A) : aux_sym_765 g) := by
    intro i
    have h : ((p.coeff i : A) : aux_sym_765 g) ∈ Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M)) :=
      (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hrep
  set n := p.natDegree with hn
  set d := auxDef_4242 g with hd
  let P' : ℕ → MvPolynomial (aux_sym_10374 g M) ℚ := fun i => if i = n then 1 else P i
  have hP' : ∀ i, aeval (aux_sym_3115 M) (P' i) = ((p.coeff i : A) : aux_sym_765 g) := by
    intro i
    by_cases hi : i = n
    · rw [hi]
      show aeval (aux_sym_3115 M) (if n = n then 1 else P n) = _
      simp only [↓reduceIte, map_one]
      rw [hn, aux_sym_6094.coeff_natDegree, OneMemClass.coe_one]
    · simp only [P', hi, ↓reduceIte, hP]
  set q : Polynomial (MvPolynomial (aux_sym_10374 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (homogeneousComponent (d * (n - i)) (P' i)) with h_step_4024
  have hq : ∀ j, q.coeff j =
      if j ∈ Finset.range (n + 1) then homogeneousComponent (d * (n - j)) (P' j) else 0 := by
    intro j
    rw [h_step_4024, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have aux_sym_5980 : q.coeff n = 1 := by
    rw [hq]
    simp [P']
  have aux_sym_1276 : q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [aux_sym_5980]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hq]
    simp only [Finset.mem_range, ite_eq_right_iff]
    intro h
    omega
  refine ⟨q, ?_, fun j => ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, aux_sym_1276, aux_sym_5980]
  · rw [hq, aux_sym_1276]
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · set v := matrixComplexDef_138 M τ
    set J := auxDef_8630 M τ f
    let Φ : MvPolynomial (aux_sym_10374 g M) ℚ → Polynomial ℂ :=
      fun Q => aeval (fun a => Polynomial.C (v a) * Polynomial.X) Q
    have hR : ∑ i ∈ Finset.range (n + 1), Φ (P' i) * (Polynomial.C J * Polynomial.X ^ d) ^ i = 0 := by
      refine Polynomial.funext fun t => ?_
      obtain ⟨x, h_step_54702, hxt⟩ := eq_of_matrix_complex_lem_290 hτ t
      have h0 := congrArg (AuxNs6910.aux_sym_42 x) hp
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h0
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, poly_complex_of_mvpoly_lem, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have h1 := aeval_of_mvpoly_lem_12 (P' i) x
      rw [h_step_54702, hxt, hP'] at h1
      have h2 := aux_eq_lem_10688 M f x
      rw [h_step_54702, hxt] at h2
      change _ = (((p.coeff i : A) : aux_sym_765 g)).1 x * ((auxDef_10476 M f).1 x) ^ i
      rw [h1, h2, mul_comm (t ^ d)]
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d * n)) hR
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have aux_sym_7472 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, ← mul_tsub, poly_complex_of_mvpoly_lem_2]
    simp only [Nat.mul_le_mul_left d aux_sym_7472, ↓reduceIte]
    rfl

theorem aux_lem_14727 {g M : ℕ} (hfin : submoduleFinsetDef_6 g M) : numberFieldMatrixRingHomDef_4 g M := by
  obtain ⟨s, hs⟩ := hfin
  exact AuxNs109.of_mvpoly_poly_lem_62 fun f => mvpoly_poly_eq_zero_of_submodule_lem hs f

theorem aux_lem_2189 (hf : auxDef_8410) : AuxNs109.mvpolyPolyCoeffDef_25 := by
  intro g _
  obtain ⟨M₁, hM₁⟩ := hf g
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdvd f => ?_⟩
  have h_step_35330 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : M₁ ≤ M := (by omega : M₁ ≤ 4 * (M₁ + 1)).trans (Nat.le_of_dvd hM hdvd)
  obtain ⟨s, hs⟩ := (hM₁ M hM hle h_step_35330).1
  exact mvpoly_poly_eq_zero_of_submodule_lem hs f

theorem aux_lem_3458 (hf : auxDef_8410) : auxDef_6643 :=
  AuxNs109.aux_lem_4671 (aux_lem_2189 hf)

end aux_sym_5167.aux_sym_6953
