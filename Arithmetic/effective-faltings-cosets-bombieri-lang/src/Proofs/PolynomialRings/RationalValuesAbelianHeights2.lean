module

public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace PolynomialRingsNs1988

def abelianHeightsDef_2 (g f : BinaryPolynomial) : BinaryPolynomial := mvpoly_poly_tot_deg_le_lem g * derivative f - derivative g * mvpoly_poly_tot_deg_le_lem f

def mvpolyPolyMvpolyDef_170 (f A₀ A₁ : BinaryPolynomial) : BinaryPolynomial := A₀ * abelianHeightsDef_2 A₁ f - A₁ * abelianHeightsDef_2 A₀ f

abbrev mvpolyPolyMvpolyDef_44 : ℚ[X] →+* E := (algebraMap BinaryPolynomial E).comp C

theorem poly_deriv_supp_eq_lem_6 (G : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [mvpoly_poly_tot_deg_le_lem, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem deriv_coeff_eq_zero_lem_6 (c : ℚ[X]) : mvpoly_poly_tot_deg_le_lem (C c) = C (derivative c) := by
  ext1 n
  rw [poly_deriv_supp_eq_lem_6, coeff_C, coeff_C]
  split_ifs <;> simp

theorem polynomial_rings_eq_zero_lem_14 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def polynomialRingsDef_438 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, polynomial_rings_eq_zero_lem_14, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem polynomial_rings_eq_lem_6294 {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem matrix_linear_eq_zero_lem_236 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (polynomialRingsDef_438 δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem polynomial_rings_eq_lem_4802 {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : BinaryPolynomial) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : BinaryPolynomial, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (mvpoly_poly_tot_deg_le_lem g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (mvpolyPolyMvpolyDef_170 f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := matrix_linear_eq_zero_lem_236 δ halg
  have hfd : aevalAeval x ρ (mvpoly_poly_tot_deg_le_lem f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, polynomial_rings_eq_zero_lem_14]
  have h_eq_hyp_322 : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases core_arithmetic_eq_lem_15176 : aevalAeval x ρ A₀ = 0
    · simp [core_arithmetic_eq_lem_15176]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero core_arithmetic_eq_lem_15176))
  rw [hchain A₁, hchain A₀] at h_eq_hyp_322
  apply hW
  simp only [mvpolyPolyMvpolyDef_170, abelianHeightsDef_2, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * h_eq_hyp_322 -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem polynomial_rings_eq_lem_2454 {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap BinaryPolynomial E).comp (C.comp C))) q).symm

theorem mvpoly_poly_eq_lem_994 {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : BinaryPolynomial) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map mvpolyPolyMvpolyDef_44) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, polynomial_rings_eq_lem_2454]
    rfl

theorem log_card_sum_le_lem {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : BinaryPolynomial) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (mvpoly_poly_tot_deg_le_lem g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map mvpolyPolyMvpolyDef_44) = (mvpoly_poly_tot_deg_le_lem g).map mvpolyPolyMvpolyDef_44 := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, poly_deriv_supp_eq_lem_6]
    exact hD _
  rw [mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_994, mvpoly_poly_eq_lem_994, Differential.deriv_aeval_eq, hm, derivative_map]

theorem polynomial_rings_ne_zero_of_lin_indep_deriv_lem (f : BinaryPolynomial) (A : Fin 2 → BinaryPolynomial) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (h_eq_hyp_986 : ∀ g, D (ι g) * ι (derivative f) = ι (mvpoly_poly_tot_deg_le_lem g * derivative f - derivative g * mvpoly_poly_tot_deg_le_lem f))
    (h_eq_hyp_7178 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : mvpolyPolyMvpolyDef_170 f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := h_eq_hyp_986 (A 0)
    have h2 := h_eq_hyp_986 (A 1)
    simp only [mvpolyPolyMvpolyDef_170, abelianHeightsDef_2, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap BinaryPolynomial E (A 0) * h2 - algebraMap BinaryPolynomial E (A 1) * h1 + h
  have core_arithmetic_eq_lem_15176 := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, core_arithmetic_eq_lem_15176, mul_zero]
  have hk := (h_eq_hyp_7178 _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem padic_val_prime_abs_ne_zero_lem_2 (f Q : BinaryPolynomial) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map mvpolyPolyMvpolyDef_44 ∧
      p ∣ Q.map mvpolyPolyMvpolyDef_44}.Finite := by
  classical
  have hinj : Function.Injective mvpolyPolyMvpolyDef_44 := (IsFractionRing.injective BinaryPolynomial E).comp C_injective
  have hQ' : Q.map mvpolyPolyMvpolyDef_44 ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map mvpolyPolyMvpolyDef_44)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map mvpolyPolyMvpolyDef_44}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : mvpolyPolyMvpolyDef_44 (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (mvpolyPolyMvpolyDef_44 (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem polynomial_rings_eq_lem_6588 {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : BinaryPolynomial)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end PolynomialRingsNs1988

open PolynomialRingsNs1988 in
theorem polynomial_rings_eq_lem_5794 : PolynomialRingsNs1988 := by
  intro h_finite_hyp_38 h_step_hyp_17372 _ h_eq_hyp_4994 f A hm hd hc hA combinatoricsGraphDef_90
  obtain ⟨D, -, h_eq_hyp_986, h_eq_hyp_7178⟩ := h_finite_hyp_38 f hd hc
  have hW := polynomial_rings_ne_zero_of_lin_indep_deriv_lem f A hd hA D h_eq_hyp_986 h_eq_hyp_7178
  refine ((h_step_hyp_17372 f).union ((h_eq_hyp_4994 f (A 0) hm hd (combinatoricsGraphDef_90 0)).union ((h_eq_hyp_4994 f (A 1) hm hd (combinatoricsGraphDef_90 1)).union
    (padic_val_prime_abs_ne_zero_lem_2 f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map mvpolyPolyMvpolyDef_44).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, matrix_linear_eq_lem_7668, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨matrix_linear_eq_lem_7668⟩
  obtain ⟨δ, hδ⟩ := polynomial_rings_eq_lem_6294 D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hy
    have h := h_eq_hyp_986 (C c)
    rw [deriv_coeff_eq_zero_lem_6, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ g : BinaryPolynomial, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map mvpolyPolyMvpolyDef_44) := fun g => by rw [mvpoly_poly_eq_lem_994, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138, AdjoinRoot.mk_eq_zero]
    exact hpd
  have matrix_eq_lem_2288 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, matrix_eq_lem_2288, ?_⟩
  rw [polynomial_rings_eq_lem_6588 _ _ _ _ hg0, polynomial_rings_eq_lem_6588 _ _ _ _ hg0]
  refine polynomial_rings_eq_lem_4802 Differential.deriv _ _ f (A 0) (A 1) a matrix_eq_lem_2288 (log_card_sum_le_lem hD _) ?_
  rw [witt_subspace_prop_of_mvpoly_poly_lem_138, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end Arithmetic2.Deduction.RationalValues
