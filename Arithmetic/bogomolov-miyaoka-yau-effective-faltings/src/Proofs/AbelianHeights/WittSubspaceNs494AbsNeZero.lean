module
public import Proofs.PolynomialRings.PolynomialRingsNs496SchemesCurvesEq
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd
public import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs494
open NumberField Height MvPolynomial AbcStatement Arithmetic2.V AdmissibleAbsValues

theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A) (hi : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := z.artin_galois_mem_lem_24 hy hi
  rw [mul_inv_cancel₀ h0, z.tensor_liouville_eq_zero_lem_2] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

theorem polynomial_rings_mem_lem_162 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : CoreArithmeticNs62 K F) (a : ℚ)
    (ha : (a : K) ∈ z.A) : z.val (a : K) = a := by
  have h1 : (a.den : K) * (a : K) = (a.num : K) := by exact_mod_cast Rat.den_mul_eq_num a
  have h2 := z.artin_galois_mem_lem_24 (natCast_mem z.A a.den) ha
  rw [h1, z.artin_galois_eq_lem_28, z.sum_mem_lem] at h2
  have hd : (a.den : F) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  rw [show (a : F) = a.num / a.den from Rat.cast_def a, h2, mul_div_cancel_left₀ _ hd]

theorem abelian_heights_mem_of_mvpoly_poly_lem_2 {K F σ : Type} [Field K] [CharZero K] [Field F] [CharZero F] (z : CoreArithmeticNs62 K F)
    (hq : ∀ a : ℚ, (a : K) ∈ z.A) (x : σ → K) (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℚ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ F) a]
    exact ⟨hq a, polynomial_rings_mem_lem_162 z a (hq a)⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.artin_galois_mem_lem_22 hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.artin_galois_mem_lem_24 hp.1 (hx i), hp.2]⟩

theorem abelian_heights_prop_lem_130 (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (y : P.K) : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y := by
  by_contra h
  have h' : AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim y ρ) :=
    AlgebraicIndependent.option_iff.2 ⟨hρ, h⟩
  exact PolynomialRingsNs496.polynomial_rings_not_lem_6 P.deriv_sum_eq_of_coeff_lem _
    (h'.comp (finSuccEquiv P.n) (finSuccEquiv P.n).injective)

theorem artin_galois_prop_of_mvpoly_poly_lem_316 {K : Type} [Field K] [CharZero K] {n : ℕ} (ρ : Fin n → K) {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range ρ)) y) :
    ∃ (L : ℕ) (Q : Fin (L + 1) → MvPolynomial (Fin n) ℚ), aeval ρ (Q (Fin.last L)) ≠ 0 ∧
      ∑ l, aeval ρ (Q l) * y ^ (l : ℕ) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hy
  have hQ : ∀ l, ∃ Q : MvPolynomial (Fin n) ℚ, aeval ρ Q = (p.coeff l : K) := fun l => by
    have h : (p.coeff l : K) ∈ (aeval (R := ℚ) ρ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff l).2
    exact (AlgHom.mem_range _).1 h
  choose Q hQ using hQ
  refine ⟨p.natDegree, fun l => Q l, ?_, ?_⟩
  · rw [hQ, Fin.val_last, Polynomial.coeff_natDegree]
    exact fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  · simp only [hQ]
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun l => (p.coeff l : K) * y ^ l)]
    simpa [Algebra.smul_def] using hp

theorem log_height_le_lem_32 (P : Pair) {ρ : Fin P.n → P.K} (hρ : AlgebraicIndependent ℚ ρ)
    (F : Type) [Field F] [NumberField F] :
    ∃ (G : Finset P.K) (E C : ℝ), 0 ≤ E ∧ ∀ z : CoreArithmeticNs62 P.K F, (∀ g ∈ G, g ∈ z.A) →
      (∀ a : ℚ, (a : P.K) ∈ z.A) → (∀ i, ρ i ∈ z.A) →
        logHeight (fun b => z.val (P.x b)) ≤
          E * logHeight (Fin.cons 1 (fun i => z.val (ρ i)) : Fin (P.n + 1) → F) + C := by
  classical
  have hrel := fun b => artin_galois_prop_of_mvpoly_poly_lem_316 ρ (abelian_heights_prop_lem_130 P hρ (P.x b))
  choose L Q hlead hsum using hrel
  have h_eq_hyp_7622 := fun b => PolynomialRingsNs496.mvpoly_poly_log_height_le_lem_12 (K := F) (Q b)
  choose e C hC using h_eq_hyp_7622
  refine ⟨Finset.univ.image (fun b => P.x b) ∪
      Finset.univ.image (fun b => (aeval ρ (Q b (Fin.last (L b))))⁻¹), ∑ b, (e b : ℝ),
    ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b),
    Finset.sum_nonneg fun b _ => Nat.cast_nonneg _, fun z hG hq h_step_hyp_61674 => ?_⟩
  set w : Fin P.n → F := fun i => z.val (ρ i)
  have hx : ∀ b, P.x b ∈ z.A := fun b => hG _ (by simp)
  have h_eq_hyp_7032 := fun b l => abelian_heights_mem_of_mvpoly_poly_lem_2 z hq ρ h_step_hyp_61674 (Q b l)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b, logHeight₁ (z.val (P.x b)) ≤
      Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
        (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b) := fun b => by
    have hinv := hG (aeval ρ (Q b (Fin.last (L b))))⁻¹ (by simp)
    have hlv : aeval w (Q b (Fin.last (L b))) ≠ 0 := by
      rw [← (h_eq_hyp_7032 b _).2]
      exact (abs_ne_zero_lem z (h_eq_hyp_7032 b _).1 hinv (hlead b)).1
    have hrel : ∑ l, aeval w (Q b l) * z.val (P.x b) ^ (l : ℕ) = 0 := by
      have h := congrArg z.val (hsum b)
      have hs := Corollaries.GeneratedCotangent.EffectiveForm.MatrixLinearNs1410.sum_mem_lem_4 z Finset.univ (fun l => aeval ρ (Q b l) * P.x b ^ (l : ℕ))
        fun l => mul_mem (h_eq_hyp_7032 b l).1 (pow_mem (hx b) _)
      rw [z.artin_galois_eq_zero_lem_6, hs.2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [z.artin_galois_mem_lem_24 (h_eq_hyp_7032 b l).1 (pow_mem (hx b) _), z.artin_galois_eq_zero_lem_8 (hx b), (h_eq_hyp_7032 b l).2]
    have h1 := PolynomialRingsNs496.log_height_log_le_of_sum_lem (fun l => aeval w (Q b l)) hlv _ hrel
    have h2 := hC b w
    linarith
  calc logHeight (fun b => z.val (P.x b)) ≤ ∑ b, logHeight₁ (z.val (P.x b)) :=
        PolynomialRingsNs496.log_height_sum_le_lem_16 _
    _ ≤ ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) +
          (e b * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) + C b)) :=
        Finset.sum_le_sum fun b _ => witt_subspace_prop_of_mvpoly_poly_lem_138 b
    _ = (∑ b, (e b : ℝ)) * logHeight (Fin.cons 1 w : Fin (P.n + 1) → F) +
          ∑ b, (Multiset.card (archAbsVal (K := F)) * Real.log (L b + 1) + C b) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring

end Corollaries.LogCotangent.WittSubspaceNs494
