module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

section Local
variable {k K : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K}

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hk : ∀ c : k, algebraMap k K c ∈ O) {u : K} (hu : u ∈ O) (p : k[X]) :
    aeval u p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial j a ih => simpa [pow_succ, ← mul_assoc] using mul_mem ih hu

private theorem val_eq_lem_216 (hk : ∀ c : k, algebraMap k K c ∈ O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have : IsUnit (⟨algebraMap k K c, hk c⟩ : O) :=
    isUnit_iff_exists_inv.2 ⟨⟨algebraMap k K c⁻¹, hk _⟩, Subtype.ext (by simp [hc])⟩
  exact (O.valuation_eq_one_iff _).1 this

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_286 (hk : ∀ c : k, algebraMap k K c ∈ O) {u : K} (hu : O.valuation u < 1)
    {p : k[X]} (hp : p.coeff 0 ≠ 0) : O.valuation (aeval u p) = 1 := by
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := p)
  have hpq : aeval u p = algebraMap k K (p.coeff 0) + u * aeval u q := by
    have := congrArg (aeval u) hq
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have h_poly_hyp_98 := (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 hk ((O.valuation_le_one_iff u).1 hu.le) q)
  rw [hpq, Valuation.map_add_eq_of_lt_left, val_eq_lem_216 hk hp]
  rw [val_eq_lem_216 hk hp, map_mul]
  exact (mul_le_of_le_one_right' h_poly_hyp_98).trans_lt hu

private theorem matrix_linear_exists_of_deriv_val_lem (hk : ∀ c : k, algebraMap k K c ∈ O) {m : k} (hm : m ≠ 0) {n : ℕ} (hn : n ≠ 0)
    {P : k[X]} {u z : K} (hu : u ∈ O) (hz : z ≠ 0) (hrel : algebraMap k K m * z ^ n = aeval u P)
    (h : O.valuation (aeval u P) = 1 ∨ O.valuation (aeval u (derivative P)) = 1) :
    ∃ c ∈ O, ∃ w ∈ O,
      (z ^ (n - 1))⁻¹ • KaehlerDifferential.D k K u = c • KaehlerDifferential.D k K w := by
  have core_arithmetic_eq_lem_15176 : O.valuation z ^ n = O.valuation (aeval u P) := by
    rw [← hrel, map_mul, val_eq_lem_216 hk hm, one_mul, map_pow]
  have h_eq_hyp_4406 := (O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 hk hu P)
  have h_mem_hyp_2126 : z ∈ O := by
    refine (O.valuation_le_one_iff z).1 (not_lt.1 fun h1 => ?_)
    exact (one_lt_pow₀ h1 hn).not_ge (core_arithmetic_eq_lem_15176 ▸ h_eq_hyp_4406)
  rcases h with h | h
  · have matrix_linear_eq_lem_13028 : O.valuation z = 1 := by
      refine ((O.valuation_le_one_iff z).2 h_mem_hyp_2126).antisymm (not_lt.1 fun h1 => ?_)
      exact (pow_lt_one₀ zero_le h1 hn).ne (core_arithmetic_eq_lem_15176.trans h)
    refine ⟨(z ^ (n - 1))⁻¹, (O.valuation_le_one_iff _).1 (by simp [matrix_linear_eq_lem_13028]), u, hu, rfl⟩
  · set w := aeval u (derivative P)
    have hw : w ≠ 0 := fun h0 => by simp [h0] at h
    have hd : w • KaehlerDifferential.D k K u =
        (algebraMap k K m * n * z ^ (n - 1)) • KaehlerDifferential.D k K z := by
      have := congrArg (KaehlerDifferential.D k K) hrel
      rw [Derivation.map_aeval, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul] at this
      rw [← this, mul_comm (algebraMap k K m), mul_assoc, mul_comm (n : K)]
    have h_step_hyp_36800 : KaehlerDifferential.D k K u =
        w⁻¹ • (algebraMap k K m * n * z ^ (n - 1)) • KaehlerDifferential.D k K z := by
      rw [← hd, smul_smul, inv_mul_cancel₀ hw, one_smul]
    refine ⟨w⁻¹ * (algebraMap k K m * n), ?_, z, h_mem_hyp_2126, ?_⟩
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by simp [w, h])) (mul_mem (hk m) (by simp))
    · have hz' : z ^ (n - 1) ≠ 0 := pow_ne_zero _ hz
      rw [h_step_hyp_36800, smul_smul, smul_smul]
      congr 1
      field_simp
end Local

section CoreArithmeticNs640
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private theorem matrix_linear_prop_lem_1734 {n : ℕ} {φ : k[X]} {m : k} {t y : K} (hm : m ≠ 0) (hφ : IsNatDegEqPred n φ)
    (ht : t ≠ 0) (hy : y ≠ 0) (hrel : algebraMap k K m * y ^ n = aeval t φ) {j : ℕ} (hj : j + 3 ≤ n) :
    Curves.LinearRecurrenceNs k t (t ^ j * (y ^ (n - 1))⁻¹) := by
  have hn : n ≠ 0 := by omega
  simp only [Curves.LinearRecurrenceNs, core_arithmetic_eq_lem_2900, Submodule.mem_iInf]
  intro O hk
  apply Submodule.subset_span
  have hle {x : K} (hx : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 hx
  by_cases h_mem_hyp_2992 : t ∈ O
  · have hloc : O.valuation (aeval t φ) = 1 ∨ O.valuation (aeval t (derivative φ)) = 1 := by
      obtain ⟨a, b, hab⟩ := (PerfectField.separable_iff_squarefree.2 hφ.1 : φ.Separable)
      have hab' := congrArg (aeval t) hab
      simp only [map_add, map_mul, map_one] at hab'
      rcases (hle (artin_galois_mem_of_mvpoly_poly_lem_90 hk h_mem_hyp_2992 φ)).lt_or_eq with h1 | h1
      · right
        have hb : O.valuation (aeval t b * aeval t (derivative φ)) = 1 := by
          rw [eq_sub_of_add_eq' hab', sub_eq_add_neg, Valuation.map_add_eq_of_lt_left, map_one]
          rw [map_one, Valuation.map_neg, map_mul]
          exact (mul_le_of_le_one_left' (hle (artin_galois_mem_of_mvpoly_poly_lem_90 hk h_mem_hyp_2992 a))).trans_lt h1
        rw [map_mul] at hb
        refine le_antisymm (hle (artin_galois_mem_of_mvpoly_poly_lem_90 hk h_mem_hyp_2992 _)) ?_
        rw [← hb]
        exact mul_le_of_le_one_left' (hle (artin_galois_mem_of_mvpoly_poly_lem_90 hk h_mem_hyp_2992 b))
      · exact Or.inl h1
    obtain ⟨c, hc, w, hw, he⟩ := matrix_linear_exists_of_deriv_val_lem hk hm hn h_mem_hyp_2992 hy hrel hloc
    exact ⟨t ^ j * c, mul_mem (pow_mem h_mem_hyp_2992 j) hc, w, hw, by rw [mul_smul, he, smul_smul]⟩
  · have h_mem_hyp_922 : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left h_mem_hyp_2992
    have hu1 : O.valuation t⁻¹ < 1 := by
      refine (hle h_mem_hyp_922).lt_of_ne fun h1 => h_mem_hyp_2992 ?_
      rw [← O.valuation_le_one_iff, ← inv_inv t, map_inv₀, h1, inv_one]
    have h_step_hyp_32032 : aeval t⁻¹ φ.reverse * t ^ φ.natDegree = aeval t φ := by
      let _ : Invertible t := invertibleOfNonzero ht
      simpa [aeval_def, invOf_eq_inv] using eval₂_reverse_mul_pow (algebraMap k K) t φ
    have hc0 : φ.reverse.coeff 0 ≠ 0 := by simpa [coeff_zero_reverse] using hφ.1.ne_zero
    obtain ⟨P, hP, hPc⟩ : ∃ P : k[X], algebraMap k K m * (y * t⁻¹) ^ n = aeval t⁻¹ P ∧
        (P.coeff 0 ≠ 0 ∨ (derivative P).coeff 0 ≠ 0) := by
      rcases hφ.2 with hd | hd
      · refine ⟨φ.reverse, ?_, Or.inl hc0⟩
        rw [mul_pow, ← mul_assoc, hrel, ← h_step_hyp_32032, hd, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]
      · refine ⟨X * φ.reverse, ?_, Or.inr ?_⟩
        · rw [mul_pow, ← mul_assoc, hrel, ← h_step_hyp_32032, ← hd, map_mul, aeval_X, pow_succ, ← mul_assoc,
            mul_assoc (aeval t⁻¹ φ.reverse) (t ^ _), ← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one, mul_comm]
        · simpa [coeff_derivative, coeff_X_mul] using hc0
    have hloc : O.valuation (aeval t⁻¹ P) = 1 ∨ O.valuation (aeval t⁻¹ (derivative P)) = 1 :=
      hPc.imp (polynomial_rings_prop_of_mvpoly_poly_lem_286 hk hu1) (polynomial_rings_prop_of_mvpoly_poly_lem_286 hk hu1)
    obtain ⟨c, hc, w, hw, he⟩ :=
      matrix_linear_exists_of_deriv_val_lem hk hm hn h_mem_hyp_922 (mul_ne_zero hy (inv_ne_zero ht)) hP hloc
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨-t⁻¹ ^ e * c, mul_mem (neg_mem (pow_mem h_mem_hyp_922 e)) hc, w, hw, ?_⟩
    have h_step_hyp_24056 : KaehlerDifferential.D k K t = -(t ^ 2) • KaehlerDifferential.D k K t⁻¹ := by
      rw [Derivation.leibniz_inv, smul_smul, neg_mul_neg, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_smul]
    rw [mul_smul (-t⁻¹ ^ e) c, ← he, smul_smul, h_step_hyp_24056, smul_smul, show j + 3 + e - 1 = j + 2 + e by omega]
    congr 1
    simp only [mul_pow, mul_inv, inv_pow, inv_inv]
    field_simp
    ring
end CoreArithmeticNs640

theorem matrix_linear_eq_lem_5954 : IsWittSubspaceEqPred248 := by
  intro h_step_hyp_40010 h_step_hyp_60506 _ k K _ _ _ _ n φ m t y hn hm hφ hK absDef_164
  obtain ⟨𝓑, rfl, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h_step_hyp_40010 k K hK t absDef_164.transcendental
  obtain ⟨-, h_mem_hyp_2074, -, h_step_hyp_43076, -⟩ := h_step_hyp_60506 k K 𝓑
  rw [h_step_hyp_43076 polynomial_rings_eq_of_mvpoly_poly_lem_560]
  have hrel : algebraMap k K m * y ^ n = aeval 𝓑.t φ := by
    have := absDef_164.root
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_C] at this
    exact sub_eq_zero.1 this
  have matrix_linear_mem_lem_1702 : Transcendental k 𝓑.t := absDef_164.transcendental
  have ht : 𝓑.t ≠ 0 := fun h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_zero)
  have hy : y ≠ 0 := by
    rintro rfl
    refine matrix_linear_mem_lem_1702 ⟨φ, hφ.1.ne_zero, ?_⟩
    rw [← hrel, zero_pow (by omega), mul_zero]
  have hw : (y ^ (n - 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hy)
  have hli : LinearIndependent k ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 : aeval 𝓑.t (C a + C b * X) = 0 := by
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← add_mul] at hab
      simpa [hw] using hab
    have hp : C a + C b * X = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact matrix_linear_mem_lem_1702 ⟨_, coeff_ne_zero_of_val_lem, h0⟩
    exact ⟨by simpa using congrArg (coeff · 0) hp, by simpa using congrArg (coeff · 1) hp⟩
  have hle : Submodule.span k (Set.range ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹]) ≤
      Submodule.span k (Set.range 𝓑.s) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => h_mem_hyp_2074 _ ?_)
    fin_cases i
    · simpa using matrix_linear_prop_lem_1734 hm hφ ht hy hrel (j := 0) (by omega)
    · simpa using matrix_linear_prop_lem_1734 hm hφ ht hy hrel (j := 1) (by omega)
  have : Module.Finite k (Submodule.span k (Set.range 𝓑.s)) := .span_of_finite k (Set.finite_range _)
  calc 2 = finrank k (Submodule.span k (Set.range ![(y ^ (n - 1))⁻¹, 𝓑.t * (y ^ (n - 1))⁻¹])) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ finrank k (Submodule.span k (Set.range 𝓑.s)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card 𝓑.WittSubspaceNs16 := finrank_range_le_card _

end Corollaries.Integral
