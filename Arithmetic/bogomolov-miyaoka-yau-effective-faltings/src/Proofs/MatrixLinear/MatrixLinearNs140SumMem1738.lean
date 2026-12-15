import Proofs.PolynomialRings.MatrixLinearNs140MvpolyPoly372
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140

open Arithmetic2.CoreArithmeticNs3662 Polynomial

theorem sum_mem_lem_1738 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (P : Place k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.nat_deg_exists_lem t = -n)
    (hreg : ∀ Q : Place k F, Q ≠ P → Q.suppSumProdDef 0 t) : (core_arithmetic_eq_lem_300 k t).artinGaloisDef_748 = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Place.artin_galois_eq_zero_lem_4] at hP
    omega
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_eq_single P]
  · rw [supp_eq_lem hL.val_fld_6160 ht, hP]
    omega
  · intro Q _ hQ
    rw [supp_eq_lem hL.val_fld_6160 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem core_arithmetic_lt_lem_206 {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b) (coeff_ne_zero_of_val_lem : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [ArtinGaloisNs2148.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => coeff_ne_zero_of_val_lem ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem matrix_linear_ne_zero_of_coprime_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : ArtinGaloisNs2148.MatrixLinearNs1476 F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, Place.artin_galois_eq_zero_lem_4] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, Place.artin_galois_eq_zero_lem_4] at this
    omega
  have heq : y ^ a + ∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [ArtinGaloisNs2148.CombinatoricsGraphNs350, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.suppSumProdDef (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.sum_mem_lem_1008 hL.artinGaloisDef_482 _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := core_arithmetic_lt_lem_206 (by omega) hab hp hp0
    have hxp : P.suppSumProdDef ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.artin_galois_eq_lem_18 hL.val_eq_lem_308 hx0, hIs.pole.1]))
    have hyp : P.suppSumProdDef ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.artin_galois_eq_lem_18 hL.val_eq_lem_308 hy0, hIs.pole.2]))
    refine P.sum_mem_lem_1812 ?_ (P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hL.val_fld_270 _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.nat_deg_exists_lem (y ^ a) = (a : ℤ) * -b := by rw [P.artin_galois_eq_lem_18 hL.val_eq_lem_308 hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have h_nonempty_hyp_44 : (∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left h_nonempty_hyp_44
  rw [← P.artin_galois_eq_lem_102 hL.val_eq_lem_308, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem nat_deg_eq_lem_140 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (polyMvpolyPolyDef_10 1 (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c)).Monic ∧ (polyMvpolyPolyDef_10 1 (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c)).natDegree = a := by
  have matrix_linear_eq_lem_5150 : polyMvpolyPolyDef_10 1 (ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) =
      X ^ a + ∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [polyMvpolyPolyDef_10, ArtinGaloisNs2148.CombinatoricsGraphNs350, Polynomial.algebraMap_apply, C_mul, C_pow]
  have IsPolyCoeffNatDegLePred6 : (∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [ArtinGaloisNs2148.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [matrix_linear_eq_lem_5150]
  refine ⟨monic_X_pow_add IsPolyCoeffNatDegLePred6, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem mvpoly_poly_nat_deg_eq_lem_32 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (polyMvpolyPolyDef_10 0 (MvPolynomial.C (c (b, 0))⁻¹ * ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c)).Monic ∧
      (polyMvpolyPolyDef_10 0 (MvPolynomial.C (c (b, 0))⁻¹ * ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b := by
    simp only [ArtinGaloisNs2148.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (ArtinGaloisNs2148.IsPolynomialRingsLePred a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have matrix_linear_eq_lem_5150 : polyMvpolyPolyDef_10 0 (MvPolynomial.C (c (b, 0))⁻¹ * ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : polyMvpolyPolyDef_10 0 (MvPolynomial.C (c (b, 0))⁻¹ * ArtinGaloisNs2148.CombinatoricsGraphNs350 a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ ArtinGaloisNs2148.IsPolynomialRingsLePred a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [polyMvpolyPolyDef_10, ArtinGaloisNs2148.CombinatoricsGraphNs350, Polynomial.algebraMap_apply]
    have h_step_hyp_31332 : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * h_step_hyp_31332
  have h_deg_hyp_20 : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have coeff_ne_zero_of_val_lem := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [ArtinGaloisNs2148.IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra IsSumExistsPred28
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact coeff_ne_zero_of_val_lem (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have zmodDef_324 : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr h_deg_hyp_20)
  rw [matrix_linear_eq_lem_5150]
  refine ⟨monic_X_pow_add zmodDef_324, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140
