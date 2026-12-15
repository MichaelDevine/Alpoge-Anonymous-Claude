import Proofs.WittSubspace.WittSubspaceNs696FieldSubmoduleWittMvpoly
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open MvPolynomial

theorem tot_deg_le_lem_42 {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem mvpoly_poly_tot_deg_eq_zero_lem_4 {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem matrix_linear_prop_of_matrix_lem_282 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (monoDef_8 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact tot_deg_le_lem_42 _)

theorem mvpoly_poly_tot_deg_eq_zero_lem_12 (j : Fin N) : (mvpolyPolyMatrixDef_156 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (MatrixLinearNs966 N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvpoly_poly_tot_deg_eq_zero_lem_4, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => tot_deg_le_lem_42 _
    _ = N - 1 := by simp

theorem matrix_linear_prop_lem_2006 (f : Fin q) :
    (mvpolyPolyMatrixDef_106 (d := d) R f : MvPolynomial (MatrixLinearNs966 N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => tot_deg_le_lem_42 _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem tot_deg_le_of_matrix_lem (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ)
    (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : MatrixLinearStruct120 N q d) :
    (mvpolyPolyAbsDef_6 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : MatrixLinearNs966 N q d, (X l : MvPolynomial (MatrixLinearNs966 N q d)
      R).totalDegree ≤ 1 := tot_deg_le_lem_42
  have h_step_hyp_30444 : ∀ l l' : MatrixLinearNs966 N q d, (X l * X l' : MvPolynomial (MatrixLinearNs966 N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (MatrixLinearNs966 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (mvpolyPolyMatrixDef_156 (q := q) (d := d) R j).totalDegree ≤ N - 1 := mvpoly_poly_tot_deg_eq_zero_lem_12
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (MatrixLinearNs966.tensor_liouville_eq_lem ρ); have := matrix_linear_prop_of_matrix_lem_282 (d := d) B (val_fld_3768 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_step_hyp_30444 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) : MvPolynomial (MatrixLinearNs966 N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ) : MvPolynomial (MatrixLinearNs966 N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX MatrixLinearNs966.mvpolyPolyDef_720
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (MatrixLinearNs966.u f i) : MvPolynomial (MatrixLinearNs966 N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX MatrixLinearNs966.IsSuppAbsLePred
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (MatrixLinearNs966 N q d) R) r
      rw [hC, mul_zero] at hp
      have := matrix_linear_prop_of_matrix_lem_282 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (MatrixLinearNs966.u f i) : MvPolynomial (MatrixLinearNs966 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (MatrixLinearNs966.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (MatrixLinearNs966.A f); have := matrix_linear_prop_lem_2006 (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_step_hyp_30444 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_step_hyp_30444 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h_step_hyp_30444 _ _).trans (by omega)) ((h_step_hyp_30444 _ _).trans (by
          omega)))

end

theorem mono_abs_exists_lem (N q d t u : ℕ) : Monotone (absDef_442 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [absDef_442]
  · show absDef_442 N q d t u (j + 1) ≤ absDef_442 N q d t u (j + 1) + coreArithmeticDef_226 N q d t +
      (d - 1) * (4 * (absDef_442 N q d t u (j + 1) + coreArithmeticDef_226 N q d t) + 2 + absDef_306 N q d t u)
    omega

theorem matrix_linear_le_lem_584 (N q d t u : ℕ) : ∃ S : ℕ, polynomialRingsDef_150 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    coreArithmeticDef_2596 N q t ≤ S ∧ polynomialRingsDef_772 N q t ≤ S ∧ coreArithmeticDef_228 N q d t ≤ S ∧ coreArithmeticDef_776 N q d t ≤ S ∧ matrixLinearDef_1192 N q t ≤ S ∧
    absDef_570 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem matrix_linear_le_lem_2044 {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem matrix_linear_eq_lem_10194 : IsMatrixCardLePred4 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := matrix_linear_le_lem_584 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have h_dvd_hyp_110 : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_step_hyp_17384 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_step_hyp_46516 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨matrix_linear_le_lem_2044 hS ?_, matrix_linear_le_lem_2044 hS ?_, matrix_linear_le_lem_2044 hS (by omega),
    matrix_linear_le_lem_2044 hS (by omega), fun j hj => matrix_linear_le_lem_2044 hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [absDef_432]; omega
    · have hj' : absDef_442 N q d t u (j + 1) ≤ absDef_442 N q d t u d := mono_abs_exists_lem N q d t u (by omega)
      have : absDef_432 N q d t u (j + 1) ≤ absDef_570 N q d t u (d + 1) := by
        simp only [absDef_432, absDef_570, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x
    refine (tot_deg_le_of_matrix_lem B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ _ _ _ x).trans (matrix_linear_le_lem_2044 hS ?_)
    have h_le_hyp_3190 : q * N * matrixLinearDef_1192 N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end ExplicitBounds.WittSubspaceNs696
