import Proofs.WittSubspace.WittSubspaceNs696FieldMvpolyPolyMatrix
import Proofs.MatrixLinear.WittSubspaceNs696TotDegLe
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem matrix_linear_prop_of_matrix_lem_106 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvpolyPolyMatrixDef_118 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact tot_deg_le_lem_42 _)

theorem matrix_linear_prop_lem_1858 (j : Fin N) :
    (mvpolyPolyMatrixDef_48 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (MatrixLinearNs1618 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvpoly_poly_tot_deg_eq_zero_lem_4, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => tot_deg_le_lem_42 _
    _ = N - 1 := by simp

theorem mvpoly_poly_card_le_lem_8 {G : MatrixLinearStruct60 N q r₁ → ℕ} {MatrixLinearNs556 : ℕ} (hG : ∀ g, G g ≤ MatrixLinearNs556)
    (s : Finset (MatrixLinearStruct60 N q r₁)) :
    (∏ g ∈ s, (X (MatrixLinearNs1618.u g) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (MatrixLinearStruct60 N q r₁) * MatrixLinearNs556 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (tot_deg_le_lem_42 _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : MatrixLinearStruct60 N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : MatrixLinearStruct60 N q r₁, MatrixLinearNs556 := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (MatrixLinearStruct60 N q r₁) * MatrixLinearNs556 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem card_tot_deg_le_of_matrix_lem (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q) (M M₀ : ℤ)
    (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : MatrixLinearStruct60 N q r₁ → ℕ) (PolynomialRingsNs1066 MatrixLinearNs556 : ℕ) (hG : ∀ g, G g ≤ MatrixLinearNs556)
    (x : MvpolyPolyMatrixStruct60 N q d r₁) :
    (mvpolyPolyAbsDef_54 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ e G PolynomialRingsNs1066 x).totalDegree ≤
      Fintype.card (MatrixLinearStruct60 N q r₁) * MatrixLinearNs556 + e + r₁ + N + 3 := by
  have hX : ∀ l : MatrixLinearNs1618 N q d r₁, (X l : MvPolynomial (MatrixLinearNs1618 N q d r₁) R).totalDegree ≤ 1 :=
    tot_deg_le_lem_42
  have h_step_hyp_30444 : ∀ l l' : MatrixLinearNs1618 N q d r₁, (X l * X l' : MvPolynomial (MatrixLinearNs1618 N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (MatrixLinearNs1618 N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have h_mvpoly_poly_ne_zero_hyp_6 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (MatrixLinearNs1618 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (mvpolyPolyMatrixDef_48 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    matrix_linear_prop_lem_1858
  have hP := mvpoly_poly_card_le_lem_8 (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (MatrixLinearNs1618.tensor_liouville_eq_lem ρ); have := matrix_linear_prop_of_matrix_lem_106 (d := d) (r₁ := r₁) B (val_fld_3768 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_step_hyp_30444 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (MatrixLinearNs1618.tensor_liouville_eq_lem ρ) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX MatrixLinearNs1618.mvpolyPolyDef_720
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX MatrixLinearNs1618.IsSuppAbsLePred
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_mvpoly_poly_ne_zero_hyp_6 (M : R) r₁
      have := matrix_linear_prop_of_matrix_lem_106 (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (MatrixLinearNs1618.u g) : MvPolynomial (MatrixLinearNs1618 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (MatrixLinearNs1618.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_mvpoly_poly_ne_zero_hyp_6]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (MatrixLinearNs1618.A g)
      have hw : (mvpolyPolyMatrixDef_30 (d := d) R G g).totalDegree ≤ Fintype.card (MatrixLinearStruct60 N q r₁) * MatrixLinearNs556 := hP _
      omega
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

theorem sum_le_lem_196 (N q t : ℕ) (g : MatrixLinearStruct60 N q (kappa5 N t)) : sumDef_402 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold sumDef_402 kappa15
  calc kappa9 N q t * (∑ i, (g.2 i : ℕ) - 1) - kappa8 N q ≤ kappa9 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = kappa9 N q t * N * kappa5 N t := by rw [mul_assoc]

theorem mono_abs_exists_lem_2 (N q d t u : ℕ) : Monotone (kappa18 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [kappa18]
  · show kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u)
    omega

theorem matrix_linear_le_lem_476 (N q d t u : ℕ) : ∃ S : ℕ, kappa22 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    kappa10 N q t ≤ S ∧ kappa5 N t ≤ S ∧ kappa12 N q d t ≤ S ∧ kappa13 N q d t ≤ S ∧ kappa15 N q t ≤ S ∧
    kappa20 N q t ≤ S ∧ kappa19 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem matrix_linear_eq_lem_2388 : IsMatrixCardLePred2 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := matrix_linear_le_lem_476 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_step_hyp_17384 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_step_hyp_6428 : kappa20 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (MatrixLinearStruct60 N q (kappa5 N t)) = kappa20 N q t := by
    simp [MatrixLinearStruct60, kappa20]
  have hL : Fintype.card (MatrixLinearNs1618 N q d (kappa5 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      kappa20 N q t + kappa20 N q t * (N * (N - 1)) + kappa20 N q t + 8 := by
    simp only [MatrixLinearNs1618, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (MvpolyPolyMatrixStruct60 N q d (kappa5 N t)) = d * (N * (N - 1)) + d + 2 +
      kappa20 N q t * (N * (N - 1)) + 4 := by
    simp only [MvpolyPolyMatrixStruct60, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨matrix_linear_le_lem_2044 hS ?_, matrix_linear_le_lem_2044 hS ?_, matrix_linear_le_lem_2044 hS (by omega),
    matrix_linear_le_lem_2044 hS (by omega), fun j hj => matrix_linear_le_lem_2044 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [absDef_462]; omega
    · have hj' : kappa18 N q d t u (j + 1) ≤ kappa18 N q d t u d := mono_abs_exists_lem_2 N q d t u (by omega)
      have : absDef_462 N q d t u (j + 1) ≤ kappa19 N q d t u (d + 1) := by
        simp only [absDef_462, kappa19, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x
    refine (card_tot_deg_le_of_matrix_lem B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ _ _ _ _ (sum_le_lem_196 N q t) x).trans
      (matrix_linear_le_lem_2044 hS ?_)
    have h_step_hyp_47444 : kappa20 N q t * kappa15 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem discr_log_abs_le_lem_30 : DiscrMatrixLogStruct := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold finPlaceDiscrLogDef_2
  linarith

end ExplicitBounds.WittSubspaceNs696
