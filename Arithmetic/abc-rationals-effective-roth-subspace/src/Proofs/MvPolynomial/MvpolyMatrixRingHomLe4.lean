import Proofs.WittVector.WittNumberFieldMvpoly51
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open MvPolynomial

theorem mvpoly_le_lem_89 {σ R : Type*} [CommSemiring R] (s : σ) :
    (X s : MvPolynomial σ R).totalDegree ≤ 1 :=
  (totalDegree_monomial_le _ _).trans (by simp)

theorem mvpoly_eq_zero_lem_16 {σ R : Type*} [CommRing R] (n : ℤ) :
    (n : MvPolynomial σ R).totalDegree = 0 := by
  rw [← map_intCast (C : R →+* MvPolynomial σ R) n, totalDegree_C]

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem mvpoly_le_of_matrix_lem_10 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (auxDef_4939 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvpoly_le_lem_89 _)

theorem mvpoly_le_lem_222 (j : Fin N) : (aux_sym_10500 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (AuxNs2444 N q d) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvpoly_eq_zero_lem_16, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvpoly_le_lem_89 _
    _ = N - 1 := by simp

theorem mvpoly_le_lem_282 (f : Fin q) :
    (aux_sym_8391 (d := d) R f : MvPolynomial (AuxNs2444 N q d) R).totalDegree ≤ q * N := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _f' ∈ Finset.univ.erase f, N := Finset.sum_le_sum fun f' _ =>
         (totalDegree_finsetProd _ _).trans
        ((Finset.sum_le_sum fun i _ => mvpoly_le_lem_89 _).trans (by simp))
    _ ≤ ∑ _f' : Fin q, N := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = q * N := by simp

theorem mvpoly_le_of_matrix_lem_7 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ)
    (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (e G r : ℕ) (x : auxDef_4446 N q d) :
    (mvpolyMatrixSumDef_3 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ e G r x).totalDegree ≤ q * N * G + e + r + q * N + N + 2 := by
  have hX : ∀ l : AuxNs2444 N q d, (X l : MvPolynomial (AuxNs2444 N q d)
      R).totalDegree ≤ 1 := mvpoly_le_lem_89
  have h_step_26865 : ∀ l l' : AuxNs2444 N q d, (X l * X l' : MvPolynomial (AuxNs2444 N q d)
      R).totalDegree ≤ 2 := fun l l' =>
    (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (AuxNs2444 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have hxi : ∀ j : Fin N, (aux_sym_10500 (q := q) (d := d) R j).totalDegree ≤ N - 1 := mvpoly_le_lem_222
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨f, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (AuxNs2444.aux_sym_2 ρ); have := mvpoly_le_of_matrix_lem_10 (d := d) B (h_step_30785 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_step_26865 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (AuxNs2444.aux_sym_2 ρ) : MvPolynomial (AuxNs2444 N q d) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (AuxNs2444.aux_sym_2 ρ) : MvPolynomial (AuxNs2444 N q d) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX AuxNs2444.aux_sym_5344
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hp : (∏ f : Fin q, ∏ i : Fin N, (X (AuxNs2444.u f i) : MvPolynomial (AuxNs2444 N q d) R) ^
          G).totalDegree ≤
          q * N * G := by
        refine (totalDegree_finsetProd _ _).trans ?_
        calc _ ≤ ∑ _f : Fin q, N * G := Finset.sum_le_sum fun f _ =>
               (totalDegree_finsetProd _ _).trans
              ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
                (Nat.mul_le_mul_left G (hX _))).trans (by simp))
          _ = q * N * G := by simp [mul_assoc]
      have := hX AuxNs2444.aux_sym_18
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have hp := totalDegree_pow (C (M : R) : MvPolynomial (AuxNs2444 N q d) R) r
      rw [hC, mul_zero] at hp
      have := mvpoly_le_of_matrix_lem_10 (d := d) B f i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (AuxNs2444.u f i) : MvPolynomial (AuxNs2444 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (AuxNs2444.y' f i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
      have := hX (AuxNs2444.A f); have := mvpoly_le_lem_282 (R := R) (N := N) (d := d) f; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_step_26865 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ ((h_step_26865 _ _).trans (by omega)))
      refine (totalDegree_mul _ _).trans ?_
      rw [hC, zero_add]
      refine (totalDegree_add _ _).trans (max_le ((hxi j₂).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hxi j₁; rw [hC]; omega
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [hC]; omega))
      exact (totalDegree_add _ _).trans (max_le ((h_step_26865 _ _).trans (by omega)) ((h_step_26865 _ _).trans (by
          omega)))

end

theorem aux_mono_lem_23 (N q d t u : ℕ) : Monotone (auxDef_10616 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [auxDef_10616]
  · show auxDef_10616 N q d t u (j + 1) ≤ auxDef_10616 N q d t u (j + 1) + auxDef_842 N q d t +
      (d - 1) * (4 * (auxDef_10616 N q d t u (j + 1) + auxDef_842 N q d t) + 2 + auxDef_7277 N q d t u)
    omega

theorem aux_le_lem_2397 (N q d t u : ℕ) : ∃ S : ℕ, aux_sym_1369 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    aux_sym_9827 N q t ≤ S ∧ aux_sym_6686 N q t ≤ S ∧ aux_sym_826 N q d t ≤ S ∧ aux_sym_2954 N q d t ≤ S ∧ aux_sym_8122 N q t ≤ S ∧
    auxDef_13917 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega⟩

theorem aux_le_lem_8737 {x S : ℕ} (hS : 10 ≤ S) (hx : x ≤ 9 * S ^ 3) : x ≤ S ^ 8 :=
  calc x ≤ 9 * S ^ 3 := hx
    _ ≤ S * S ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = S ^ 4 := by ring
    _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_lem_24095 : mvpolyMatrixCardDef_9 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hg⟩ := aux_le_lem_2397 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have h_step_23624 : q * N ≤ S ^ 3 := (Nat.mul_le_mul hq hN).trans h2
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_step_15345 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_step_41085 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  rw [hk]
  refine ⟨aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS (by omega),
    aux_le_lem_8737 hS (by omega), fun j hj => aux_le_lem_8737 hS ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  · rcases j with _ | j
    · simp only [auxDef_10505]; omega
    · have hj' : auxDef_10616 N q d t u (j + 1) ≤ auxDef_10616 N q d t u d := aux_mono_lem_23 N q d t u (by omega)
      have : auxDef_10505 N q d t u (j + 1) ≤ auxDef_13917 N q d t u (d + 1) := by
        simp only [auxDef_10505, auxDef_13917, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x
    refine (mvpoly_le_of_matrix_lem_7 B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ _ _ _ x).trans (aux_le_lem_8737 hS ?_)
    have h_step_11686 : q * N * aux_sym_8122 N q t ≤ S ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hq hN) hG).trans (by rw [pow_three, mul_assoc])
    omega

end aux_sym_4781.AuxNs4098
