import Proofs.WittVector.WittNumberFieldPlace19
import Proofs.MvPolynomial.MvpolyMatrixRingHomLe4
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d r₁ : ℕ}

theorem mvpoly_le_of_matrix_lem_4 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (mvpolyMatrixSumDef_12 (d := d) (r₁ := r₁) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvpoly_le_lem_89 _)

theorem mvpoly_le_lem_263 (j : Fin N) :
    (mvpolyMatrixDetDef_10 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((-1 : MvPolynomial (AuxNs4022 N q d r₁) R) ^ (j : ℕ)).totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_neg, totalDegree_one, mul_zero]
  rw [h1, zero_add, Matrix.det_apply']
  refine totalDegree_finsetSum_le fun σ _ => (totalDegree_mul _ _).trans ?_
  rw [mvpoly_eq_zero_lem_16, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => mvpoly_le_lem_89 _
    _ = N - 1 := by simp

theorem mvpoly_card_le_of_finset_lem {G : auxDef_1885 N q r₁ → ℕ} {aux_sym_1905 : ℕ} (hG : ∀ g, G g ≤ aux_sym_1905)
    (s : Finset (auxDef_1885 N q r₁)) :
    (∏ g ∈ s, (X (AuxNs4022.u g) : MvPolynomial (AuxNs4022 N q d r₁) R) ^ G g).totalDegree ≤
      Fintype.card (auxDef_1885 N q r₁) * aux_sym_1905 := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc _ ≤ ∑ g ∈ s, G g := Finset.sum_le_sum fun g _ =>
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (mvpoly_le_lem_89 _)).trans (by
            rw [mul_one]))
    _ ≤ ∑ g : auxDef_1885 N q r₁, G g := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ ≤ ∑ _g : auxDef_1885 N q r₁, aux_sym_1905 := Finset.sum_le_sum fun g _ => hG g
    _ = Fintype.card (auxDef_1885 N q r₁) * aux_sym_1905 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem mvpoly_card_le_of_matrix_lem (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ)
    (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (e : ℕ) (G : auxDef_1885 N q r₁ → ℕ) (aux_sym_4881 aux_sym_1905 : ℕ) (hG : ∀ g, G g ≤ aux_sym_1905)
    (x : auxDef_11688 N q d r₁) :
    (mvpolyMatrixSumDef_11 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ e G aux_sym_4881 x).totalDegree ≤
      Fintype.card (auxDef_1885 N q r₁) * aux_sym_1905 + e + r₁ + N + 3 := by
  have hX : ∀ l : AuxNs4022 N q d r₁, (X l : MvPolynomial (AuxNs4022 N q d r₁) R).totalDegree ≤ 1 :=
    mvpoly_le_lem_89
  have h_step_26865 : ∀ l l' : AuxNs4022 N q d r₁, (X l * X l' : MvPolynomial (AuxNs4022 N q d r₁)
      R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (AuxNs4022 N q d r₁) R).totalDegree = 0 := fun a =>
      totalDegree_C a
  have h_step_12434 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (AuxNs4022 N q d r₁) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (mvpolyMatrixDetDef_10 (q := q) (d := d) (r₁ := r₁) R j).totalDegree ≤ N - 1 :=
    mvpoly_le_lem_263
  have hP := mvpoly_card_le_of_finset_lem (R := R) (d := d) hG
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (AuxNs4022.aux_sym_2 ρ); have := mvpoly_le_of_matrix_lem_4 (d := d) (r₁ := r₁) B (h_step_30785 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ((h_step_26865 _ _).trans (by
      omega)))
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have hs : (∑ ρ : Fin d, (X (AuxNs4022.aux_sym_2 ρ) : MvPolynomial (AuxNs4022 N q d r₁) R)).totalDegree ≤ 1 :=
        totalDegree_finsetSum_le fun ρ _ => hX _
      have hp := (totalDegree_pow (∑ ρ : Fin d, (X (AuxNs4022.aux_sym_2 ρ) : MvPolynomial (AuxNs4022 N q d r₁) R))
          e).trans
        (Nat.mul_le_mul_left e hs)
      have := hX AuxNs4022.aux_sym_5344
      omega
    · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
      refine (totalDegree_mul _ _).trans ?_
      have := hP Finset.univ
      have := hX AuxNs4022.aux_sym_18
      omega
  · have hgi : (g.2 i : ℕ) ≤ r₁ := Nat.lt_succ_iff.1 (g.2 i).isLt
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_step_12434 (M : R) r₁
      have := mvpoly_le_of_matrix_lem_4 (d := d) (r₁ := r₁) B g.1 i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (AuxNs4022.u g) : MvPolynomial (AuxNs4022 N q d r₁) R) (g.2 i : ℕ)).trans
        (Nat.mul_le_mul_left (g.2 i : ℕ) (hX _))
      have := hX (AuxNs4022.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_step_12434]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (AuxNs4022.A g)
      have hw : (mvpolyFinsetProdDef_4 (d := d) R G g).totalDegree ≤ Fintype.card (auxDef_1885 N q r₁) * aux_sym_1905 := hP _
      omega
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

theorem aux_le_lem_1386 (N q t : ℕ) (g : auxDef_1885 N q (aux_decl_916 N t)) : sumDef_151 N q t g ≤ aux_decl_847 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * aux_decl_916 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, aux_decl_916 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * aux_decl_916 N t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  unfold sumDef_151 aux_decl_847
  calc aux_sym_9521 N q t * (∑ i, (g.2 i : ℕ) - 1) - aux_decl_901 N q ≤ aux_sym_9521 N q t * (∑ i, (g.2 i : ℕ) -
         1) := Nat.sub_le _ _
    _ ≤ aux_sym_9521 N q t * (N * aux_decl_916 N t) := Nat.mul_le_mul_left _ (by omega)
    _ = aux_sym_9521 N q t * N * aux_decl_916 N t := by rw [mul_assoc]

theorem aux_mono_lem_58 (N q d t u : ℕ) : Monotone (aux_decl_731 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [aux_decl_731]
  · show aux_decl_731 N q d t u (j + 1) ≤ aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t +
      (d - 1) * (4 * (aux_decl_731 N q d t u (j + 1) + aux_decl_701 N q d t) + 2 + aux_decl_753 N q d t u)
    omega

theorem aux_le_lem_1896 (N q d t u : ℕ) : ∃ S : ℕ, aux_decl_965 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤
    S ∧
    aux_sym_10064 N q t ≤ S ∧ aux_decl_916 N t ≤ S ∧ aux_decl_672 N q d t ≤ S ∧ aux_sym_9509 N q d t ≤ S ∧ aux_decl_847 N q t ≤ S ∧
    aux_decl_917 N q t ≤ S ∧ aux_decl_1010 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by
      omega, by omega,
    by omega⟩

theorem aux_lem_5722 : mvpolyMatrixCardDef_5 := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := aux_le_lem_1896 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_step_15345 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have h_step_5622 : aux_decl_917 N q t * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hT hNN').trans (by
      rw [pow_three])
  have hcard : Fintype.card (auxDef_1885 N q (aux_decl_916 N t)) = aux_decl_917 N q t := by
    simp [auxDef_1885, aux_decl_917]
  have hL : Fintype.card (AuxNs4022 N q d (aux_decl_916 N t)) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      aux_decl_917 N q t + aux_decl_917 N q t * (N * (N - 1)) + aux_decl_917 N q t + 8 := by
    simp only [AuxNs4022, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  have hR : Fintype.card (auxDef_11688 N q d (aux_decl_916 N t)) = d * (N * (N - 1)) + d + 2 +
      aux_decl_917 N q t * (N * (N - 1)) + 4 := by
    simp only [auxDef_11688, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    ring
  rw [hk]
  refine ⟨aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS (by omega),
    aux_le_lem_8737 hS (by omega), fun j hj => aux_le_lem_8737 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [auxDef_11008]; omega
    · have hj' : aux_decl_731 N q d t u (j + 1) ≤ aux_decl_731 N q d t u d := aux_mono_lem_58 N q d t u (by omega)
      have : auxDef_11008 N q d t u (j + 1) ≤ aux_decl_1010 N q d t u (d + 1) := by
        simp only [auxDef_11008, aux_decl_1010, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x
    refine (mvpoly_card_le_of_matrix_lem B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ _ _ _ _ (aux_le_lem_1386 N q t) x).trans
      (aux_le_lem_8737 hS ?_)
    have h_step_41943 : aux_decl_917 N q t * aux_decl_847 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT hG).trans h2
    rw [hcard]
    omega

theorem aux_lem_17355 : numberFieldMatrixLogDef := by
  intro F _ _ q N B
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have hB : 0 ≤ Real.log (matrixISupDef_3 B) := Real.log_nonneg (le_max_left _ _)
  refine ⟨hD, ?_⟩
  unfold matrixLogDef_2
  linarith

end aux_sym_4781.AuxNs4098
