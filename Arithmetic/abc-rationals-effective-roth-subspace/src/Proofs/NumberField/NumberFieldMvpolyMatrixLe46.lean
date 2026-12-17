import Proofs.WittVector.WittNumberFieldPlace15
import Proofs.MvPolynomial.MvpolyMatrixRingHomLe4

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open MvPolynomial _root_.NumberField

section
variable {R : Type} [CommRing R] {N q d : ℕ}

theorem mvpoly_le_of_matrix_lem_6 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N)
    (b : Fin (N - 1)) : (auxDef_4939 (d := d) R B f i b).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact mvpoly_le_lem_89 _)

theorem mvpoly_le_lem_231 (j : Fin N) :
    (aux_sym_10500 (q := q) (d := d) R j).totalDegree ≤ N - 1 := by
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

theorem mvpoly_prod_le_of_finset_lem_4 (G : ℕ) (s : Finset (Fin q)) :
    (∏ f ∈ s, mvpolyProdDef_9 (N := N) (d := d) R G f).totalDegree ≤ q * N * G := by
  have h : ∀ f : Fin q, (mvpolyProdDef_9 (N := N) (d := d) R G f).totalDegree ≤ N * G := fun f =>
    (totalDegree_finsetProd _ _).trans <| (Finset.sum_le_card_nsmul _ _ G fun i _ =>
        (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (mvpoly_le_lem_89 _)).trans_eq (mul_one G))).trans_eq (by simp)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun f _ =>
      h f).trans ?_)
  rw [smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ (card_finset_fin_le s)

theorem mvpoly_le_of_matrix_lem_9 (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ)
    (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (e G aux_sym_4881 r : ℕ) (x : auxDef_4446 N q d) :
    (mvpolyMatrixSumDef_15 R B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ e G aux_sym_4881 r x).totalDegree ≤ q * N * G + e + r + N + 3 := by
  have hX : ∀ l : AuxNs2444 N q d, (X l : MvPolynomial (AuxNs2444 N q d) R).totalDegree ≤ 1 :=
    mvpoly_le_lem_89
  have h_step_26865 : ∀ l l' : AuxNs2444 N q d, (X l * X l' : MvPolynomial (AuxNs2444 N q d) R).totalDegree ≤ 2 :=
    fun l l' => (totalDegree_mul _ _).trans (by have := hX l; have := hX l'; omega)
  have hC : ∀ a : R, (C a : MvPolynomial (AuxNs2444 N q d) R).totalDegree = 0 := fun a => totalDegree_C a
  have h_step_12434 : ∀ (a : R) (n : ℕ), ((C a) ^ n : MvPolynomial (AuxNs2444 N q d) R).totalDegree = 0 :=
    fun a n => by rw [← map_pow, totalDegree_C]
  have hxi : ∀ j : Fin N, (aux_sym_10500 (q := q) (d := d) R j).totalDegree ≤ N - 1 :=
    mvpoly_le_lem_231
  have hP := mvpoly_prod_le_of_finset_lem_4 (R := R) (N := N) (q := q) (d := d) G
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · refine (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega)) ?_)
    refine (totalDegree_mul _ _).trans ?_
    have := hX (AuxNs2444.aux_sym_2 ρ); have := mvpoly_le_of_matrix_lem_6 (d := d) B (h_step_30785 ρ) i b; omega
  · exact (totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_step_26865 _ _).trans (by omega)))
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
      have := hP Finset.univ
      have := hX AuxNs2444.aux_sym_18
      omega
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := h_step_12434 (M : R) r
      have := mvpoly_le_of_matrix_lem_6 (d := d) B g i b; omega
    · refine (totalDegree_mul _ _).trans ?_
      have hp := (totalDegree_pow (X (AuxNs2444.u g i) : MvPolynomial (AuxNs2444 N q d) R) r).trans
        (Nat.mul_le_mul_left r (hX _))
      have := hX (AuxNs2444.y' g i b); omega
  · fin_cases k
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [h_step_12434]; omega))
      refine totalDegree_finsetSum_le fun g _ => (totalDegree_mul _ _).trans ?_
      have := hX (AuxNs2444.A g)
      have hw : (mvpolyFinsetProdDef_5 (N := N) (d := d) R G g).totalDegree ≤ q * N * G := hP _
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
      exact (totalDegree_add _ _).trans (max_le ((h_step_26865 _ _).trans (by omega))
          ((h_step_26865 _ _).trans (by omega)))

end

theorem aux_mono_lem_129 (N q d t u : ℕ) : Monotone (auxDef_985 N q d t u) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | j
  · simp [auxDef_985]
  · show auxDef_985 N q d t u (j + 1) ≤ auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t +
      (d - 1) * (4 * (auxDef_985 N q d t u (j + 1) + auxDef_12147 N q d t) + 2 + auxDef_8862 N q d t u)
    omega

theorem aux_le_lem_6212 (N q d t u : ℕ) : ∃ S : ℕ, aux_sym_825 N q d t u = S ^ 8 ∧ 10 ≤ S ∧ N ≤ S ∧ q ≤ S ∧ d ≤ S ∧
    aux_sym_4757 N q t ≤ S ∧ aux_sym_4307 N q t ≤ S ∧ aux_sym_8498 N q d t ≤ S ∧ aux_sym_1682 N q d t ≤ S ∧ auxDef_7243 N q t ≤ S ∧
    auxDef_528 N q t ≤ S ∧ auxDef_873 N q d t u (d + 1) ≤ S :=
  ⟨_, rfl, by
      omega, by
        omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

theorem aux_lem_32899 : mvpolyMatrixCardDef := by
  intro N q d t u _ _
  obtain ⟨S, hk, hS, hN, hq, hd, hm, hr, ht, he, hG, hT, hg⟩ := aux_le_lem_6212 N q d t u
  have h1 : S ≤ S ^ 3 := Nat.le_self_pow (by norm_num) S
  have h2 : S * S ≤ S ^ 3 := by
    calc S * S = S * S * 1 := by ring
      _ ≤ S * S * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hN1 : N - 1 ≤ S := by omega
  have hNN : (N - 1) * N ≤ S ^ 3 := (Nat.mul_le_mul hN1 hN).trans h2
  have hNN' : N * (N - 1) ≤ S * S := Nat.mul_le_mul hN hN1
  have h_step_15345 : d * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hd hNN').trans (by rw [pow_three])
  have hq : q ≤ S := (Nat.le_mul_of_pos_right q (by omega)).trans hT
  have h_step_5622 : q * (N * (N - 1)) ≤ S ^ 3 := (Nat.mul_le_mul hq hNN').trans (by rw [pow_three])
  have hL : Fintype.card (AuxNs2444 N q d) = (N - 1) * N + d + d * (N * (N - 1)) + d +
      auxDef_528 N q t + q * (N * (N - 1)) + q + 8 := by
    simp only [AuxNs2444, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, auxDef_528]
    ring
  have hR : Fintype.card (auxDef_4446 N q d) = d * (N * (N - 1)) + d + 2 +
      q * (N * (N - 1)) + 4 := by
    simp only [auxDef_4446, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hk]
  refine ⟨aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS ?_, aux_le_lem_8737 hS (by omega),
    aux_le_lem_8737 hS (by omega), fun j hj => aux_le_lem_8737 hS ?_, ?_⟩
  · rw [hL]; omega
  · rw [hR]; omega
  · rcases j with _ | j
    · simp only [auxDef_1114]; omega
    · have hj' : auxDef_985 N q d t u (j + 1) ≤ auxDef_985 N q d t u d := aux_mono_lem_129 N q d t u (by omega)
      have : auxDef_1114 N q d t u (j + 1) ≤ auxDef_873 N q d t u (d + 1) := by
        simp only [auxDef_1114, auxDef_873, Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; omega
      omega
  · intro R _ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ x
    refine (mvpoly_le_of_matrix_lem_9 B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ _ _ _ _ x).trans
      (aux_le_lem_8737 hS ?_)
    have h_step_41943 : q * N * aux_sym_10916 N q t ≤ S ^ 3 := (Nat.mul_le_mul hT
        ((aux_le_lem_832 q t (by omega)).trans hG)).trans h2
    omega

end aux_sym_4781.AuxNs4098.AuxNs2724
