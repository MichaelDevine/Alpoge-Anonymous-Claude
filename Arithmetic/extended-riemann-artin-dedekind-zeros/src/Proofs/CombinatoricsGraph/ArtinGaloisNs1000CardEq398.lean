module

public import Proofs.ArtinGalois.ArtinGaloisNs38CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38

theorem card_eq_lem_398 (n g : ℕ) :
    Fintype.card (ArtinGaloisStruct386 n g) = (IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem card_eq_lem_66 (n g : ℕ) :
    Fintype.card (ArtinGaloisStruct356 n g) = (Finset.univ \ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem card_eq_lem_132 (n g : ℕ) :
    Fintype.card (ArtinGaloisStruct386 n g) + Fintype.card (ArtinGaloisStruct356 n g) = (core_arithmetic_le_lem_14 n + 1) * 2 ^ g := by
  rw [card_eq_lem_398, card_eq_lem_66, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem card_eq_lem_518 (N n M g : ℕ) : cardDef_112 N n M g = N * n * M * Fintype.card (ArtinGaloisStruct386 n g) := by
  simp only [cardDef_112, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_eq_lem_448 (N n M g : ℕ) : cardDef_24 N n M g = N * n * M * Fintype.card (ArtinGaloisStruct356 n g) := by
  simp only [cardDef_24, Fintype.card_prod, Fintype.card_fin]
  ring

theorem combinatorics_graph_eq_lem_2112 (N n M g : ℕ) :
    cardDef_112 N n M g + cardDef_24 N n M g = N * n * M * ((core_arithmetic_le_lem_14 n + 1) * 2 ^ g) := by
  rw [card_eq_lem_518, card_eq_lem_448, ← card_eq_lem_132, mul_add]

theorem combinatorics_graph_le_lem_1220 (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : cardDef_24 N n M g ≤ 60 * cardDef_112 N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := card_le_lem_292 (k := n) (r := core_arithmetic_le_lem_14 n) hn rfl hD
  rw [card_eq_lem_448, card_eq_lem_518, card_eq_lem_66, card_eq_lem_398]
  calc N * n * M * (Finset.univ \ IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (IsCardLePred96 n (core_arithmetic_le_lem_14 n) (2 ^ g) (64 * n)).card) := by ring

theorem card_exists_lem_36 {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (ArtinGaloisStruct386 n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (core_arithmetic_le_lem_14 n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have deriv_coeff_nat_deg_le_lem_6 : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [IsCardLePred96, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    deriv_coeff_nat_deg_le_lem_6]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem combinatorics_graph_le_lem_1868 {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ cardDef_112 N n M g := by
  rw [card_eq_lem_518]
  have h := card_exists_lem_36 hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem combinatorics_graph_prop_lem_472 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) (t : Fin (cardDef_112 N n M g)) :
    IsArtinGaloisNeZeroPred36 β₀ η n (artinGaloisDef_1032 (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := h_le_hyp_860 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [artinGaloisDef_1032, h0, Nat.zero_sub]

theorem combinatorics_graph_prop_lem_1444 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hη : 0 < η) (h_eq_hyp_2760 : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (cardDef_24 N n M g)) (b : Bool) :
    IsArtinGaloisNeZeroPred36 β₀ η n (artinGaloisDef_1230 (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have h_le_hyp_4854 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact h_eq_hyp_2760
  have matrix_linear_eq_lem_14132 : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (sum_mem_of_prime_lem_34 (k := n) (h := 1) f h_le_hyp_860 h_step_hyp_11720 one_pos hη (r := core_arithmetic_le_lem_14 n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD h_le_hyp_4854 2 ⌈x⌉₊ matrix_linear_eq_lem_14132).2 _

theorem combinatorics_graph_prop_of_sum_lem_24 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem sum_mem_lem_1348 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ sumDef_292 β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (artinGaloisDef_898 β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := artin_galois_le_lem_656 (k := n) f h_le_hyp_860 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold sumDef_292 at h
  simp only [combinatorics_graph_prop_of_sum_lem_24] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem combinatorics_graph_prop_of_sum_lem_34 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (cardDef_112 N n M g), ((artinGaloisDef_1032 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (ArtinGaloisStruct386 n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (cardDef_112 N n M g), ((artinGaloisDef_1032 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × ArtinGaloisStruct386 n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem combinatorics_graph_le_lem_972 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ sumDef_292 β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ sumDef_292 β₀ η (artinGaloisDef_1032 (n := n) (M := M) f g) := by
  have h := sum_mem_lem_1348 f h_le_hyp_860 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (ArtinGaloisStruct386 n g) := by exact_mod_cast card_exists_lem_36 hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((cardDef_112 N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (ArtinGaloisStruct386 n g) := by
    rw [card_eq_lem_518]; push_cast; ring
  unfold sumDef_292
  simp only [combinatorics_graph_prop_of_sum_lem_34, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (ArtinGaloisStruct386 n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (ArtinGaloisStruct386 n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
