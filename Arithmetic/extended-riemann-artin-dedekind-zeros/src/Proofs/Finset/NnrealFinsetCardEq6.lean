module

public import Proofs.Measure.MeasureGaloisIntermediateField3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327

open aux_sym_10207 aux_sym_10207.AuxNs214

theorem card_eq_lem_116 (n g : ℕ) :
    Fintype.card (auxDef_8292 n g) = (finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem finset_card_eq_lem_6 (n g : ℕ) :
    Fintype.card (auxDef_7616 n g) = (Finset.univ \ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem card_eq_lem_40 (n g : ℕ) :
    Fintype.card (auxDef_8292 n g) + Fintype.card (auxDef_7616 n g) = (aux_sym_74 n + 1) * 2 ^ g := by
  rw [card_eq_lem_116, finset_card_eq_lem_6, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem card_eq_lem_153 (N n M g : ℕ) : cardDef_143 N n M g = N * n * M * Fintype.card (auxDef_8292 n g) := by
  simp only [cardDef_143, Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_eq_lem_128 (N n M g : ℕ) : cardDef_31 N n M g = N * n * M * Fintype.card (auxDef_7616 n g) := by
  simp only [cardDef_31, Fintype.card_prod, Fintype.card_fin]
  ring

theorem aux_eq_lem_5752 (N n M g : ℕ) :
    cardDef_143 N n M g + cardDef_31 N n M g = N * n * M * ((aux_sym_74 n + 1) * 2 ^ g) := by
  rw [card_eq_lem_153, card_eq_lem_128, ← card_eq_lem_40, mul_add]

theorem aux_le_lem_4272 (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : cardDef_31 N n M g ≤ 60 * cardDef_143 N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := finset_card_le_lem_22 (k := n) (r := aux_sym_74 n) hn rfl hD
  rw [card_eq_lem_128, card_eq_lem_153, finset_card_eq_lem_6, card_eq_lem_116]
  calc N * n * M * (Finset.univ \ finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (finsetDef_340 n (aux_sym_74 n) (2 ^ g) (64 * n)).card) := by ring

theorem card_le_lem_134 {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (auxDef_8292 n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (aux_sym_74 n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have aux_sym_5406 : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [finsetDef_340, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    aux_sym_5406]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem aux_le_lem_6284 {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ cardDef_143 N n M g := by
  rw [card_eq_lem_153]
  have h := card_le_lem_134 hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem aux_lem_10255 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t)) (t : Fin (cardDef_143 N n M g)) :
    auxDef_10122 β₀ η n (auxDef_8807 (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := h_step_3053 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [auxDef_8807, h0, Nat.zero_sub]

theorem aux_lem_29009 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t)) (h_step_10314 : β₀ ≤ 1 / 100) (hη : 0 < η) (h_step_15859 : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (cardDef_31 N n M g)) (b : Bool) :
    auxDef_10122 β₀ η n (auxDef_10756 (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have h_step_17516 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact h_step_15859
  have aux_sym_11025 : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (finset_sum_le_of_prime_lem_4 (k := n) (h := 1) f h_step_3053 h_step_10314 one_pos hη (r := aux_sym_74 n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD h_step_17516 2 ⌈x⌉₊ aux_sym_11025).2 _

theorem sum_lem_91 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem finset_sum_le_lem_84 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ finsetSumDef_65 β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := aux_le_lem_2006 (k := n) f h_step_3053 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold finsetSumDef_65 at h
  simp only [sum_lem_91] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem card_sum_lem_8 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (cardDef_143 N n M g), ((auxDef_8807 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (auxDef_8292 n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (cardDef_143 N n M g), ((auxDef_8807 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × auxDef_8292 n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × auxDef_8292 n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem aux_le_lem_3394 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ finsetSumDef_65 β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ finsetSumDef_65 β₀ η (auxDef_8807 (n := n) (M := M) f g) := by
  have h := finset_sum_le_lem_84 f h_step_3053 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (auxDef_8292 n g) := by exact_mod_cast card_le_lem_134 hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((cardDef_143 N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (auxDef_8292 n g) := by
    rw [card_eq_lem_153]; push_cast; ring
  unfold finsetSumDef_65
  simp only [card_sum_lem_8, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (auxDef_8292 n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (auxDef_8292 n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end aux_sym_10207.AuxNs214.AuxNs2327
