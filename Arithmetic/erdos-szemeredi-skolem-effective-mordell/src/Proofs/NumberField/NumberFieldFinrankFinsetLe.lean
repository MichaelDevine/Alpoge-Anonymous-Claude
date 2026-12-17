import Proofs.NumberField.NumberFieldPlaceDerivation2

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open NumberField Module Height aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs1226

theorem aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem aux_le_lem_131 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem aux_lt_lem_312 (a k : ℕ) : 0 < aux_sym_4185 a k := by unfold aux_sym_4185; positivity

theorem aux_le_lem_2441 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold aux_sym_388 at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_le_lem_3712 (a β : ℕ) : a ^ 2 ≤ aux_sym_3113 a β := by
  unfold aux_sym_3113
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem aux_lt_lem_1263 (a β : ℕ) : 0 < aux_sym_3113 a β := by
  unfold aux_sym_3113
  positivity

theorem aux_le_lem_6557 (hM : logDef_148) (a β : ℕ) : aux_sym_3113 a β ≤ auxDef_6511 a β := by
  unfold auxDef_6511
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem aux_lt_lem_123 (hM : logDef_148) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (aux_lt_lem_312 _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem aux_le_lem_596 (hM : logDef_148) (a β : ℕ) : aux_sym_4185 (auxDef_6511 a β) 3 ≤ depth a β := by
  unfold depth
  exact (aux_le_lem_2441 _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem aux_le_lem_191 (hM : logDef_148) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * auxDef_6511 a β ≤ auxDef_5744 a β := by
  unfold auxDef_5744
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (aux_lt_lem_123 hM a β) (by omega))

theorem aux_le_lem_899 (hM : logDef_148) (a β : ℕ) : a ^ 2 ≤ auxDef_5744 a β :=
  ((aux_le_lem_3712 a β).trans (aux_le_lem_6557 hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (aux_lt_lem_123 hM a β)))

end AuxNs1226

open AuxNs1226 in
theorem aux_sym_11032 : AuxNs1226 := by
  unfold AuxNs1226
  intro hMin _ h_step_14043 hM h_step_41562 h_step_21980
  unfold numberFieldMvpolyOptionDef
  intro F σ _ _ _ _ a β r R x V hP aux_sym_5952
  generalize h_step_5234 : ∑ i, logHeight₁ (x (.inl i)) = J at aux_sym_5952 ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold numberFieldMvpolyFinrankDef_118 at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_step_8232 : a ^ 2 ≤ auxDef_6511 a β := (aux_le_lem_3712 a β).trans (aux_le_lem_6557 hM a β)
  have hpos : 0 < auxDef_6511 a β := (aux_lt_lem_1263 a β).trans_le (aux_le_lem_6557 hM a β)
  have hE := aux_le_lem_191 (β := β) hM hτ
  obtain ⟨h_step_48657, hs0, h_step_40140⟩ := h_step_14043.2
  have h0 := h_step_40140 (auxDef_6511 a β) (auxDef_6511 a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * auxDef_6511 a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (aux_sym_7553 hE)) aux_sym_5952)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, h_step_25076⟩ :=
    h_step_41562 h_step_48657 (auxDef_6511 a β) 2 (auxDef_6511 a β) (depth a β) J (σ × Fin (finrank ℚ F)) (auxDef_10853 x)
      (by rw [hs0, zero_add]; exact hτ.trans h_step_8232) (aux_le_lem_596 hM a β) h0
  have h_step_13241 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (auxDef_10853 x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have aux_sym_2099 := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [aux_sym_4157.ht, finrank_self, Nat.cast_one, div_one] at aux_sym_2099
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at aux_sym_2099
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      h_step_5234 ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ aux_sym_5952
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (auxDef_5744 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ auxDef_5744 a β := aux_le_lem_899 hM a β
          _ ≤ size (auxDef_5744 a β) := aux_le_lem_131 _
          _ ≤ 2 ^ size (auxDef_5744 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases h_step_21980 F σ a β X' L' r J R x V 𝒢' c hP h_step_25076 h_step_13241 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine aux_lem_7501 (Nat.pow_le_pow_right (by norm_num) (aux_sym_7553 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * auxDef_6511 a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * auxDef_6511 a β := by ring
      _ ≤ auxDef_5744 a β := hE
  · exact Or.inr hx

end aux_sym_5167.V.AuxNs1303
