import Proofs.WittSubspace.SharpFormWittSubspacePred8

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module Height Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace AbelianHeightsNs96

theorem polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem abelian_heights_le_lem_18 (L : ℕ) : L ≤ size L :=
  Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le

theorem abelian_heights_le_lem_298 (a k : ℕ) : 0 < sumDef_256 a k := by unfold sumDef_256; positivity

theorem abelian_heights_le_lem_308 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  refine ⟨H, hH, ?_, hz⟩
  unfold Bounded2 at hb ⊢
  exact ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem abelian_heights_le_lem_452 (a β : ℕ) : a ^ 2 ≤ wittSubspaceDef_326 a β := by
  unfold wittSubspaceDef_326
  calc a ^ 2 ≤ (a + 11) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.lt_two_pow_self.le

theorem abelian_heights_le_lem_1108 (a β : ℕ) : 0 < wittSubspaceDef_326 a β := by
  unfold wittSubspaceDef_326
  positivity

theorem abelian_heights_le_lem_714 (hM : IsMatrixLinearLePred154) (a β : ℕ) : wittSubspaceDef_326 a β ≤ absDef_278 a β := by
  unfold absDef_278
  exact (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)

theorem abelian_heights_le_lem_102 (hM : IsMatrixLinearLePred154) (a β : ℕ) : 0 < depth a β := by
  unfold depth
  exact Nat.mul_pos (abelian_heights_le_lem_298 _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1

theorem abelian_heights_le_lem_72 (hM : IsMatrixLinearLePred154) (a β : ℕ) : sumDef_256 (absDef_278 a β) 3 ≤ depth a β := by
  unfold depth
  exact (abelian_heights_le_lem_308 _ (by norm_num)).trans
    (Nat.le_mul_of_pos_right _ (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1)

theorem abelian_heights_le_lem_26 (hM : IsMatrixLinearLePred154) {a β n : ℕ} (hn : n ≤ a ^ 2) :
    depth a β ^ (2 * n + 2) * absDef_278 a β ≤ wittSubspaceDef_460 a β := by
  unfold wittSubspaceDef_460
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (abelian_heights_le_lem_102 hM a β) (by omega))

theorem abelian_heights_le_lem_104 (hM : IsMatrixLinearLePred154) (a β : ℕ) : a ^ 2 ≤ wittSubspaceDef_460 a β :=
  ((abelian_heights_le_lem_452 a β).trans (abelian_heights_le_lem_714 hM a β)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (abelian_heights_le_lem_102 hM a β)))

end AbelianHeightsNs96

open AbelianHeightsNs96 in
theorem log_height_finrank_sum_le_lem_14 : AbelianHeightsNs96 := by
  unfold AbelianHeightsNs96
  intro hMin _ h_step_hyp_15928 hM h_step_hyp_47036 h_eq_hyp_3882
  unfold MvpolyPolyLogHeightStruct
  intro F σ _ _ _ _ a β r R x V hP matrix_eq_zero_lem_168
  generalize h_log_height_sum_hyp_2 : ∑ i, logHeight₁ (x (.inl i)) = J at matrix_eq_zero_lem_168 ⊢
  have hdim : card σ + finrank ℚ F ≤ a := by
    unfold IsMvpolyPolyPropPred230 at hP
    exact hP.1
  have hτ : card (σ × Fin (finrank ℚ F)) ≤ a ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h_finrank_le_hyp_28 : a ^ 2 ≤ absDef_278 a β := (abelian_heights_le_lem_452 a β).trans (abelian_heights_le_lem_714 hM a β)
  have hpos : 0 < absDef_278 a β := (abelian_heights_le_lem_1108 a β).trans_le (abelian_heights_le_lem_714 hM a β)
  have hE := abelian_heights_le_lem_26 (β := β) hM hτ
  obtain ⟨h_step_hyp_54960, hs0, h_le_hyp_11208⟩ := h_step_hyp_15928.2
  have h0 := h_le_hyp_11208 (absDef_278 a β) (absDef_278 a β)
    (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * absDef_278 a β) J le_rfl hpos
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_1326 hE)) matrix_eq_zero_lem_168)
  obtain ⟨𝒢', ε, c, X', L', -, -, hL', -, hc, hT, h_lt_hyp_994⟩ :=
    h_step_hyp_47036 h_step_hyp_54960 (absDef_278 a β) 2 (absDef_278 a β) (depth a β) J (σ × Fin (finrank ℚ F)) (coeffFinrankDef x)
      (by rw [hs0, zero_add]; exact hτ.trans h_finrank_le_hyp_28) (abelian_heights_le_lem_72 hM a β) h0
  have h_mem_hyp_1064 : ∀ k, 𝒢'.T k ∈ Set.range c := by
    intro k
    apply hT
    rintro ⟨i, -⟩
    have := i.isLt
    omega
  have hh : ∀ k, logHeight₁ (coeffFinrankDef x k) ≤ 2 * J := by
    rintro ⟨i, m⟩
    have artin_galois_exists_of_submodule_matrix_lem := hMin F (x (.inl i)) m
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    simp only [AbcStatement.ht, finrank_self, Nat.cast_one, div_one] at artin_galois_exists_of_submodule_matrix_lem
    rw [mul_add, mul_div_cancel₀ _ hd.ne', mul_one] at artin_galois_exists_of_submodule_matrix_lem
    have hi : logHeight₁ (x (.inl i)) ≤ J :=
      h_log_height_sum_hyp_2 ▸ Finset.single_le_sum (fun j _ => zero_le_logHeight₁ (x (.inl j))) (Finset.mem_univ i)
    have ha : (finrank ℚ F : ℝ) ≤ J := by
      refine le_trans ?_ matrix_eq_zero_lem_168
      exact_mod_cast (show finrank ℚ F ≤ 2 ^ size (wittSubspaceDef_460 a β) by
        calc finrank ℚ F ≤ a ^ 2 := (by omega : finrank ℚ F ≤ a).trans (Nat.le_self_pow (by norm_num) a)
          _ ≤ wittSubspaceDef_460 a β := abelian_heights_le_lem_104 hM a β
          _ ≤ size (wittSubspaceDef_460 a β) := abelian_heights_le_lem_18 _
          _ ≤ 2 ^ size (wittSubspaceDef_460 a β) := Nat.lt_two_pow_self.le)
    change logHeight₁ ((minpoly ℚ (x (.inl i))).coeff m) ≤ 2 * J
    linarith
  rcases h_eq_hyp_3882 F σ a β X' L' r J R x V 𝒢' c hP h_lt_hyp_994 h_mem_hyp_1064 (fun k => ⟨(hc k).1, (hc k).2, hh k⟩) with hx | hx
  · left
    refine abelian_heights_prop_lem_178 (Nat.pow_le_pow_right (by norm_num) (polynomial_rings_le_lem_1326 ?_)) hx
    calc depth a β * L' ≤ depth a β * (depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 1) * absDef_278 a β) :=
          Nat.mul_le_mul_left _ hL'
      _ = depth a β ^ (2 * card (σ × Fin (finrank ℚ F)) + 2) * absDef_278 a β := by ring
      _ ≤ wittSubspaceDef_460 a β := hE
  · exact Or.inr hx

end Arithmetic2.V.SharpForm
