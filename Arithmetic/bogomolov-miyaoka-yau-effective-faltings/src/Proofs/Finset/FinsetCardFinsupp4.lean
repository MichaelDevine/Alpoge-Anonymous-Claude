import Proofs.WittVector.WittNumberFieldPlace5
import Proofs.WittVector.WittNumberFieldMvpoly32

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs986

theorem aux_lem_2287 : auxDef_7936 := by
  intro aux_sym_4647 G G' h_step_40805 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : aux_sym_8606 G := h_step_40805.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_step_7004
  have h_step_52882 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_step_7004, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (auxDef_3300 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (auxDef_3300 σ κ) with hm
  have h_step_30578 : m ≤ (κ + 1) ^ Fintype.card σ := card_le_lem_298 σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have h_step_31822 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set aux_sym_10149 : ℕ := G (d + m) with h_step_9951
  have h_step_32698 : (short d (auxDef_3300 σ κ)).choose ≤ aux_sym_10149 :=
    (short d (auxDef_3300 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + aux_sym_10149 + 2 with h_step_44149
  set aux_sym_4373 : ℕ := G g * (k + 1) + 2 * d with h_step_43576
  set T : ℕ := k + a * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have h_step_53244 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    aux_lem_27651 A W₀ d g hr
  set h_step_7577 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_step_1760
  set K₁ : ℕ := k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + h_step_7577) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_step_7577 + N₂ + K₁ with hk'
  have h_step_37228 : 0 < k' := by omega
  set ρ' := (wide d (auxDef_117 α β (auxDef_3300 σ κ))
    (β ⊕ Bool ⊕ (auxDef_3300 σ κ) × (auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose with h_step_39170
  have h_step_47755 := (wide d (auxDef_117 α β (auxDef_3300 σ κ))
    (β ⊕ Bool ⊕ (auxDef_3300 σ κ) × (auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose_spec.1
  set X : ℕ := d + Fintype.card (auxDef_117 α β (auxDef_3300 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (auxDef_3300 σ κ) × (auxDef_3300 σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have h_step_50127 : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have aux_sym_6653 := h0 d (by omega)
    have aux_sym_1930 := h0 n (by omega)
    have aux_sym_6142 := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have h_step_51665 := h0 a' (by omega)
    have h_step_18868 := h0 κ (by omega)
    have h_step_4308 := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have h_step_45916 := h0 (Fintype.card β) (by omega)
    have h_step_41279 := h0 (Fintype.card σ) (by omega)
    have h1 := aux_sym_582 hG 1 g
    have h2 := aux_sym_582 hG 2 g
    have h4 := aux_sym_582 hG 4 g
    have h_step_21241 := aux_sym_582 hG 8 g
    have aux_sym_1236 : m ≤ G^[3] g := h_step_30578.trans (aux_sym_32 hG (aux_sym_266 hG h_step_18868 h1) h_step_41279)
    have h_step_35771 : aux_sym_10149 ≤ G^[5] g := aux_le_lem_6 hG (aux_le_lem_11 hG (aux_sym_266 hG aux_sym_6653 aux_sym_1236) le_rfl)
    have h_step_48772 : N₂ ≤ G^[3] g := aux_le_lem_6 hG (aux_sym_266 hG (h0 g le_rfl) h1)
    have h_step_42088 : c₀ ≤ G^[2] g :=
      h_step_31822.trans (aux_le_lem_6 hG (aux_le_lem_11 hG (aux_sym_266 hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have h_step_4680 : W₀ ≤ G^[7] g := aux_sym_266 hG (aux_sym_266 hG (aux_sym_351 hG h_step_18868 aux_sym_6142) h_step_35771) h2 |>.trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_44244 : aux_sym_4373 ≤ G^[4] g := (aux_sym_266 hG (aux_sym_351 hG (aux_le_lem_6 hG (h0 g le_rfl))
      (aux_sym_266 hG aux_sym_6142 h1)) (aux_sym_351 hG h2 aux_sym_6653)).trans (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_5649 : T ≤ G^[9] g := (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG aux_sym_6142 (aux_sym_351 hG ha0 aux_sym_6142))
      (aux_sym_351 hG (aux_sym_266 hG (aux_sym_266 hG aux_sym_6653 h1) h_step_4308) h_step_44244)) (aux_sym_351 hG h2 h_step_4680)).trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_19371 : A ≤ G^[13] g := (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG (aux_sym_351 hG h_step_42088 h_step_5649) h1)
      (aux_sym_351 hG h_step_51665 h_step_4680)) (aux_sym_351 hG (aux_sym_351 hG aux_sym_6653 h_step_51665) h_step_4680)).trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_52535 : 4 * W₀ * d * g + 1 ≤ G^[11] g := (aux_sym_266 hG (aux_sym_351 hG (aux_sym_351 hG
      (aux_sym_351 hG h4 h_step_4680) aux_sym_6653) (h0 g le_rfl)) h1).trans (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_1760 : h_step_7577 ≤ G^[17] g := by
      have hle : h_step_7577 ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((aux_sym_351 hG aux_sym_6653 (aux_sym_351 hG (aux_sym_351 hG (aux_sym_351 hG h4 h_step_19371) (h0 g le_rfl))
        (aux_sym_32 hG h_step_52535 aux_sym_6653))).trans (aux_le_lem_5421 hG (by norm_num) g))
    have h_step_23362 : k₀ ≤ G^[19] g := aux_le_lem_6 hG ((aux_sym_266 hG (aux_le_lem_11 hG
      (aux_sym_266 hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) h_step_1760).trans
      (aux_le_lem_5421 hG (by norm_num) g))
    have h_step_16581 : K₁ ≤ G^[12] g := (aux_sym_266 hG aux_sym_6142 (aux_sym_351 hG aux_sym_6653 (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG
      (aux_sym_351 hG h2 h_step_44244) h_step_4680) (aux_sym_351 hG aux_sym_1236 h_step_4680)) (aux_le_lem_55 hG aux_sym_1236)))).trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_55920 : k' ≤ G^[25] g := (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG
      (aux_sym_266 hG h_step_23362 aux_sym_6142) h2) h_step_5649) h_step_1760) h_step_48772) h_step_16581).trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_32069 : Fintype.card (auxDef_117 α β (auxDef_3300 σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (aux_sym_266 hG (aux_sym_266 hG hα0 h_step_45916) (aux_sym_266 hG h4 (aux_sym_266 hG aux_sym_1236
        (aux_sym_351 hG aux_sym_1236 (aux_sym_351 hG aux_sym_1236 h2))))).trans (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_7409 : Fintype.card (β ⊕ Bool ⊕ (auxDef_3300 σ κ) ×
        (auxDef_3300 σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (aux_sym_266 hG h_step_45916 (aux_sym_266 hG h2 (aux_sym_351 hG aux_sym_1236 aux_sym_1236))).trans
        (aux_le_lem_5421 hG (by norm_num) g)
    have h_step_8311 : X ≤ G^[30] g := (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG (aux_sym_266 hG aux_sym_6653
      h_step_32069) h_step_7409) aux_sym_1930) (aux_sym_266 hG aux_sym_6653 h1)) h_step_55920).trans (aux_le_lem_5421 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (aux_sym_266 hG (aux_sym_266 hG (aux_sym_351 hG (aux_sym_351 hG h4 (h0 g le_rfl))
      (aux_sym_266 hG h_step_35771 h1)) (aux_sym_266 hG (aux_sym_351 hG (aux_sym_351 hG h_step_21241 h_step_4308) (aux_sym_32 hG aux_sym_6653 h2)) h1))
      (aux_sym_351 hG (aux_sym_266 hG h_step_48772 h1) (aux_le_lem_6 hG h_step_8311))).trans
      (aux_le_lem_5421 hG (by norm_num) g)
    have hj := h_step_40805.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((aux_le_lem_5661 hG (by norm_num) g).trans hj)
  have h_step_8789 : (0 : ℝ) < R := by positivity
  have h_step_10213 : (R : ℝ) = 4 * g * (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have h_step_53667 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_step_47755) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have h_step_22640 : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (aux_sym_10149 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_step_44588 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have h_step_36804 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_step_8789, h_step_10213]
    linarith
  have h_step_47396 : (4 * g * (aux_sym_10149 + 1) : ℝ) ≤ R := by
    rw [h_step_10213]
    linarith
  have h_step_42259 : ρ ≤ r / (4 * (aux_sym_10149 + 1)) := by
    rw [hρ, div_le_div_iff₀ h_step_8789 (by positivity), one_mul]
    have h1 : r * (4 * g * (aux_sym_10149 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_step_47396 hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (aux_sym_10149 + 1))
    linarith
  have h_step_28124 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_step_10213]
    linarith
  have h_step_46271 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_step_8789 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [h_step_10213]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_step_53667.le
    have h3 := mul_le_mul_of_nonneg_left h_step_47755 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, witt_number_field_ne_zero_of_mvpoly_lem aux_sym_4647 hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_step_32698 h_step_44149 h_step_43576 hT hA h_step_53244 hK₁ le_rfl
    h_step_37228 h_step_22640 h_step_36804 h_step_42259 h_step_28124 h_step_46271⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_step_8789, one_mul]
  exact_mod_cast h_step_50127

end aux_sym_5167.V.aux_sym_7037.AuxNs207
