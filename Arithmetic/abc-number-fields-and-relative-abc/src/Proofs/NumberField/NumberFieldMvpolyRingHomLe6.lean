import Proofs.MvPolynomial.MvpolyOptionEval2
import Proofs.General.AuxLeLemmas158
import Proofs.NumberField.NumberFieldMvpolyLe6
import Proofs.General.AuxLeLemmas13

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867 (aux_lem_147)
open aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42.AuxNs1492 (aux_eq_lem_8673 aux_le_lem_10065)
open aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs5987 (eq_of_mvpoly_ring_hom_lem_28 coeff_ne_zero_lem_13)
open Fintype (card)

private theorem aux_le_lem_9227 (aux_sym_7066 : auxDef_8382) {b b' : ℕ} (h : b ≤ b') : aux_sym_217 0 1 b ≤ aux_sym_217 0 1 b' :=
  ((aux_sym_7066 0).2.2 _ (aux_sym_7066 0).1).1 _ _ _ _ le_rfl h

private theorem aux_le_lem_9850 (aux_sym_7066 : auxDef_8382) (b : ℕ) : b ≤ aux_sym_217 0 1 b :=
  ((aux_sym_7066 0).2.2 _ (aux_sym_7066 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem aux_le_lem_1941 (aux_sym_7066 : auxDef_8382) (b : ℕ) : aux_sym_217 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (aux_sym_7066 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h

theorem aux_lem_1817 : auxDef_11698 := by
  intro aux_sym_8186 aux_sym_7066 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP h_step_54577 hγ' aux_sym_3246
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := aux_sym_217 0 1 (2 * g + 4) with h_step_53689
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := aux_le_lem_1941 aux_sym_7066 _
  have h_step_7668 : aux_sym_217 0 1 g ≤ T := aux_le_lem_9227 aux_sym_7066 (by omega)
  have aux_sym_9572 : 2 * g + 4 ≤ T := aux_le_lem_9850 aux_sym_7066 _
  set t := auxDef_7771 T g with h_step_40009
  set H := auxDef_3181 T g n with h_step_41540
  set cc := auxDef_4641 T g n len with h_step_45189
  set k' := auxDef_1585 T g n len with h_step_1601
  have h_step_10531 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have h_step_42719 : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have h_step_11370 : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have h_step_18155 : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => aux_le_lem_4737 T g n len ha
  have h_step_2421 : cc + 1 ≤ k' := aux_le_lem_6259 T g n len
  have h_step_35622 := aux_le_lem_6695 hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← h_step_1601] at h_step_35622
  clear_value k' cc H t
  have h_step_13020 : aux_sym_217 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ h_step_7668
  have h_step_30216 : 2 * g + 4 ≤ k' := by omega
  have h_step_28334 : t ≤ k' := by omega
  have h_step_5583 : aux_sym_217 0 1 g * (g + 1) + g ≤ k' := by omega
  have h_step_43682 : k' ≥ cc ^ 3 := by omega
  have h_step_45077 : 0 < k' := by omega
  have h_step_30533 := aux_le_lem_3666 hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP h_step_35622 h_step_30533 hB1
  have h_step_36684 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, h_step_24765, h_step_31614⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn h_step_45077
  beta_reduce at h_step_24765 h_step_31614
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = h_step_27514
    at h_step_24765 h_step_31614 hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = auxDef_3015 at h_step_35622 h_step_30533 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with h_step_21960
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have h_step_18664 : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have h_step_22640 : 0 < ρ₀ := one_div_pos.2 h_step_18664
  have h_step_11565 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, h_step_16027, h_step_19628, a0, ha0, h_step_30655, hUle⟩ :=
    le_of_number_field_mvpoly_lem aux_sym_8186 cancel bound den num hden hB1 hP h_step_22640 h_step_11565
  have h_step_35628 : 0 < J := by linarith
  have h_step_49002 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have h_step_39287 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have h_step_5230 : (0 : ℝ) < ((k' : ℝ) + 2) ^ h_step_27514 := pow_pos (by linarith) _
  have h_step_23731 : 0 < ρW := pos_of_mul_pos_right (by linarith) h_step_5230.le
  have h_step_21766 : (T : ℝ) * ((k' : ℝ) + 2) ^ auxDef_3015 ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast h_step_35622
  have h_step_40482 : ((k' : ℝ) + 2) ^ h_step_27514 ≤ ((k' : ℝ) + 2) ^ auxDef_3015 := pow_le_pow_right₀ h_step_39287 hWY
  have aux_sym_4786 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h_step_39037 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [h_step_21960, mul_one_div, div_le_iff₀ h_step_18664]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ h_step_27514 * ρW) := le_mul_of_one_le_right aux_sym_4786 h_step_24765
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ h_step_27514 * ρW) ≤ T * ((k' : ℝ) + 2) ^ auxDef_3015 * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_40482 aux_sym_4786) h_step_23731.le
    have h3 := mul_le_mul_of_nonneg_right h_step_21766 h_step_23731.le
    linarith
  have h_step_17210 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have h_step_2339 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left h_step_22640.le h_step_17210) h_step_39037
  set D := aux_sym_636 c (z ∘ Sum.inl) den with h_step_7547
  set U := 1 + a0 * D with h_step_6651
  set aux_sym_10451 : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with h_step_13999
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => aux_sym_2211 (aux_sym_10451 (.inr b)) / J with h_step_6619
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_step_35628).1 ((aux_le_lem_8466 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have h_step_11611 : (t : ℝ) ≤ k' := by exact_mod_cast h_step_28334
  have h_step_16398 : (aux_sym_217 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : aux_sym_217 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have h_step_38256 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨h_step_31128 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (aux_le_lem_8466 _) h_step_35628.le, ?_⟩
      change aux_sym_2211 a0 / J ≤ t
      rw [div_le_iff₀ h_step_35628]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 h_step_35628.le
      linarith
    · refine ⟨div_nonneg (aux_le_lem_8466 _) h_step_35628.le, ?_⟩
      change aux_sym_2211 U / J ≤ t
      rw [div_le_iff₀ h_step_35628]
      exact hUle.trans (mul_le_mul_of_nonneg_right h_step_16398 h_step_35628.le)
  have h_step_25701 : ∀ l, aux_sym_2211 (aux_sym_10451 l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (h_step_38256 _).2.trans h_step_11611⟩
    · exact ⟨(div_mul_cancel₀ _ h_step_35628.ne').symm.le, (h_step_38256 _).2.trans h_step_11611⟩
  have aux_sym_398 : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = aux_sym_636 c (z ∘ Sum.inl) f := fun f =>
    aux_lem_147 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have h_step_10766 : ∀ i, (specialize c (mvpolyOptionDef_19 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, aux_sym_2211 ((specialize c (mvpolyOptionDef_19 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval aux_sym_10451 (specialize c (mvpolyOptionDef_19 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (mvpolyOptionDef_19 den num ρ i) (2 * g + 4)
      (of_mvpoly_option_lem_16 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans h_step_30216, fun a => ((hbq.2 F c (ρ₀ * J) h_step_16027 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_step_39037 h_step_35628.le
    · rw [of_mvpoly_option_lem_26]
      apply eval_eq_zero_of_mvpoly_option_lem
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [aux_sym_398, aux_sym_398]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [aux_sym_398]
        exact h_step_54577 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [aux_sym_398]
  have h_step_22418 := aux_le_lem_5957 (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) h_step_35628 hg1 h_step_42719
    (by omega) h_step_18155 h_step_2421 γ' (fun j => aux_sym_4393 (aux_sym_10451 (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change aux_sym_4393 (z (.inl (u a))) ≤ g * J
      exact (aux_le_lem_10065 _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 h_step_35628.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact h_step_30655)
  have aux_sym_7333 : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.aux_sym_3930
  have h_step_35219 : aux_sym_4393 (M * D) ≤ k' * J := by
    rw [aux_eq_lem_8673 hP.modulus.1 hP.aux_sym_3930]
    have h1 := hP.modulus.2
    have h2 := (aux_le_lem_10065 D).trans h_step_19628
    have h3 : ((aux_sym_217 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast h_step_5583
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 h_step_35628.le
    have h5 : (aux_sym_217 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((aux_sym_217 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have h_step_19785 : numberFieldFinrankLogDef_10 h_step_27514 F ≤ ρW * J :=
    (((aux_sym_8186 F).2 h_step_27514).2.2 B (hWY.trans h_step_30533)).trans (hP.aux_sym_7170.trans (mul_le_mul_of_nonneg_right h_step_2339 h_step_35628.le))
  obtain ⟨p, hp, σ, hunit, hkp, h_step_40646⟩ := h_step_31614 F J aux_sym_10451 (fun i => specialize c (mvpolyOptionDef_19 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) h_step_19785 h_step_25701 h_step_10766 h_step_22418 aux_sym_7333 h_step_35219
  have := hp
  have h_step_32482 : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have h_step_19339 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := aux_sym_3246 p σ (lt_of_le_of_lt (by omega) hkp) h_step_19339
  have h_step_25164 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (aux_sym_636 c (z ∘ Sum.inl) f) := fun f =>
    aux_lem_147 γ α _ _ σ c (z ∘ Sum.inl) f
  have h_step_10063 : (fun i => MvPolynomial.map σ (specialize c (mvpolyOptionDef_19 den num ρ i))) =
      mvpolyOptionDef_24 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [eq_of_mvpoly_ring_hom_lem_28, of_mvpoly_option_lem_26]
  rw [h_step_10063] at h_step_40646
  have h_step_17180 : ∀ i, eval (fun l => σ (aux_sym_10451 l))
      (mvpolyOptionDef_24 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply eval_eq_zero_of_mvpoly_option_lem
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [h_step_25164, h_step_25164, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [h_step_25164, h_step_54577 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [h_step_25164, h_step_6651, map_add, map_one, map_mul]
  have aux_sym_6647 := algebra g n g H len t cc hn h_step_11370 k' h_step_43682 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) h_step_38256 hL (fun l => σ (aux_sym_10451 l)) h_step_17180 h_step_40646
  have hD : eval (fun l => σ (aux_sym_10451 (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := h_step_25164 den
  rw [hD] at aux_sym_6647
  exact coeff_ne_zero_lem_13 h_step_32482 aux_sym_6647

end aux_sym_5167.AuxNs1036
