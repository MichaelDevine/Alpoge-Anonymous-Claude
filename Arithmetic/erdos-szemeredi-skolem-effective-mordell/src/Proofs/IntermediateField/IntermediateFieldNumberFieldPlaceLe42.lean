module
public import Proofs.NumberField.NumberFieldPlacePoly27
public import Proofs.General.AuxLemmas975

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

theorem le_of_intermediate_field_number_field_lem_5 (aux_sym_6661 : numberFieldDef_128) (sum : numberFieldPlaceFinrankDef_14) {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (facts : intermediateFieldNumberFieldFinrankDef_5 G) (fibre : auxDef_8823 G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (h_step_39626 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (h_step_12641 : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ auxDef_8140 a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ auxDef_10657 G d H := by
  obtain ⟨hmono, h_step_4260⟩ := hG
  obtain ⟨hdisc, h_step_16411⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set aux_sym_9049 : ℕ := G d * (1 + 10100 * (1 + B) + H) with h_step_48837
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * aux_sym_9049 + 2 * G g + 10)) with aux_sym_903
  have hbound : auxDef_10657 G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have aux_sym_1982 : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have h_step_21523 : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := h_step_4260 d
    omega
  have h_step_5822 : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have h_step_2380 : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have h_step_19088 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have h_step_8519 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_step_53081 : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have h_step_52882 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have h_step_32544 : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have h_step_54353 : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS h_step_54353 h_step_12641).trans (mul_le_mul_of_nonneg_right h_step_32544 (by linarith))
  have h_step_39840 : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have h_step_44751 : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', auxDef_8140 a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => h_step_39840 p (hsub hp)) hlt
  clear_value box aux_sym_9049 B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := h_step_44751 T subset_rfl h1
  have aux_sym_6200 : W ≤ auxDef_8140 a b p.1 := (hT p hp).2.1
  have h_step_49722 : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [h_step_53081]; nlinarith
  have aux_sym_6640 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left h_step_49722 (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left aux_sym_6640 h_step_8519
    nlinarith
  have h_step_11996 : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [h_step_52882, h_step_53081]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h_step_11996 (by linarith)
    nlinarith [mul_nonneg h_step_2380 hW, mul_nonneg h_step_2380 h_step_8519]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have h_step_49886 : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have h_step_9734 : W ≤ B := by rw [h_step_49886]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_step_48897 : ((aux_sym_9049 : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [h_step_48837]; push_cast; ring
  have h_step_12615 : D ≤ aux_sym_9049 := by
    rw [h_step_48897]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ h_step_2380)
    linarith
  have h_step_37701 : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * aux_sym_9049 + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < auxDef_8140 a b q.1}
  have h_step_1554 : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := h_step_44751 T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [aux_sym_1982 a, aux_sym_1982 b, aux_sym_1982 c]) aux_sym_6640
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have aux_sym_7858 : max 0 (D / ((g : ℝ) + 1) + G g) ≤ aux_sym_9049 + G g := max_le (by positivity) (by linarith)
    have aux_sym_755 := hq.2
    linarith
  have h_step_28096 : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [aux_sym_903, hB₂]; push_cast; ring
  set aux_sym_5898 : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ aux_sym_5898 ×ˢ aux_sym_5898 := by
    intro q hq
    by_cases h_step_34892 : B₂ < auxDef_8140 a b q.1
    · exact Or.inl ⟨hq, h_step_34892⟩
    · have hle := not_lt.mp h_step_34892
      have h2 := (aux_sym_6661 K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [h_step_28096]; linarith
      have aux_sym_3145 := aux_sym_1982 q.1
      have h_step_32407 := aux_sym_1982 q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have h_step_40217 : aux_sym_5898.encard ≤ G (d + box) :=
    (h_step_16411 box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (aux_sym_5898 ×ˢ aux_sym_5898).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end AuxNs3019.Integral
