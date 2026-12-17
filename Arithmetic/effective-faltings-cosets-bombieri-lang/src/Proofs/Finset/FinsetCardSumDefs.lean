module

public import Proofs.Finset.FinsetCardSumEq11
public import Proofs.Finset.FinsetCardSumLe
public import Proofs.Finset.FinsetCardNe
public import Proofs.Finset.FinsetCardFinsupp3
public import Proofs.ZMod.ZmodFinsetCard4
import Proofs.Finset.FinsetCard9
import Proofs.ZMod.ZmodFinsetCardEq3

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure AuxNs4720 (𝓛 : aux_sym_4874) (V : Val) (aux_sym_2504 : Frame) (p : AuxNs6451)
    (y k₀ k₁ r h h₀ x h_step_27512 c₁ c m aux_sym_4542 g m₁ m₃ b w aux_sym_8567 : ℕ) : Prop where
  hr : r = 1 + k₀ + (𝓛.H + 1) * k₁ + 1 + (𝓛.H + 1) * p.aux_sym_2
  hh : h = h₀ * 2 ^ 𝓛.T + 1
  H0 : aux_sym_2504.H 0 = h
  H1 : aux_sym_2504.H (1 + k₀ + (𝓛.H + 1) * k₁) = h
  H2 : aux_sym_2504.H (r - 1) = h
  Hw : ∀ j, aux_sym_2504.H j < 2 ^ w
  ok : V.AuxNs149 aux_sym_2504.D 0 r
  aux_sym_8407 : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b
  aux_sym_6691 : 2 * aux_sym_2504.D < 2 ^ b
  cells : 𝓛.H + 1 ≤ 2 ^ 𝓛.b
  aux_sym_8380 : 10 ^ 8 ≤ 𝓛.T
  aux_sym_1120 : 𝓛.b ≤ 𝓛.T
  x1 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.aux_sym_2428 + 1) + (h_step_27512 + 1) * (card 𝓛.aux_sym_4462 + 1)) * 𝓛.T ^ 5 ≤ x
  aux_sym_9368 : x ≤ 2 ^ 𝓛.T
  faces : p.S ≤ card 𝓛.aux_sym_6941
  size : 20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * (p.s + card 𝓛.aux_sym_6941) +
    10 ^ 4 * 2 ^ 𝓛.l * ((h_step_27512 + 𝓛.l + 𝓛.H + 2) * card 𝓛.aux_sym_4462 + (𝓛.l + 2) * card 𝓛.auxDef_12035) ≤ aux_sym_8567
  aux_sym_3055 : (10 ^ 5 * (aux_sym_8567 + 2 ^ b) * (b + 1) ^ 3 + 1) * 2 ^ (b + 𝓛.T) + aux_sym_2504.D < 2 ^ w
  aux_sym_10171 : 10 ^ 7 * (10 ^ 5 * (aux_sym_8567 + 2 ^ b) * (b + 1) ^ 4 + r * (𝓛.T + r + 1) * (w + r + 1) + h₀ + card 𝓛.aux_sym_360 + 𝓛.T) ≤ y
  aux_sym_3748 : 3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * p.α + 𝓛.T ≤ 2 ^ (𝓛.l + 1) * 𝓛.aux_sym_4055
  c1 : h / aux_sym_2504.D + 1 ≤ c₁
  g1 : (𝓛.k₀ + card 𝓛.auxDef_12035 * 2 ^ (𝓛.l + 1) + card 𝓛.aux_sym_4462 * 2 ^ 𝓛.l) * 2 ^ 𝓛.T ≤ g
  aux_sym_629 : card 𝓛.aux_sym_5425 * (card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) + aux_sym_4542) * 2 ^ 𝓛.T + m₃ ≤ m₁
  aux_sym_6260 : (𝓛.H + 3) * (g + m₁) ≤ c
  aux_sym_8311 : (m + p.cm) * 2 ^ 𝓛.T + h / aux_sym_2504.D + 1 ≤ m₃
  aux_sym_7651 : (𝓛.H + 4) * (g + m₃) + aux_sym_2504.s ≤ h
  acc : 64 * r * 2 ^ (card 𝓛.aux_sym_4462 * 2 ^ 𝓛.l * 2 ^ 𝓛.T) ≤ 2 ^ aux_sym_2504.s
  aux_sym_5421 : 4 * r * (2 * (aux_sym_2504.D * h) + 1) ^ r * 2 ^ ((𝓛.k₀ + card 𝓛.auxDef_12035 * 2 ^ (𝓛.l + 1)) * 2 ^ 𝓛.T) *
    (h + r + card 𝓛.aux_sym_4462 * 2 ^ 𝓛.l * 2 ^ 𝓛.T + 9) < 2 ^ aux_sym_2504.Δ

section
open AuxNs3990
variable {𝓛 : aux_sym_4874} {V : Val} {aux_sym_2504 : Frame} {p : AuxNs6451} {y k₀ k₁ r h h₀ x h_step_27512 c₁ c m aux_sym_4542 g m₁ m₃ b w aux_sym_8567 : ℕ}
  (n : AuxNs4720 𝓛 V aux_sym_2504 p y k₀ k₁ r h h₀ x h_step_27512 c₁ c m aux_sym_4542 g m₁ m₃ b w aux_sym_8567)
include n

private lemma AuxNs4720.eq_of_card_lem_38 (hψ : 𝓛.aux_decl_714) (hn : 𝓛.cardDef_81 h_step_27512)
    {aux_sym_8115 : Fin (𝓛.H + 1) → (zmodDef 𝓛.T → 𝓛.aux_sym_8690 ⊕ Bool × 𝓛.aux_sym_6941 → F) → aux_sym_7418}
    (hB : ∀ j, auxDef_2463 (p.s + card 𝓛.aux_sym_6941) p.α (aux_sym_8115 j)) :
    ∃ U : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, @AuxNs5964 Val.aux_sym_209 _ _ y U ∧ ∀ aux_sym_7730 : AuxNs405 𝓛 x, ∃ δ : auxDef_10574 𝓛, ∀ xl aux_sym_9032,
      aux_sym_4773 aux_sym_2504.H 1 (aux_decl_134 h * U (auxDef_184 δ xl aux_sym_9032)) = aux_sym_294 (xl = aux_sym_9032) / 2 +
        aux_sym_4773 aux_sym_2504.H r (aux_decl_134 h * aux_sym_7730.aux_sym_198 (aux_sym_4681 δ) (fun j z a b => aux_sym_8115 j (aux_decl_351 z a b)) xl aux_sym_9032) := by
  have h_step_52128 := (card_lem_134 hψ hn n.cells n.aux_sym_8380 n.aux_sym_1120 n.x1 n.aux_sym_9368 aux_sym_8115 hB).mono n.size le_rfl fun _ _ => rfl
  obtain ⟨Ψ, hΨ, aux_sym_1515⟩ := finsupp_eq_lem_21 (by rw [n.hr]; omega) (n.H0.trans n.hh) (n.H2.trans n.H0.symm) n.Hw n.aux_sym_3055
    (by have := n.aux_sym_6691; omega) (of_card_lem_16 n.ok n.aux_sym_8407 n.aux_sym_6691 h_step_52128)
  obtain ⟨U, hU, hδ⟩ := aux_lem_27442 (h₀ := h₀) (y := y) hΨ n.aux_sym_3748 (by
    have h1 := n.aux_sym_10171
    have h2 := n.aux_sym_8380
    rw [mul_assoc _ _ (b + 1), ← pow_succ, show 3 + 1 = 4 from rfl]
    omega)
  refine ⟨U, hU, fun aux_sym_7730 => (hδ aux_sym_7730).imp fun δ H xl aux_sym_9032 => ?_⟩
  have h0 := finsupp_eq_lem_41 (H := aux_sym_2504.H) (by rw [n.H0, n.hh]; omega)
  have h1 := aux_sym_1515 aux_sym_7730 (auxDef_184 δ xl aux_sym_9032)
  simp only [aux_eq_lem_754, aux_eq_zero_lem_56, ite_true, one_ne_zero, ite_false] at h1
  rw [n.H0] at h0 h1
  rw [H, aux_decl_134, h0, Int.cast_add, h1, n.hh, pow_succ]
  by_cases q : xl = aux_sym_9032
  · simp [q]; field_simp
  · simp [q]

private lemma AuxNs4720.split {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hψ : 𝓛.aux_decl_714) {U : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418} {aux_sym_7730 : AuxNs405 𝓛 x}
    (H : ∀ L : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, (∀ z, AuxNs6840 0 1 (L z)) → ∑ z, aux_sym_2804 aux_sym_2504.D (L z) ≤ 2 ^ c₁ →
      AuxNs1940 (2 * k₀ / 2 ^ aux_sym_2504.s) (aux_sym_4773 aux_sym_2504.H 1 (∑ z, L z * U z))
        (aux_sym_4773 aux_sym_2504.H (1 + k₀) (∑ z, L z * ∑ κ, aux_sym_294 (aux_sym_7730.good κ) * (aux_sym_7730.aux_sym_8509 κ).val E (𝓛.auxDef_5156 z))))
    (δ : auxDef_10574 𝓛) (xl aux_sym_9032 : 𝓛.aux_sym_4990) :
    AuxNs1940 (2 * k₀ / 2 ^ aux_sym_2504.s) (aux_sym_4773 aux_sym_2504.H 1 (aux_decl_134 h * U (auxDef_184 δ xl aux_sym_9032))) (aux_sym_4773 aux_sym_2504.H (1 + k₀)
      (aux_decl_134 h * aux_sym_7730.aux_sym_198 (aux_sym_4681 δ) (fun _ z a b => 𝓛.aux_decl_164 (prodDef_15 E) z * aux_sym_294 (a = b)) xl aux_sym_9032)) := by
  have h1 := H (fun z => aux_sym_294 (z = auxDef_184 δ xl aux_sym_9032) * aux_decl_134 h) (fun z => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (aux_lem_6648 h)) (by
    rw [Fintype.sum_eq_single (auxDef_184 δ xl aux_sym_9032) fun z hz => by simp [hz]]
    simpa using aux_le_lem_7731 (aux_le_lem_1133 aux_sym_2504.aux_sym_10774 h) n.c1)
  simp only [mul_assoc, sum_eq_lem_921] at h1
  have hl := aux_eq_zero_lem_56 δ xl aux_sym_9032 0
  have hr := aux_eq_zero_lem_56 δ xl aux_sym_9032 1
  simp only [ite_true, one_ne_zero, ite_false] at hl hr
  rw [sum_eq_lem_497 aux_sym_7730 hψ n.cells, aux_eq_lem_754] at h1
  change AuxNs1940 _ _ (aux_sym_4773 _ _ (_ * aux_sym_7730.aux_sym_198 _ _ (𝓛.aux_sym_8482 0 _) (𝓛.aux_sym_8482 1 _))) at h1
  rwa [hl, hr] at h1
end

open AuxNs3990 in
theorem aux_sym_4734 {𝓛 : aux_sym_4874} {V : Val} {aux_sym_2504 : Frame} {p : AuxNs6451} {y k₀ k₁ r h h₀ x h_step_27512 c₁ c m aux_sym_4542 g m₁ m₃ b w aux_sym_8567 : ℕ}
    (n : AuxNs4720 𝓛 V aux_sym_2504 p y k₀ k₁ r h h₀ x h_step_27512 c₁ c m aux_sym_4542 g m₁ m₃ b w aux_sym_8567) {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} (hψ : 𝓛.aux_decl_714)
    (hn : 𝓛.cardDef_81 h_step_27512) (hE : ∀ z, aux_sym_2804 aux_sym_2504.D (E z) ≤ 2 ^ aux_sym_4542 ∧ AuxNs6840 0 (1 + k₀) (E z))
    (aux_sym_6262 : ∀ f : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, @AuxNs5964 Val.aux_sym_209 _ _ y f →
      ∃ aux_sym_7730 : AuxNs405 𝓛 x, ∀ L : (zmodDef 𝓛.T → 𝓛.aux_sym_360 → F) → aux_sym_7418, (∀ z, AuxNs6840 0 1 (L z)) → ∑ z, aux_sym_2804 aux_sym_2504.D (L z) ≤ 2 ^ c₁ →
        AuxNs1940 (2 * k₀ / 2 ^ aux_sym_2504.s) (aux_sym_4773 aux_sym_2504.H 1 (∑ z, L z * f z))
          (aux_sym_4773 aux_sym_2504.H (1 + k₀) (∑ z, L z * ∑ κ, aux_sym_294 (aux_sym_7730.good κ) * (aux_sym_7730.aux_sym_8509 κ).val E (𝓛.auxDef_5156 z))))
    (cells : ∀ j : Fin (𝓛.H + 1),
      auxDef_4204 aux_sym_2504 𝓛 E h (1 + k₀ + j * k₁) k₁ c m (1 + k₀ + (𝓛.H + 1) * k₁ + 1) r p) : False := by
  choose mid h_step_38055 hmid h_step_25942 using cells
  have hj : ∀ (j : Fin (𝓛.H + 1)) (k : ℕ), j * k + k ≤ (𝓛.H + 1) * k := fun j k => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.2
  have hr := n.hr
  choose aux_sym_8115 hB h_step_6099 h_step_31325 using fun j : Fin (𝓛.H + 1) =>
    (h_step_25942 j (1 + k₀ + (𝓛.H + 1) * k₁ + 1 + j * p.aux_sym_2) (by omega) (by have := hj j p.aux_sym_2; omega)).aux_sym_287 𝓛.aux_sym_6941 n.faces
  obtain ⟨U, hU, hδ⟩ := n.eq_of_card_lem_38 hψ hn hB
  obtain ⟨aux_sym_7730, h_step_50477⟩ := aux_sym_6262 U hU
  obtain ⟨δ, hδ⟩ := hδ aux_sym_7730
  have g1 := n.g1
  have aux_sym_629 := n.aux_sym_629
  have aux_sym_8311 := n.aux_sym_8311
  have aux_sym_7651 := n.aux_sym_7651
  rw [add_mul] at g1 aux_sym_8311
  have h_step_7703 : m * 2 ^ 𝓛.T + p.cm * 2 ^ 𝓛.T ≤ m₃ := le_of_add_le_left (le_of_add_le_left aux_sym_8311)
  have hΓ : card 𝓛.aux_sym_1905 ≤ 2 ^ g := card_eq_lem_193.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hS : card 𝓛.aux_sym_4990 ≤ 2 ^ g := card_eq_lem_198.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hh : (𝓛.H + 3) * (g + m₃) + m₃ + aux_sym_2504.s ≤ h := by
    rw [show 𝓛.H + 4 = 𝓛.H + 3 + 1 from rfl, add_mul (𝓛.H + 3)] at aux_sym_7651; omega
  have h_step_3939 : ∀ j z (a b : zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F), aux_sym_2804 aux_sym_2504.D (mid j z * aux_sym_294 (a = b)) ≤ 2 ^ m₃ := fun j z a b =>
    aux_le_lem_9868 (aux_le_lem_7731 (hmid j z).1 (by omega)) (AuxNs5954.aux_sym_294 _)
  have h_step_49225 : ∀ j z (a b : zmodDef 𝓛.T → 𝓛.aux_sym_6941 → F), AuxNs6840 0 (1 + k₀ + j.1 * k₁ + k₁) (mid j z * aux_sym_294 (a = b)) :=
    fun j z a b => (hmid j z).2.mul (AuxNs5954.aux_sym_294 _).aux_sym_2
  have h_step_41214 := card_lem_36 aux_sym_7730 (aux_sym_4681 δ) h (r := r) (fun j => aux_eq_lem_7195 (h_step_38055 j)) (by omega) (by omega)
    (fun j z a b => (aux_lem_22390 (fun z => (hE z).2) z).mul (AuxNs5954.aux_sym_294 _).aux_sym_2) h_step_49225
    (fun j z a b => aux_le_lem_9868 (aux_le_lem_7731 (card_le_lem_42 (fun z => (hE z).1) z) (by omega)) (AuxNs5954.aux_sym_294 _))
    (fun j z a b => aux_le_lem_7731 (h_step_3939 j z a b) (by omega)) (by omega) hΓ hS n.aux_sym_6260
  have pure := of_card_lem_19 aux_sym_7730 (aux_sym_4681 δ) h (i := 1 + k₀ + (𝓛.H + 1) * k₁) (by omega)
    (fun j z a b => (h_step_49225 j z a b).mono le_rfl (by have := hj j k₁; omega)) h_step_3939 (by omega) hΓ hS
    (by rw [n.H1]; omega)
  have h_step_52660 := card_lem_36 aux_sym_7730 (aux_sym_4681 δ) h (r := r) (fun j => h_step_31325 j ((𝓛.H + 3) * (g + m₃)) (by omega)) (by omega)
    hr.ge (fun j z a b => (h_step_49225 j z a b).mono le_rfl (by have := hj j k₁; omega)) (fun j z a b => (h_step_6099 j _).2) h_step_3939
    (fun j z a b => aux_le_lem_7731 (h_step_6099 j _).1 (by omega)) (by omega) hΓ hS le_rfl
  rw [← hr] at h_step_52660
  obtain ⟨A, hA, ha, hc⟩ := matrix_le_lem_23 (r := r) (fun xl aux_sym_9032 => hδ xl aux_sym_9032 ▸ n.split hψ h_step_50477 δ xl aux_sym_9032) h_step_41214 pure h_step_52660
    (by omega)
  refine of_matrix_card_lem_3 (R := 4 * r * (2 * (aux_sym_2504.D * h) + 1) ^ r * card 𝓛.aux_sym_1905) card_eq_lem_198 A (hA.trans ?_) ha hc n.acc
    (card_eq_lem_193 (𝓛 := 𝓛) ▸ n.aux_sym_5421)
  have hk : (((𝓛.H + 1) * k₁ : ℕ) : ℝ) + ((𝓛.H + 1) * p.aux_sym_2 : ℕ) ≤ 2 * r := by exact_mod_cast (by omega)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hk (by unfold Frame.ρ; positivity)).trans_eq ?_
  unfold Frame.ρ
  push_cast
  ring

end
end aux_sym_4249.AuxNs385
