module

public import Proofs.Finset.FinsetCardLe6
public import Proofs.Norm.NormFinsetCard4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop} {D aux_sym_9860 X : Type} [Fintype D] [Fintype aux_sym_9860] [Fintype X]

lemma card_eq_lem_115 : card (aux_sym_1288 D aux_sym_9860) = 2 * (card D * card D) + card aux_sym_9860 := by simp

lemma card_le_lem_425 : card (aux_sym_6401 D aux_sym_9860) + card (AuxStruct77 D aux_sym_9860) = 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) ∧
    card (AuxStruct77 D aux_sym_9860) ≤ card (aux_sym_6401 D aux_sym_9860) := by
  have kinds : card (aux_sym_941 D aux_sym_9860) + (card (AuxStruct77 D aux_sym_9860) + card (AuxStruct77 D aux_sym_9860)) = card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) := by
    rw [← Fintype.card_of_bijective (aux_bijective_lem_42 (D := D) (aux_sym_9860 := aux_sym_9860)), Fintype.card_sum, Fintype.card_sum]
  have sum : card (aux_sym_6401 D aux_sym_9860) = card (aux_sym_941 D aux_sym_9860) * 640 + card (AuxStruct77 D aux_sym_9860) * 1279 := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_const, card_univ, smul_eq_mul]
  omega

private lemma aux_lem_25664 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  have low := Nat.lt_pow_succ_log_self one_lt_two (4 * (d * d))
  have high := Nat.pow_log_le_self 2 (x := 4 * (d * d)) (by positivity)
  refine ⟨Nat.log 2 (4 * (d * d)) + 1, 2 ^ (Nat.log 2 (4 * (d * d)) + 1) - 2 * (d * d), ?_, ?_, ?_⟩ <;> omega

section Count
variable (h_step_21241 : card (aux_sym_1288 D aux_sym_9860) ≤ 8 * (card D * card D)) (h2 : card (aux_sym_1288 D aux_sym_9860) ≤ 2 * card aux_sym_9860)

include h_step_21241 in
lemma card_le_lem_221 : 40960 * card (aux_sym_6401 D aux_sym_9860) ≤ (40960 * card D) ^ 5 := by
  have h := (Nat.le_add_right _ _).trans_eq (card_le_lem_425 (D := D) (aux_sym_9860 := aux_sym_9860)).1
  rw [Fintype.card_prod, Fintype.card_prod] at h
  calc 40960 * card (aux_sym_6401 D aux_sym_9860)
      ≤ 40960 * (640 * (card D * (8 * (card D * card D) * (8 * (card D * card D))))) := by
        refine Nat.mul_le_mul_left _ (h.trans ?_)
        gcongr
    _ = 40960 ^ 2 * card D ^ 5 := by ring
    _ ≤ 40960 ^ 5 * card D ^ 5 := by gcongr; norm_num
    _ = (40960 * card D) ^ 5 := (mul_pow ..).symm

include h_step_21241 h2 in
lemma card_le_lem_246 : (card (aux_sym_6401 D aux_sym_9860) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) := by
  have part : card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) ≤ 16 * card (AuxStruct77 D aux_sym_9860) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    calc card D * (card (aux_sym_1288 D aux_sym_9860) * card (aux_sym_1288 D aux_sym_9860)) ≤ card D * (8 * (card D * card D) * (2 * card aux_sym_9860)) := by gcongr
      _ = 16 * card (AuxStruct77 D aux_sym_9860) := by simp only [Fintype.card_prod]; ring
  have h_step_52742 := (Nat.cast_le (α := ℝ)).2 part
  have sum := congrArg (Nat.cast (R := ℝ)) (card_le_lem_425 (D := D) (aux_sym_9860 := aux_sym_9860)).1
  push_cast at h_step_52742 sum
  linarith

end Count

private lemma aux_lem_20607 {aux_sym_4386 s : ℕ} {π : D → Equiv.Perm X} (h : auxDef_200 aux_sym_4386 s π) :
    auxDef_200 aux_sym_4386 s fun k : aux_sym_6401 D aux_sym_9860 => aux_sym_4233 π k.1 true * (aux_sym_4233 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, h_step_34068, comm⟩ := h
  have h_step_45298 : ∀ l : aux_sym_1288 D aux_sym_9860, aux_decl_35 π l ∈ aux_sym_1951 e := by
    rintro (l | l)
    exacts [comm _, one_mem _]
  have h_step_49868 : ∀ (q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) b, aux_sym_4233 π q b ∈ aux_sym_1951 e := by
    rintro (k | g) (_ | _)
    exacts [h_step_45298 _, mul_mem (h_step_45298 _) (comm _), comm _, comm _]
  exact ⟨Y, _, e, h_step_34068, fun k => mul_mem (h_step_49868 _ _) (inv_mem (h_step_49868 _ _))⟩

private lemma aux_le_lem_5349 {x x' d L c : ℕ} {δ Ψ h_step_17131 Φ aux_sym_10766 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ aux_sym_10766) (hΦ : x * d * Ψ ≤ Φ)
    (h : x' * L ^ 2 * h_step_17131 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_step_17131 ≤ (1 + δ) * Φ + (d * c : ℕ) * aux_sym_10766 ^ 2 :=
  calc x' * (d * (L * L) : ℕ) * h_step_17131 = d * (x' * L ^ 2 * h_step_17131) := by push_cast; ring
    _ ≤ d * ((1 + δ) * x * Ψ + c * x' ^ 2) := by gcongr
    _ = (1 + δ) * (x * d * Ψ) + (d * c : ℕ) * x' ^ 2 := by push_cast;       ring
    _ ≤ (1 + δ) * Φ + (d * c : ℕ) * aux_sym_10766 ^ 2 := by gcongr

private lemma aux_le_lem_9419 {u B : ℕ} {δ Φ aux_sym_10766 : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ : δ ≤ 1) (h_step_54353 : 0 ≤ aux_sym_10766) (hX : aux_sym_10766 ≤ B)
    (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * aux_sym_10766 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 :=
  calc (1 + δ) * Φ + u * aux_sym_10766 ^ 2 ≤ (1 + δ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ ≤ (1 + 1 : ℝ) * B ^ 2 + u * B ^ 2 := by gcongr
    _ = (u + 2 : ℝ) * B ^ 2 := by ring
    _ ≤ (u + 2 : ℝ) ^ 2 * B ^ 2 := by
        gcongr
        exact le_self_pow₀ (by linarith [u.cast_nonneg (α := ℝ)]) two_ne_zero
    _ = ((u + 2) * B : ℕ) ^ 2 := by push_cast; ring

private lemma aux_le_lem_10089 {x A m u c t : ℕ} {δ y Ψ Φ aux_sym_10766 : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ : 4 * δ ≤ 1) (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ)
    (hx : x ≤ aux_sym_10766) (hy0 : 0 ≤ y) (hy : y ≤ aux_sym_10766) (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * aux_sym_10766 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * aux_sym_10766 ^ 2 := by
  have hX : 0 ≤ aux_sym_10766 := hy0.trans hy
  have ht' : (u + 2 * (m * c) : ℝ) ≤ t := by exact_mod_cast ht
  have pos : 0 ≤ 1 - 4 * δ := by linarith
  have once : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have aux_sym_10228 : (1 - 4 * δ) * (1 + δ) * (1 + δ) ≤ 1 - δ := by nlinarith [mul_nonneg aux_sym_6035 (mul_nonneg aux_sym_6035 aux_sym_6035)]
  have main : x * m * ((1 + δ) * (Ψ / 640)) ≤ (1 - δ) * Φ + u * aux_sym_10766 ^ 2 :=
    calc x * m * ((1 + δ) * (Ψ / 640)) ≤ x * ((1 - 4 * δ) * 640 * A) * ((1 + δ) * (Ψ / 640)) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (x * A * Ψ) := by ring
      _ ≤ (1 - 4 * δ) * (1 + δ) * ((1 + δ) * Φ + u * aux_sym_10766 ^ 2) := by gcongr
      _ = (1 - 4 * δ) * (1 + δ) * (1 + δ) * Φ + (1 - 4 * δ) * (1 + δ) * (u * aux_sym_10766 ^ 2) := by ring
      _ ≤ (1 - δ) * Φ + 1 * (u * aux_sym_10766 ^ 2) := by gcongr
      _ = (1 - δ) * Φ + u * aux_sym_10766 ^ 2 := by ring
  calc x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y)
      = x * m * ((1 + δ) * (Ψ / 640)) + m * c * (x * x + x * y) := by ring
    _ ≤ (1 - δ) * Φ + u * aux_sym_10766 ^ 2 + m * c * (aux_sym_10766 * aux_sym_10766 + aux_sym_10766 * aux_sym_10766) := by gcongr
    _ = (1 - δ) * Φ + (u + 2 * (m * c)) * aux_sym_10766 ^ 2 := by ring
    _ ≤ (1 - δ) * Φ + t * aux_sym_10766 ^ 2 := by gcongr

private lemma card_le_lem_75 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma exists_of_card_lem_4 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) {a : ℕ} (hL : card (aux_sym_1288 D aux_sym_9860) = 2 ^ a)
    (hL2 : 2 ≤ card (aux_sym_1288 D aux_sym_9860))
    (aux_sym_5421 : (card (aux_sym_6401 D aux_sym_9860) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860)) (c : ℕ) :
    ∃ t f, AuxNs2832 hyp D (aux_sym_6401 D aux_sym_9860) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_step_56137 : card (zmodDef a) = 2 ^ a := by simp
  obtain ⟨c₁, merge⟩ := aux_lem_587 D (zmodDef a) (aux_sym_1288 D aux_sym_9860) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq (h_step_56137.trans hL.symm)) c hδ
  obtain ⟨c₂, cross⟩ := star D aux_sym_9860 c₁ hδ
  obtain ⟨t, h₁, h_step_4263, hd, h_step_47910, h_step_40890⟩ : ∃ t, c₁ ≤ t ∧ c₁ * c₂ + c₂ ≤ t ∧ card D + 1 ≤ t ∧
      card D * c₁ + 2 * (card (aux_sym_6401 D aux_sym_9860) * c₂) ≤ t ∧ 6 + c₂ * (card D * c₁ + 3) ≤ t :=
    ⟨c₁ + (c₁ * c₂ + c₂) + (card D + 1) + (card D * c₁ + 2 * (card (aux_sym_6401 D aux_sym_9860) * c₂)) + (6 + c₂ * (card D * c₁ + 3)),
      by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → zmodDef a),
    fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy aux_sym_9143 sd hΦ H => ?_⟩
  have hX := H.aux_le_lem_9683
  obtain ⟨X, _, _, π, Ψ, h_step_15337, sym, state, aux_sym_3103⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.aux_lt_lem_339 (by omega))
  obtain ⟨h_step_17131, h_step_5864, h_step_7989⟩ := merge 𝒜 X X' π π' ε v nR N K B Ψ lift state (sd.aux_lt_lem_660 h₁) (aux_sym_3103.trans hΦ)
  have aux_sym_8482 : (card X' : ℝ) * 2 ≤ aux_sym_10766 :=
    le_trans (by exact_mod_cast card_le_lem_75 (hL2.trans_eq (hL.trans h_step_56137.symm)) ε) h_step_15337
  have h_step_14120 : (card X' : ℝ) ≤ aux_sym_10766 := by linarith
  have hXB : card X' ≤ B := by exact_mod_cast h_step_14120.trans sd.nodes
  have h_step_55970 := aux_le_lem_5349 hδ.le h_step_14120 aux_sym_3103 h_step_7989
  rw [← Fintype.card_prod, ← Fintype.card_prod] at h_step_55970
  have load : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) := le_trans (by nlinarith) (Nat.mul_le_mul_right _ h_step_4263)
  have state₂ := cross 𝒜 X' π' nR _ _ ((card D * c₁ + 2) * B) h_step_17131 ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) h_step_5864 (load.trans_lt sd.load)
    (h_step_55970.trans (aux_le_lem_9419 hδ.le (by norm_num) hX sd.nodes hΦ)) sd.aux_le_lem_3293
    (sd.aux_le_lem_10237 (Nat.mul_le_mul (by omega) hXB) (by omega))
  have count : N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + t * B :=
    calc N + 6 * B + c₂ * ((card D * c₁ + 2) * B + card X') ≤ N + 6 * B + c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
      _ = N + (6 + c₂ * (card D * c₁ + 3)) * B := by ring
      _ ≤ N + t * B := by gcongr
  obtain ⟨Y, _, e, h_step_34068, comm⟩ := aux_lem_20607 (aux_sym_9860 := aux_sym_9860) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith, ⟨Y, _, e, h_step_34068.trans (Nat.le_mul_of_pos_left _ (by omega)), comm⟩,
    (state₂.aux_sym_9551 (.refl _)).mono (by omega) (by gcongr; omega) count load le_rfl, ?_⟩
  have h_step_6692 : 0 ≤ Φ := le_trans (mul_nonneg (by positivity) state.aux_sym_189) aux_sym_3103
  exact aux_le_lem_10089 hδ.le (by norm_num) h_step_5864.aux_sym_189 h_step_6692 h_step_14120 (by positivity) (sd.aux_le_lem_6891 (by omega)) aux_sym_5421 h_step_47910 h_step_55970

lemma card_le_lem_172 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ σ, 0 < card (aux_sym_6401 D (Fin σ)) ∧ 40960 * card (aux_sym_6401 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, AuxNs2832 hyp D (aux_sym_6401 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, ha, h_step_21241, h2⟩ := aux_lem_25664 hD
  have hL : card (aux_sym_1288 D (Fin σ)) = 2 ^ a := by rw [card_eq_lem_115, Fintype.card_fin, ha]
  have h_step_12493 := Nat.mul_pos hD hD
  have hσ : 0 < σ := by omega
  refine ⟨σ, lt_of_lt_of_le ?_ card_le_lem_425.2, card_le_lem_221 (hL ▸ h_step_21241), exists_of_card_lem_4 hh hL (by omega)
    (card_le_lem_246 (hL ▸ h_step_21241) (by rwa [hL, Fintype.card_fin]))⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  positivity

end
end aux_sym_4249.AuxNs385.AuxNs429
