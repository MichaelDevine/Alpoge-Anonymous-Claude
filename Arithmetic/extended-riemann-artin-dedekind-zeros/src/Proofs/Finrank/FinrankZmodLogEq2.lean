module

public import Proofs.Finset.FinsetCardLe21
public import Proofs.Norm.NormFinsetCard8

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

lemma card_eq_lem_115 : card (aux_sym_1288 D aux_sym_9860) = 2 * (card D * card D) + card aux_sym_9860 := by
  simp [aux_sym_1288]

lemma card_le_lem_425 : card (aux_sym_6401 D aux_sym_9860) + card (AuxStruct77 D aux_sym_9860) = 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) ∧
    card (AuxStruct77 D aux_sym_9860) ≤ card (aux_sym_6401 D aux_sym_9860) := by
  have h := Fintype.card_of_bijective (aux_bijective_lem_42 (D := D) (aux_sym_9860 := aux_sym_9860))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (aux_sym_6401 D aux_sym_9860) = card (aux_sym_941 D aux_sym_9860) * 640 + card (AuxStruct77 D aux_sym_9860) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860 =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (aux_sym_941 D aux_sym_9860) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (AuxStruct77 D aux_sym_9860) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (aux_sym_941 D aux_sym_9860), Fintype.card_prod (AuxStruct77 D aux_sym_9860), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma aux_lem_25664 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have aux_sym_2439 : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (h_step_21241 : card (aux_sym_1288 D aux_sym_9860) ≤ 8 * (card D * card D)) (h2 : card (aux_sym_1288 D aux_sym_9860) ≤ 2 * card aux_sym_9860)

include h_step_21241 in
lemma card_le_lem_221 : 40960 * card (aux_sym_6401 D aux_sym_9860) ≤ (40960 * card D) ^ 5 := by
  have h := (card_le_lem_425 (D := D) (aux_sym_9860 := aux_sym_9860)).1
  have : card (aux_sym_6401 D aux_sym_9860) ≤ 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_step_21241 h_step_21241), Nat.zero_le (card D ^ 5)]

include h_step_21241 h2 in
lemma card_le_lem_246 :
    (card (aux_sym_6401 D aux_sym_9860) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) := by
  have h := (card_le_lem_425 (D := D) (aux_sym_9860 := aux_sym_9860)).1
  have hk : card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) ≤ 16 * card (AuxStruct77 D aux_sym_9860) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h_step_21241 h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma aux_lem_20607 {aux_sym_4386 s : ℕ} {π : D → Equiv.Perm X} (h : auxDef_200 aux_sym_4386 s π) :
    auxDef_200 aux_sym_4386 s fun k : aux_sym_6401 D aux_sym_9860 => aux_sym_4233 π k.1 true * (aux_sym_4233 π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have aux_sym_1552 : ∀ l : aux_sym_1288 D aux_sym_9860, aux_decl_35 π l ∈ aux_sym_1951 e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) b, aux_sym_4233 π q b ∈ aux_sym_1951 e := by
    rintro (k | g) (_ | _)
    exacts [aux_sym_1552 _, mul_mem (aux_sym_1552 _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma aux_le_lem_5349 {x x' d L c : ℕ} {δ Ψ h_step_17131 Φ aux_sym_10766 : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ aux_sym_10766)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * h_step_17131 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * h_step_17131 ≤ (1 + δ) * Φ + (d * c : ℕ) * aux_sym_10766 ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ aux_sym_10766 ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma aux_le_lem_9419 {u B : ℕ} {δ Φ aux_sym_10766 : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ : δ ≤ 1) (h_step_54353 : 0 ≤ aux_sym_10766)
    (hX : aux_sym_10766 ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * aux_sym_10766 ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := h_step_54353.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * aux_sym_10766 ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma aux_le_lem_10089 {x A m u c t : ℕ} {δ y Ψ Φ aux_sym_10766 : ℝ} (aux_sym_6035 : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ aux_sym_10766) (hy0 : 0 ≤ y) (hy : y ≤ aux_sym_10766)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * aux_sym_10766 ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * aux_sym_10766 ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have aux_sym_2239 : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg aux_sym_6035 (mul_nonneg aux_sym_6035 aux_sym_6035)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have aux_sym_7098 := mul_le_mul_of_nonneg_right e2 hΦ
  have aux_sym_9858 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg aux_sym_10766))
  have aux_sym_4813 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) aux_sym_2239
  have aux_sym_2697 := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) aux_sym_2239
  have aux_sym_6329 := mul_le_mul_of_nonneg_right ht' (sq_nonneg aux_sym_10766)
  have h_step_12797 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma card_le_lem_75 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma exists_of_card_lem_4 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) {a : ℕ} (hL : card (aux_sym_1288 D aux_sym_9860) = 2 ^ a)
    (hL2 : 2 ≤ card (aux_sym_1288 D aux_sym_9860))
    (aux_sym_5421 : (card (aux_sym_6401 D aux_sym_9860) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860)) (c : ℕ) :
    ∃ t f, AuxNs2832 hyp D (aux_sym_6401 D aux_sym_9860) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have h_step_4828 : card (zmodDef a) = card (aux_sym_1288 D aux_sym_9860) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := aux_lem_587 D (zmodDef a) (aux_sym_1288 D aux_sym_9860) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq h_step_4828) c hδ
  obtain ⟨c₂, h₂⟩ := star D aux_sym_9860 c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (aux_sym_6401 D aux_sym_9860) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → zmodDef a), ?_⟩
  rintro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, h_step_15337, sym, aux_sym_1793, aux_sym_3103⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    aux_sym_10366.unfold (F := Fin (2 * card D + 1) → zmodDef a) sym (sd.aux_lt_lem_339 (c := card D) (by omega))
  have aux_sym_8482 := card_le_lem_75 (by rwa [h_step_4828]) ε
  have h_step_54353 : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast aux_sym_8482
  have h_step_49382 : (card X' : ℝ) ≤ aux_sym_10766 := by linarith [(card X').cast_nonneg (α := ℝ)]
  have h_step_24245 : card X' ≤ B := by exact_mod_cast h_step_49382.trans sd.nodes
  have h_step_12115 : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h_step_17131, ns', h_step_17023⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift aux_sym_1793 (sd.aux_lt_lem_660 (by omega)) (aux_sym_3103.trans hΦ)
  have hA : card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) = card D * (card (aux_sym_1288 D aux_sym_9860) * card (aux_sym_1288 D aux_sym_9860)) := by
    simp only [Fintype.card_prod]
  have aux_sym_5862 := aux_le_lem_5349 (d := card D) hδ.le h_step_49382 aux_sym_3103 h_step_17023
  have tb := aux_le_lem_9419 (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) h_step_17131 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt h_step_12115 sd.load)
    (by rw [hA]; exact aux_sym_5862.trans tb)
    sd.aux_le_lem_3293 (sd.aux_le_lem_10237 (Nat.mul_le_mul (by omega) h_step_24245) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := aux_lem_20607 (aux_sym_9860 := aux_sym_9860) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.aux_sym_9551 (Equiv.refl _)).mono (by omega) ?_ ?_ h_step_12115 le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h_step_24245)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact aux_le_lem_10089 (u := card D * c₁) hδ.le (by norm_num) ns'.aux_sym_189
      (le_trans (mul_nonneg (by positivity) aux_sym_1793.aux_sym_189) aux_sym_3103) h_step_49382 (by positivity)
      (sd.aux_le_lem_6891 (by omega)) aux_sym_5421 (by omega) (by rw [hA]; exact aux_sym_5862)

lemma card_le_lem_172 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → aux_sym_7695 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (aux_sym_6401 D (Fin σ)) ∧ 40960 * card (aux_sym_6401 D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, AuxNs2832 hyp D (aux_sym_6401 D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := aux_lem_25664 hD
  have hL : card (aux_sym_1288 D (Fin σ)) = 2 ^ a := by rw [card_eq_lem_115, Fintype.card_fin, h1]
  have h_step_21241 : card (aux_sym_1288 D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (aux_sym_1288 D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (aux_sym_1288 D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [card_eq_lem_115]; omega
  have hP : 0 < card (D × aux_sym_1288 D (Fin σ) × aux_sym_1288 D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := card_le_lem_425 (D := D) (aux_sym_9860 := Fin σ)
  exact ⟨σ, by omega, card_le_lem_221 h_step_21241, fun c => exists_of_card_lem_4 hh hL hL2 (card_le_lem_246 h_step_21241 h2') c⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
