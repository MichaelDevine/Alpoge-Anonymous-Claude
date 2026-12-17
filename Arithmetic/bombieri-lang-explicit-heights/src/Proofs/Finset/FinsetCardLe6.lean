module

public import Proofs.Norm.NormFinsetCard

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

lemma aux_sym_4958.mono {𝒜 c nR N K aux_sym_4386 s aux_sym_10766 Φ c' h_step_54682 N' K' h_step_35584 h_step_18419 Φ'} (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) (hc : c ≤ c')
    (hR : nR ≤ h_step_54682) (hN : N ≤ N') (hK : K ≤ K') (hY : aux_sym_4386 ≤ h_step_35584) (hX : aux_sym_10766 ≤ h_step_18419) (hΦ : Φ ≤ Φ') :
    aux_sym_4958 𝒜 c' D h_step_54682 N' K' h_step_35584 s h_step_18419 Φ' := by
  obtain ⟨X, _, _, π, Ψ, h_step_15337, ⟨Y, _, e, h_step_34068, comm⟩, state, aux_sym_3103⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_step_15337.trans hX, ⟨Y, _, e, h_step_34068.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    aux_sym_3103.trans hΦ⟩

lemma aux_sym_4958.aux_le_lem_9683 {𝒜 c nR N K aux_sym_4386 s aux_sym_10766 Φ} (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) : 0 ≤ aux_sym_10766 := by
  obtain ⟨X, _, _, _, _, h_step_15337, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) h_step_15337

lemma aux_sym_4958.up {𝒜 c q nR N K aux_sym_4386 s aux_sym_10766 Φ} (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    aux_sym_4958 (𝒜.up q) 0 D nR N K aux_sym_4386 s aux_sym_10766 Φ := by
  obtain ⟨X, _, _, π, Ψ, h_step_15337, sym, state, aux_sym_3103⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, h_step_15337, sym, state.up hK hq, aux_sym_3103⟩

lemma AuxNs6218.aux_eq_lem_3993 (𝒜 : AuxNs6218) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [AuxNs6218.next, Nat.add_assoc]

structure AuxNs2380 (𝒜 : AuxNs6218) (c nR K aux_sym_4386 s B : ℕ) (aux_sym_10766 : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  aux_sym_5348 : c * aux_sym_4386 < 2 ^ s
  nodes : aux_sym_10766 ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb
  aux_sym_8943 : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ aux_sym_10766

def AuxNs2832 (hyp : AuxNs3363 → AuxNs841 → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : AuxNs6218) nR N K aux_sym_4386 s (B : ℕ) (aux_sym_10766 Φ : ℝ), 𝒜.AuxNs149 → 𝒜.AuxNs327 hyp → 𝒜.k + e ≤ 𝒜.km →
    AuxNs2380 𝒜 c' nR K aux_sym_4386 s B aux_sym_10766 → Φ ≤ B ^ 2 → aux_sym_4958 𝒜 c D nR N K aux_sym_4386 (s + f) aux_sym_10766 Φ →
    aux_sym_4958 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * aux_sym_4386) s (w * aux_sym_10766) (l * Φ + c' * aux_sym_10766 ^ 2)

lemma aux_iff_lem_176 {e l w} : aux_sym_8306 hyp D D' e l w ↔ ∀ c, ∃ c' f, AuxNs2832 hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk sd.load sd.aux_sym_5348 sd.nodes hΦ sd.index sd.size sd.aux_sym_8943
  · intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk h1 h2 h3 hΦ h4 h5 aux_sym_10106
    exact h 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ hΦ

namespace AuxNs2380
variable {𝒜 : AuxNs6218} {t c nR K aux_sym_4386 s s' B : ℕ} {aux_sym_10766 : ℝ}

lemma aux_lt_lem_660 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma aux_lt_lem_339 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : c * aux_sym_4386 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.aux_sym_5348

lemma aux_le_lem_3293 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma aux_le_lem_10237 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb := (Nat.mul_le_mul hn (aux_le_lem_9505 hc)).trans h.size

lemma aux_le_lem_3699 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ aux_sym_10766 :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.aux_sym_8943

lemma aux_le_lem_6891 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ aux_sym_10766 := by
  simpa using h.aux_le_lem_3699 ht

lemma mono (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) (hs : s ≤ s') : AuxNs2380 𝒜 c nR K aux_sym_4386 s' B aux_sym_10766 where
  load := h.aux_lt_lem_660 hc
  aux_sym_5348 := (h.aux_lt_lem_339 hc).trans_le (aux_decl_287 hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.aux_le_lem_10237 (by gcongr) hc
  aux_sym_8943 := h.aux_le_lem_3699 hc

end AuxNs2380

structure AuxNs5330 (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  aux_sym_3816 : l + a ≤ m
  aux_sym_5421 : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  aux_sym_3103 : a * m + b ≤ t
  aux_sym_8943 : b ≤ w * t

lemma aux_exists_lem_570 {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, AuxNs5330 l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace AuxNs5330
variable {l l' w : ℝ} {a b m t : ℕ} (h : AuxNs5330 l l' w a b m t)
include h

lemma aux_le_lem_3181 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma aux_le_lem_9080 (aux_sym_4386 : ℕ) : b * (a * aux_sym_4386) ≤ t * aux_sym_4386 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma aux_le_lem_100 (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma aux_le_lem_3293 (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.aux_le_lem_100 B)) _

lemma aux_sym_389 {𝒜 : AuxNs6218} {nR K aux_sym_4386 s B : ℕ} {aux_sym_10766 : ℝ} (sd : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ aux_sym_10766) :
    AuxNs2380 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * aux_sym_4386) s (m * B) (w * aux_sym_10766) where
  load := (h.aux_le_lem_3181 K).trans_lt sd.load
  aux_sym_5348 := (h.aux_le_lem_9080 aux_sym_4386).trans_lt sd.aux_sym_5348
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.aux_le_lem_3293 nR B 𝒜.z).trans sd.index
  size := sd.aux_le_lem_10237 ((Nat.le_add_left _ _).trans (h.aux_le_lem_100 B)) ((Nat.le_add_left _ _).trans h.load)
  aux_sym_8943 := by
    have aux_sym_8943 := sd.aux_sym_8943
    push_cast at aux_sym_8943 ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.aux_sym_8943 (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * aux_sym_10766 := mul_le_mul_of_nonneg_left aux_sym_8943 hw0

lemma aux_le_lem_1803 {B : ℕ} {aux_sym_10766 Φ : ℝ} (hl : 0 ≤ l) (h_step_54353 : 0 ≤ aux_sym_10766) (hX : aux_sym_10766 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * aux_sym_10766 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * aux_sym_10766 ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.aux_sym_3816.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma aux_le_lem_2245 {aux_sym_10766 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ aux_sym_10766) :
    l' * (l * Φ + a * aux_sym_10766 ^ 2) + b * (w * aux_sym_10766) ^ 2 ≤ l' * l * Φ + t * aux_sym_10766 ^ 2 := by
  have h_step_9326 : w * aux_sym_10766 ≤ aux_sym_10766 := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.aux_sym_3103
  calc l' * (l * Φ + a * aux_sym_10766 ^ 2) + b * (w * aux_sym_10766) ^ 2 = l' * l * Φ + (a * l' * aux_sym_10766 ^ 2 + b * (w * aux_sym_10766) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * aux_sym_10766 ^ 2 + b * aux_sym_10766 ^ 2) := by gcongr; exact h.aux_sym_5421
    _ = l' * l * Φ + (a * m + b) * aux_sym_10766 ^ 2 := by ring
    _ ≤ l' * l * Φ + t * aux_sym_10766 ^ 2 := by gcongr

end AuxNs5330

lemma AuxNs2832.aux_sym_169 (c : ℕ) : AuxNs2832 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma AuxNs2832.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : AuxNs2832 hyp D D' e l w c a f)
    (h' : AuxNs2832 hyp D' D'' e' l' w' a b g) (hc : AuxNs5330 l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : AuxNs2832 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ ok hy hk sd hΦ H
  have hX := H.aux_le_lem_9683
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K aux_sym_4386 (s + g) B aux_sym_10766 Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.aux_sym_389 sd e hw0 hw hX) (hc.aux_le_lem_1803 hl hX sd.nodes hΦ) first
  rw [AuxNs6218.aux_eq_lem_3993] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.aux_le_lem_3293 ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.aux_le_lem_100 B) _)) (hc.aux_le_lem_3181 K) (hc.aux_le_lem_9080 aux_sym_4386)
    (mul_assoc ..).ge (hc.aux_le_lem_2245 hw0 hw hX)

end
end aux_sym_4249.AuxNs385.AuxNs429
