module

public import Proofs.Norm.NormFinsetCard5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D'']
  {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

lemma aux_sym_4958.mono {𝒜 c nR N K aux_sym_4386 s aux_sym_10766 Φ c' h_step_54682 N' K' h_step_35584 h_step_18419 Φ'}
    (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) (hc : c ≤ c') (hR : nR ≤ h_step_54682) (hN : N ≤ N') (hK : K ≤ K')
    (hY : aux_sym_4386 ≤ h_step_35584) (hX : aux_sym_10766 ≤ h_step_18419) (hΦ : Φ ≤ Φ') :
    aux_sym_4958 𝒜 c' D h_step_54682 N' K' h_step_35584 s h_step_18419 Φ' := by
  obtain ⟨X, _, hn, π, Ψ, h1, ⟨Y, _, eq, hY', hs⟩, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1.trans hX, ⟨Y, _, eq, hY'.trans hY, hs⟩, h3.mono hc hR hN hK le_rfl,
    h4.trans hΦ⟩

lemma aux_sym_4958.aux_le_lem_9683 {𝒜 c nR N K aux_sym_4386 s aux_sym_10766 Φ} (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) : 0 ≤ aux_sym_10766 := by
  obtain ⟨X, _, _, π, Ψ, h1, -⟩ := h
  exact (Nat.cast_nonneg _).trans h1

lemma aux_sym_4958.up {𝒜 c q nR N K aux_sym_4386 s aux_sym_10766 Φ} (h : aux_sym_4958 𝒜 c D nR N K aux_sym_4386 s aux_sym_10766 Φ) (hK : K < 𝒜.z)
    (hq : 2 * c + 412 ≤ q) :
    aux_sym_4958 (𝒜.up q) 0 D nR N K aux_sym_4386 s aux_sym_10766 Φ := by
  obtain ⟨X, _, hn, π, Ψ, h1, h2, h3, h4⟩ := h
  exact ⟨X, _, hn, π, Ψ, h1, h2, h3.up hK hq, h4⟩

lemma AuxNs6218.aux_eq_lem_3993 (𝒜 : AuxNs6218) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp [add_assoc]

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
    aux_sym_4958 (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * aux_sym_4386) s (w * aux_sym_10766)
      (l * Φ + c' * aux_sym_10766 ^ 2)

lemma aux_iff_lem_176 {e l w} : aux_sym_8306 hyp D D' e l w ↔ ∀ c, ∃ c' f, AuxNs2832 hyp D D' e l w c c' f := by
  constructor <;> intro h c <;> obtain ⟨c', f, h⟩ := h c <;>
    refine ⟨c', f, fun 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ h1 h2 h3 => ?_⟩
  · exact fun sd hΦ => h 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ h1 h2 h3 sd.1 sd.2 sd.3 hΦ sd.4 sd.5 sd.6
  · exact fun aux_sym_1323 aux_sym_1492 aux_sym_4257 hΦ aux_sym_9620 aux_sym_4065 aux_sym_3922 => h 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ h1 h2 h3 ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ hΦ

namespace AuxNs2380
variable {𝒜 : AuxNs6218} {t c nR K aux_sym_4386 s s' B : ℕ} {aux_sym_10766 : ℝ}

lemma aux_lt_lem_660 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma aux_lt_lem_339 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : c * aux_sym_4386 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.aux_sym_5348

lemma aux_le_lem_3293 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) : nR ≤ 𝒜.nb :=
  (Nat.le_add_right _ _).trans h.index

lemma aux_le_lem_10237 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb :=
  (Nat.mul_le_mul hn (aux_le_lem_9505 hc)).trans h.size

lemma aux_le_lem_3699 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ aux_sym_10766 :=
  le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hc) h.aux_sym_8943

lemma aux_le_lem_6891 (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ aux_sym_10766 :=
  le_trans (by exact_mod_cast Nat.le_mul_of_pos_left (𝒜.z * 𝒜.σ₁) ht) h.aux_sym_8943

lemma mono (h : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (hc : c ≤ t) (hs : s ≤ s') :
    AuxNs2380 𝒜 c nR K aux_sym_4386 s' B aux_sym_10766 :=
  ⟨h.aux_lt_lem_660 hc, (h.aux_lt_lem_339 hc).trans_le (Nat.pow_le_pow_right two_pos hs), h.nodes,
    le_trans (by gcongr) h.index,
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (aux_le_lem_9505 hc)).trans h.size,
    h.aux_le_lem_3699 hc⟩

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
  obtain ⟨t, ht⟩ : ∃ t, t = a * b + b + (a + b * m) + (a * m + b) + u := ⟨_, rfl⟩
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hut : (u : ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  rw [div_le_iff₀ hw] at hu
  exact ⟨m, t, by exact_mod_cast (by linarith : (1 : ℝ) ≤ m), by linarith, by linarith, by omega,
    by omega, by omega, by nlinarith⟩

namespace AuxNs5330
variable {l l' w : ℝ} {a b m t : ℕ} (h : AuxNs5330 l l' w a b m t)
include h

lemma aux_le_lem_3181 (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) := by
  nlinarith [Nat.mul_le_mul_right (K + 1) h.load, Nat.zero_le (b * K)]

lemma aux_le_lem_9080 (aux_sym_4386 : ℕ) : b * (a * aux_sym_4386) ≤ t * aux_sym_4386 := by
  calc b * (a * aux_sym_4386) = (a * b) * aux_sym_4386 := by ring
    _ ≤ t * aux_sym_4386 := Nat.mul_le_mul_right _ (by   have := h.load; omega)

lemma aux_le_lem_100 (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  calc a * B + b * (m * B) = (a + b * m) * B := by ring
    _ ≤ t * B := Nat.mul_le_mul_right _ h.count

lemma aux_le_lem_3293 (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  calc nR + a * B * z + b * (m * B) * z = nR + (a * B + b * (m * B)) * z := by ring
    _ ≤ nR + t * B * z := Nat.add_le_add_left (Nat.mul_le_mul_right z (h.aux_le_lem_100 B)) nR

lemma aux_sym_389 {𝒜 : AuxNs6218} {nR K aux_sym_4386 s B : ℕ} {aux_sym_10766 : ℝ} (sd : AuxNs2380 𝒜 t nR K aux_sym_4386 s B aux_sym_10766) (e : ℕ)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ aux_sym_10766) :
    AuxNs2380 (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * aux_sym_4386) s (m * B) (w * aux_sym_10766) := by
  refine ⟨(h.aux_le_lem_3181 K).trans_lt sd.load, (h.aux_le_lem_9080 aux_sym_4386).trans_lt sd.aux_sym_5348,
    (mul_le_of_le_one_left hX hw).trans
      (sd.nodes.trans (by exact_mod_cast Nat.le_mul_of_pos_left B h.one_le)),
    (h.aux_le_lem_3293 nR B 𝒜.z).trans sd.index,
    sd.aux_le_lem_10237 (by have := h.aux_le_lem_100 B; omega) (by have := h.load; omega), ?_⟩
  show ((b * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ w * aux_sym_10766
  have h1 := mul_le_mul_of_nonneg_left sd.aux_sym_8943 hw0
  have h2 := mul_le_mul_of_nonneg_right h.aux_sym_8943 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
  push_cast at h1 ⊢
  linarith

lemma aux_le_lem_1803 {B : ℕ} {aux_sym_10766 Φ : ℝ} (hl : 0 ≤ l) (h_step_54353 : 0 ≤ aux_sym_10766) (hX : aux_sym_10766 ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * aux_sym_10766 ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  push_cast
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  linarith [mul_le_mul_of_nonneg_left hΦ hl,
    mul_le_mul_of_nonneg_right h.aux_sym_3816 (sq_nonneg (B : ℝ)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_54353 hX 2) a.cast_nonneg,
    mul_le_mul_of_nonneg_right (le_self_pow₀ hm two_ne_zero) (sq_nonneg (B : ℝ))]

lemma aux_le_lem_2245 {aux_sym_10766 Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ aux_sym_10766) :
    l' * (l * Φ + a * aux_sym_10766 ^ 2) + b * (w * aux_sym_10766) ^ 2 ≤ l' * l * Φ + t * aux_sym_10766 ^ 2 := by
  have aux_sym_7858 : ((a * m + b : ℕ) : ℝ) ≤ t := by exact_mod_cast h.aux_sym_3103
  push_cast at aux_sym_7858
  linarith [mul_le_mul_of_nonneg_right h.aux_sym_5421 (by positivity : (0 : ℝ) ≤ a * aux_sym_10766 ^ 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw0 hX) (mul_le_of_le_one_left hX hw) 2)
      b.cast_nonneg, mul_le_mul_of_nonneg_right aux_sym_7858 (sq_nonneg aux_sym_10766)]

end AuxNs5330

lemma AuxNs2832.aux_sym_169 (c : ℕ) : AuxNs2832 hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ _ _ _ _ _ hP
  exact hP.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    ((Nat.le_succ K).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)))
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (one_mul aux_sym_10766).ge
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

lemma AuxNs2832.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : AuxNs2832 hyp D D' e l w c a f)
    (h' : AuxNs2832 hyp D' D'' e' l' w' a b g) (hc : AuxNs5330 l l' w a b m t) (hl : 0 ≤ l)
    (hw0 : 0 ≤ w) (hw : w ≤ 1) : AuxNs2832 hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K aux_sym_4386 s B aux_sym_10766 Φ hO hH hk sd hΦ hP
  have h_step_54353 := hP.aux_le_lem_9683
  have h1 := h 𝒜 nR N K aux_sym_4386 (s + g) B aux_sym_10766 Φ hO hH (by omega) (sd.mono (by have := hc.count; omega)
    (Nat.le_add_right s g)) hΦ (by rwa [add_assoc])
  have h2 := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ hO hH (by show 𝒜.k + e + e' ≤ 𝒜.km; omega)
    (hc.aux_sym_389 sd e hw0 hw h_step_54353) (hc.aux_le_lem_1803 hl h_step_54353 sd.nodes hΦ) h1
  rw [← AuxNs6218.aux_eq_lem_3993]
  exact h2.mono (by have := hc.load; omega) (hc.aux_le_lem_3293 nR B 𝒜.z)
    (by have := hc.aux_le_lem_100 B; omega) (hc.aux_le_lem_3181 K) (hc.aux_le_lem_9080 aux_sym_4386) (mul_assoc _ _ _).symm.le
    (hc.aux_le_lem_2245 hw0 hw h_step_54353)

end
end aux_sym_4249.AuxNs385.AuxNs429
