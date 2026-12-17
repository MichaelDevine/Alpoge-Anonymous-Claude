module

public import Proofs.Finset.FinsetCardLe6

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : AuxNs3363 → AuxNs841 → ℕ → Prop}

structure AuxNs5609 (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace AuxNs5609
variable {c q C : ℕ} (h : AuxNs5609 c q C)
include h

lemma aux_sym_32 : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma aux_le_lem_1803 : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma aux_le_lem_8742 : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.aux_sym_32
  omega
lemma aux_sym_266 : c + 8 ≤ C := by
  have := h.reset
  have := h.aux_le_lem_8742
  omega
lemma aux_lt_lem_21 (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.aux_sym_266)

lemma aux_le_lem_3181 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.aux_sym_266]

lemma aux_le_lem_100 (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.aux_le_lem_1803

lemma aux_le_lem_78 {z : ℕ} [Fact (2 ≤ z)] (Γ : aux_sym_190 (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := aux_sym_2007 h.aux_le_lem_8742
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.aux_sym_32

lemma aux_lem_27392 {z : ℕ} [Fact (2 ≤ z)] (Γ : aux_sym_190 (Fin z) z) : Γ.aux_decl_53 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (aux_le_lem_9505 hq).trans ((Nat.le_add_right _ _).trans (h.aux_le_lem_78 Γ))

end AuxNs5609

structure AuxNs5375 (𝒜 : AuxNs6218) (C e I nR K aux_sym_4386 s B : ℕ) (x : ℝ) : Prop where
  aux_sym_9631 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  aux_sym_5348 : C ^ I * aux_sym_4386 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  aux_sym_8943 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace AuxNs5375
variable {𝒜 : AuxNs6218} {c q C e I nR K aux_sym_4386 s B : ℕ} {x : ℝ} (hc : AuxNs5609 c q C)
  (sd : AuxNs5375 𝒜 C e (I + 1) nR K aux_sym_4386 s B x)
include hc sd

omit sd in
lemma aux_lem_29928 (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.aux_le_lem_100 B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma aux_le_lem_519 : C ^ I * (c * aux_sym_4386) ≤ C ^ (I + 1) * aux_sym_4386 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.aux_sym_266

lemma aux_le_lem_9807 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.aux_le_lem_3181 K)

lemma move (s' : ℕ) : AuxNs2380 𝒜 c nR K aux_sym_4386 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.aux_lt_lem_21 I)
    have := sd.aux_le_lem_9807 hc
    omega
  aux_sym_5348 := ((Nat.le_mul_of_pos_left _ (hc.aux_lt_lem_21 I)).trans (aux_le_lem_519 hc)).trans_lt
    (sd.aux_sym_5348.trans_le (aux_decl_287 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((aux_lem_29928 hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.aux_decl_53 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.aux_le_lem_100 B) (hc.aux_lem_27392 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.aux_sym_266, by omega]
      _ ≤ 𝒜.nb := sd.size
  aux_sym_8943 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.aux_sym_8943
    exact ((Nat.le_add_right _ _).trans hc.aux_sym_266).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma aux_sym_302 : AuxNs5375 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * aux_sym_4386) s B (x / 2) where
  aux_sym_9631 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.aux_sym_9631
  load := aux_le_lem_9807 (𝒜 := 𝒜) hc sd
  aux_sym_5348 := (aux_le_lem_519 hc).trans_lt sd.aux_sym_5348
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.aux_sym_8943
    linarith [sd.nodes]
  index := (aux_lem_29928 hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.aux_le_lem_78 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  aux_sym_8943 := by
    have aux_sym_8943 := sd.aux_sym_8943
    push_cast at aux_sym_8943 ⊢
    rw [pow_succ] at aux_sym_8943
    linarith

end AuxNs5375

private lemma aux_le_lem_651 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma AuxNs2832.aux_decl_82 {c q C e f I : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : AuxNs5609 c q C) {𝒜 : AuxNs6218} {nR N K aux_sym_4386 s s' B : ℕ} {x : ℝ} (ok : 𝒜.AuxNs149) (hy : 𝒜.AuxNs327 hyp)
    (sd : AuxNs5375 𝒜 C e (I + 1) nR K aux_sym_4386 s B x) (H : aux_sym_4958 𝒜 0 D nR N K aux_sym_4386 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    aux_sym_4958 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * aux_sym_4386) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.aux_le_lem_9683
  have aux_sym_9631 : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.aux_sym_9631
  have aux_sym_3816 : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have aux_sym_864 := h 𝒜 nR N K aux_sym_4386 (s + s') ((c + 8) * B) x _ ok hy aux_sym_9631 (sd.move hc s') aux_sym_3816 H
  exact (aux_sym_864.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (aux_le_lem_651 hl)

lemma AuxNs2832.aux_sym_5742 {c q C e f : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : AuxNs5609 c q C) (I : ℕ) : ∀ (𝒜 : AuxNs6218) (nR N K aux_sym_4386 s B k' : ℕ) (x : ℝ), 𝒜.AuxNs149 → 𝒜.AuxNs327 hyp →
    k' = 𝒜.k + e * I → AuxNs5375 𝒜 C e I nR K aux_sym_4386 s B x → aux_sym_4958 𝒜 0 D nR N K aux_sym_4386 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : aux_sym_190 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      aux_sym_4958 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * aux_sym_4386) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K aux_sym_4386 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K aux_sym_4386 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.aux_sym_302 hc)
      (h.aux_decl_82 hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (AuxNs5375.aux_lem_29928 hc _) ?_ le_rfl (AuxNs5375.aux_le_lem_519 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.aux_le_lem_78 _)
    · simpa only [mul_one] using AuxNs5375.aux_lem_29928 (nR := N) (I := I) (B := B) hc 1

lemma AuxNs2832.aux_sym_9828 {c e f : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, AuxNs4126 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, AuxNs5609 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K aux_sym_4386 s B ok hy aux_sym_9631 load aux_sym_5348 index size aux_sym_8943 H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.aux_sym_5742 hl hw hc I 𝒜 nR N K aux_sym_4386 s B _ B ok hy rfl
    ⟨aux_sym_9631, load, aux_sym_5348, le_rfl, index, size, Nat.cast_le.2 aux_sym_8943⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.aux_sym_266

end
end aux_sym_4249.AuxNs385.AuxNs429
