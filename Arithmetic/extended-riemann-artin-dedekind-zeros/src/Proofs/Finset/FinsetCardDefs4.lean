module

public import Proofs.Finset.FinsetCardLe21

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

lemma aux_sym_32 : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma aux_le_lem_1803 : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma aux_le_lem_8742 : q ≤ C := by
  have := h.aux_sym_32; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma aux_sym_266 : c + 8 ≤ C := by
  have := h.aux_le_lem_8742; have := h.reset; omega
lemma aux_lt_lem_21 (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.aux_sym_266; omega)

lemma aux_le_lem_3181 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.aux_sym_266; nlinarith

lemma aux_le_lem_100 (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.aux_le_lem_1803

lemma aux_le_lem_78 {z : ℕ} [Fact (2 ≤ z)] (Γ : aux_sym_190 (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (aux_sym_2007 (z := z) h.aux_le_lem_8742) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.aux_sym_32
  rw [mul_assoc] at h3; omega

lemma aux_lem_27392 {z : ℕ} [Fact (2 ≤ z)] (Γ : aux_sym_190 (Fin z) z) : Γ.aux_decl_53 c ≤ C * (Γ.S + z ^ C) :=
  (aux_sym_10366.aux_lem_27392 (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.aux_le_lem_78 Γ))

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
lemma aux_lem_29928 (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.aux_le_lem_100 B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma aux_le_lem_519 : C ^ I * (c * aux_sym_4386) ≤ C ^ (I + 1) * aux_sym_4386 := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.aux_sym_266; omega))

lemma aux_le_lem_9807 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.aux_le_lem_3181 K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : AuxNs2380 𝒜 c nR K aux_sym_4386 (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.aux_lt_lem_21 I)).trans (aux_le_lem_9807 hc sd))
  aux_sym_5348 := ((Nat.le_mul_of_pos_left _ (hc.aux_lt_lem_21 I)).trans (aux_le_lem_519 hc)).trans_lt
    (sd.aux_sym_5348.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((aux_lem_29928 hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.aux_le_lem_100 B) (hc.aux_lem_27392 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.aux_sym_266; gcongr <;> omega
      _ ≤ _ := sd.size
  aux_sym_8943 := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.aux_sym_266.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.aux_sym_8943

lemma aux_sym_302 : AuxNs5375 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * aux_sym_4386) s B (x / 2) where
  aux_sym_9631 := by have := sd.aux_sym_9631; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (aux_le_lem_9807 hc sd).trans le_rfl
  aux_sym_5348 := (aux_le_lem_519 hc).trans_lt sd.aux_sym_5348
  nodes := by have := (Nat.cast_nonneg _).trans sd.aux_sym_8943; linarith [sd.nodes]
  index := (aux_lem_29928 hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.aux_le_lem_78 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  aux_sym_8943 := by
    have := sd.aux_sym_8943; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end AuxNs5375

private lemma aux_le_lem_651 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma AuxNs2832.aux_decl_82 {c q C e f I : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : AuxNs5609 c q C) {𝒜 : AuxNs6218} {nR N K aux_sym_4386 s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.AuxNs149) (hy : 𝒜.AuxNs327 hyp) (sd : AuxNs5375 𝒜 C e (I + 1) nR K aux_sym_4386 s B x)
    (H : aux_sym_4958 𝒜 0 D nR N K aux_sym_4386 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    aux_sym_4958 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * aux_sym_4386) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.aux_le_lem_9683
  have mv := AuxNs5375.move hc sd s'
  refine ((h 𝒜 nR N K aux_sym_4386 (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (aux_le_lem_651 hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.aux_sym_9631
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma AuxNs2832.aux_sym_5742 {c q C e f : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : AuxNs5609 c q C) (I : ℕ) :
    ∀ (𝒜 : AuxNs6218) (nR N K aux_sym_4386 s B k' : ℕ) (x : ℝ), 𝒜.AuxNs149 → 𝒜.AuxNs327 hyp →
    k' = 𝒜.k + e * I → AuxNs5375 𝒜 C e I nR K aux_sym_4386 s B x →
    aux_sym_4958 𝒜 0 D nR N K aux_sym_4386 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : aux_sym_190 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      aux_sym_4958 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * aux_sym_4386) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K aux_sym_4386 s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K aux_sym_4386 s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.aux_sym_302 hc)
      (AuxNs2832.aux_decl_82 h hl hw hc ok hy sd H)
    have hN := AuxNs5375.aux_lem_29928 (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.aux_le_lem_78 _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (AuxNs5375.aux_lem_29928 hc _) hN le_rfl (AuxNs5375.aux_le_lem_519 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma AuxNs2832.aux_sym_9828 {c e f : ℕ} {l w : ℝ} (h : AuxNs2832 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, AuxNs4126 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, AuxNs5609 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K aux_sym_4386 s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := AuxNs2832.aux_sym_5742 h hl hw hc I 𝒜 nR N K aux_sym_4386 s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.aux_sym_266

end
end aux_sym_4249.AuxNs385.AuxNs429
