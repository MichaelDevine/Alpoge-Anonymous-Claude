module
public import Proofs.ZMod.ZmodFinsetCardLe13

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
variable {ι : Type} {s b T : ℕ}

def auxDef_9130 (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma aux_lem_31902 (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma eq_of_card_lem_6 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (aux_sym_5952 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, aux_sym_9419 (a · j k)) (ho : ∀ j k, aux_sym_9419 (o · j k)) :
    aux_sym_5976 (auxDef_9130 s b) fun x => aux_sym_294 (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := aux_lem_31902 J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, aux_sym_5976 (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => aux_sym_294 (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine aux_lem_18852 (card_eq_lem_169 hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine aux_sym_5976.mono (card_lem_107 hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = auxDef_9130 s b := by unfold auxDef_9130; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

structure Val.AuxNs1591 (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  aux_sym_10975 : ∀ t, W.AuxNs346 (V.var t) dec
  aux_sym_3834 : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def auxDef_7379 (nm : V.aux_sym_2849 → N → F) (f : @aux_sym_1505 V) (v : @aux_sym_6599 V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def auxDef_6304 [Nonempty V.aux_sym_2849] (nm : V.aux_sym_2849 → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def auxDef_14262 (dec : (K → F) → SignType × ℤ) (f : @aux_sym_1505 V) (v : @aux_sym_6599 V → F) (o : K → F) : aux_sym_7418 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma aux_eq_lem_9909 [Nonempty V.aux_sym_2849] (h : W.AuxNs1591 V dec enc) {nm : V.aux_sym_2849 → N → F} (hn : nm.Injective)
    (f : @aux_sym_1505 V) (v : @aux_sym_6599 V → F) : auxDef_14262 dec f v (auxDef_6304 nm enc (auxDef_7379 nm f v)) = @aux_sym_1505.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [auxDef_14262, auxDef_6304, auxDef_7379, aux_sym_1505.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.aux_sym_3834]

lemma aux_lem_15784 [Nonempty ι] (nm : V.aux_sym_2849 → N → F) (f : @aux_sym_1505 V) (arg : @aux_sym_6599 V → ι) (k) :
    aux_sym_9419 fun x : ι → F => auxDef_7379 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma aux_lem_16302 (h : W.AuxNs1591 V dec enc) (f : @aux_sym_1505 V) (arg : @aux_sym_6599 V → ι) (o : K → ι) :
    @aux_sym_5976 W ι 10 fun x => auxDef_14262 dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, aux_sym_9419 fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine aux_lem_18852 (aux_lem_33111 (aux_sym_5976.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : aux_sym_7418)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [auxDef_14262, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact aux_lem_18076 ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (aux_sym_5976.aux_sym_10417 (h.aux_sym_10975 c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma prod_of_card_lem [Fintype K] [Fintype N] [Nonempty V.aux_sym_2849] (h : W.AuxNs1591 V dec enc) {nm : V.aux_sym_2849 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @aux_sym_6599 V → ι) (rel : C → @aux_sym_1505 V) :
    @aux_sym_5976 W ι (s * (b + 12) + auxDef_9130 s b) fun x => ∏ c, @aux_sym_1505.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with aux_sym_9176 | ⟨⟨c0⟩⟩
  · exact aux_lem_33111 aux_lem_2250 fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := eq_of_card_lem_6 (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => auxDef_7379 nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (auxDef_6304 nm enc) (fun c k => aux_lem_15784 nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := card_sum_lem_7 (B := C × K) (aux_sym_5976.aux_sym_5300 (J := Option C) (s := fun j => Option.elim j (auxDef_9130 s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (aux_sym_294 (∀ c, (fun k => y (.inr (c, k))) =
        auxDef_6304 nm enc fun k => auxDef_7379 nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => auxDef_14262 dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact aux_lem_16302 h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine aux_sym_5976.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let aux_sym_3129 : C × K → F := fun p => auxDef_6304 nm enc (auxDef_7379 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, aux_sym_294 (y = aux_sym_3129) *
          ∏ c, auxDef_14262 dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply aux_eq_lem_4920; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [sum_eq_lem_921]; exact Finset.prod_congr rfl fun c _ => aux_eq_lem_9909 h hn _ _

lemma of_card_lem_32 [Fintype K] [Fintype N] [Nonempty V.aux_sym_2849] (h : W.AuxNs1591 V dec enc) {nm : V.aux_sym_2849 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (zmodDef T → ι → F) → aux_sym_7418}
    (H : @AuxNs5964 V _ _ s Θ) : @AuxNs5964 W _ _ (s * (b + 13) + auxDef_9130 s b) Θ := by
  let _ : Val := W
  obtain ⟨A, aux_sym_10149, _, _, arg, rel, hA, h_step_9951, hΘ⟩ := H
  exact aux_lem_11290 (sum_lem_71 (B := A) (aux_lem_20457 (prod_of_card_lem h hn h1 h2 h_step_9951 arg rel))) (by nlinarith) hΘ

lemma aux_lem_24768 [Nonempty V.aux_sym_2849] (h : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.aux_sym_2849 → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.aux_sym_2849 ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem aux_sym_4497.of_card_lem_15 [Fintype K] (h : W.AuxNs1591 V dec enc) (h1 : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (H : @aux_sym_4497 V _ _ _ s α Φ) :
    @aux_sym_4497 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.aux_sym_2849 with hT | hT
  · refine aux_lem_11290 (AuxNs5964.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := aux_lem_24768 h1
  refine aux_lem_11290 (of_card_lem_32 h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + auxDef_9130 s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + auxDef_9130 s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold auxDef_9130; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def aux_sym_8868 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (aux_sym_7789 b (p.2 + D).toNat))

lemma aux_eq_zero_lem_1942 {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if aux_sym_8868 b D p 0 = 0 then 0 else if aux_sym_8868 b D p 1 = 0 then 1 else -1 : SignType),
      (aux_sym_8261 (fun k : Fin b => aux_sym_8868 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => aux_sym_8868 b D (σ, h) k.succ.succ) = aux_sym_7789 b (h + D).toNat := by
    funext k; simp [aux_sym_8868]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, aux_sym_845 hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [aux_sym_8868]
  · simp only; omega

end
end aux_sym_4249.AuxNs385
