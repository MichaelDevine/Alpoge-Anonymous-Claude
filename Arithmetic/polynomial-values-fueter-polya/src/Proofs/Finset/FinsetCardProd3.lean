module

public import Proofs.Finset.FinsetCardSumLe7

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
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma eq_of_card_lem_6 [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (aux_sym_5952 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, aux_sym_9419 (a · j k)) (ho : ∀ j k, aux_sym_9419 (o · j k)) :
    aux_sym_5976 (auxDef_9130 s b) fun x => aux_sym_294 (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := aux_lem_31902 J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, aux_sym_5976 (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      aux_sym_294 (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine aux_lem_18852 (card_eq_lem_169 (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => aux_sym_9419.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (card_lem_107 one).mono ?_ fun x => aux_eq_lem_4920 ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, auxDef_9130]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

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
  · simp only [auxDef_14262, auxDef_6304, auxDef_7379, aux_sym_1505.ev, Sum.elim_inr, Sum.elim_inl, h.aux_sym_3834]
    rw [Function.leftInverse_invFun hn c.1]

lemma aux_lem_15784 [Nonempty ι] (nm : V.aux_sym_2849 → N → F) (f : @aux_sym_1505 V) (arg : @aux_sym_6599 V → ι) (k) :
    aux_sym_9419 fun x : ι → F => auxDef_7379 nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact aux_sym_9419.const _
  · rcases k with k | k
    exacts [aux_sym_9419.const _, (aux_sym_9419.aux_sym_353 _).map (c.2.2 k)]

lemma aux_lem_16302 (h : W.AuxNs1591 V dec enc) (f : @aux_sym_1505 V) (arg : @aux_sym_6599 V → ι) (o : K → ι) :
    @aux_sym_5976 W ι 10 fun x => auxDef_14262 dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (aux_sym_5976.val (aux_sym_9419.aux_sym_353 (arg (.inl 0))) (aux_sym_9419.aux_sym_353 (arg (.inl 1))) (aux_sym_9419.aux_sym_353 (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [auxDef_14262, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact aux_lem_18076 _ 1 _ _ ((aux_sym_9419.aux_sym_353 (arg (.inl 0))).map c.2.1) (aux_sym_5976.aux_sym_10417 (h.aux_sym_10975 c.1) fun k => aux_sym_9419.aux_sym_353 (o k))

lemma prod_of_card_lem [Fintype K] [Fintype N] [Nonempty V.aux_sym_2849] (h : W.AuxNs1591 V dec enc) {nm : V.aux_sym_2849 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @aux_sym_6599 V → ι) (rel : C → @aux_sym_1505 V) :
    @aux_sym_5976 W ι (s * (b + 12) + auxDef_9130 s b) fun x => ∏ c, @aux_sym_1505.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact aux_lem_33111 aux_lem_2250 fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have aux_sym_5799 := @eq_of_card_lem_6 (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => auxDef_7379 nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (auxDef_6304 nm enc)
    (fun c => aux_lem_15784 (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => aux_sym_9419.aux_sym_353 _
  have read := card_prod_lem_3 fun c => aux_lem_16302 (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (card_sum_lem_7 (aux_sym_5799.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + auxDef_9130 s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => auxDef_6304 nm enc (auxDef_7379 nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have h_step_34689 : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        auxDef_6304 nm enc (auxDef_7379 nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [h_step_34689]
    rw [sum_eq_lem_921 code fun u => ∏ c, auxDef_14262 dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => aux_eq_lem_9909 h hn _ _

lemma of_card_lem_32 [Fintype K] [Fintype N] [Nonempty V.aux_sym_2849] (h : W.AuxNs1591 V dec enc) {nm : V.aux_sym_2849 → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (zmodDef T → ι → F) → aux_sym_7418}
    (H : @AuxNs5964 V _ _ s Θ) : @AuxNs5964 W _ _ (s * (b + 13) + auxDef_9130 s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine aux_lem_11290 (sum_lem_71 (aux_lem_20457 (prod_of_card_lem h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma aux_lem_24768 [Nonempty V.aux_sym_2849] (h : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.aux_sym_2849 → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.aux_sym_2849 := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.aux_sym_2849 ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.aux_sym_2849) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem aux_sym_4497.of_card_lem_15 [Fintype K] (h : W.AuxNs1591 V dec enc) (h1 : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (H : @aux_sym_4497 V _ _ _ s α Φ) :
    @aux_sym_4497 W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + auxDef_9130 s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [auxDef_9130]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.aux_sym_2849 with hE | _
  · refine aux_lem_11290 (AuxNs5964.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (auxDef_9130 s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := aux_lem_24768 h1
    exact aux_lem_11290 (of_card_lem_32 h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def aux_sym_8868 (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (aux_sym_7789 b (p.2 + D).toNat))

lemma aux_eq_zero_lem_1942 {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if aux_sym_8868 b D p 0 = 0 then 0 else if aux_sym_8868 b D p 1 = 0 then 1 else -1 : SignType),
      (aux_sym_8261 (fun k : Fin b => aux_sym_8868 b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : aux_sym_8868 b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [aux_sym_8868]
  · simp only [aux_sym_8868, Fin.cons_succ]
    rw [aux_sym_845 (by simp only at hh; omega)]
    simp only at hh; omega

end
end aux_sym_4249.AuxNs385
