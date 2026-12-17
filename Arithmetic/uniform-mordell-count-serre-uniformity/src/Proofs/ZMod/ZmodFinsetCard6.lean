module

public import Proofs.Finset.FinsetCard
public import Proofs.Matrix.MatrixZmodFinset
public import Proofs.Finset.FinsetCardSum37

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {J AuxStruct224 Kg : Type} [Fintype J]

def auxDef_11019 (d : J → Bool ⊕ AuxStruct224 → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def auxDef_8957 (d : J → Bool ⊕ AuxStruct224 → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def auxDef_10472 (w : ℕ) (d : J → Bool ⊕ AuxStruct224 → F) (z : J × Bool) : AuxStruct224 ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then aux_sym_7789 w (cond z.2 1 0) i else aux_sym_7789 w (aux_sym_9982 z.1 + 2) i

lemma of_card_lem_33 {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ AuxStruct224 → F} {π : J → J} (h : AuxNs262 d π) :
    aux_sym_5046 (auxDef_10472 w d) (auxDef_8957 d) (auxDef_11019 d π) := by
  have aux_sym_6371 : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => aux_sym_7789 w a i) = (fun i => aux_sym_7789 w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← aux_sym_845 (ha.trans_le hw), show aux_sym_7789 w a = aux_sym_7789 w b from e, aux_sym_845 (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := card_lt_lem_19 i; have := card_lt_lem_19 j; have := small a; have := small b
  simp only [auxDef_10472, auxDef_8957, auxDef_11019, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [aux_sym_6371 _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [auxDef_73, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, aux_injective_lem_331.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma aux_lem_17369 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, aux_sym_8261 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    aux_sym_5046 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, aux_eq_lem_16202, aux_eq_lem_16202, ← aux_injective_lem_145.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma aux_sym_4168 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨aux_sym_7167, aux_sym_4350⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j aux_sym_7167).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j aux_sym_4350, hs, (hA j aux_sym_7167).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype AuxStruct224] [Fintype Kg]

def aux_sym_110 (c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype AuxStruct224] in
lemma aux_iff_lem_842 (c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) (i j : J) : aux_sym_8261 (aux_sym_110 c i) = aux_sym_8261 (aux_sym_110 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [aux_injective_lem_145.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [aux_sym_110]

def cardDef_90 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + aux_sym_9982 z.1
lemma aux_injective_lem_303 : (cardDef_90 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := card_lt_lem_19 i; have := card_lt_lem_19 j
  cases a <;> cases b <;> simp only [cardDef_90, cond] at h
  exacts [by rw [aux_injective_lem_331 (show aux_sym_9982 i = aux_sym_9982 j by omega)], by omega, by omega, by rw [aux_injective_lem_331 (show aux_sym_9982 i = aux_sym_9982 j by omega)]]
lemma card_lt_lem_14 (z : J × Bool) : cardDef_90 z < 2 * card J := by
  have := card_lt_lem_19 z.1
  unfold cardDef_90
  cases z.2 <;> simp only [cond] <;> omega

lemma aux_sym_7415 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma card_eq_lem_168 {σ : ℕ} (aux_sym_5952 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) x / 2 =
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) y / 2 ∧
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) x % 2 ≠
      aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 c z.1) * 2 ^ (σ + 2) + cardDef_90 z) y % 2 ↔ y = ν c x) :
    AuxStruct26 (fun x : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J → F => AuxNs262 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      aux_sym_389 (auxDef_11019 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, aux_lem_2250, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (aux_sym_7415 aux_sym_5952).1
  have hd : ∀ z : J × Bool, cardDef_90 z < 2 ^ (σ + 2) := fun z => (card_lt_lem_14 z).trans (aux_sym_7415 aux_sym_5952).1
  have f1 : auxDef_9346 _ fun x => aux_sym_294 (∀ z, u x z (.inl false) = auxDef_8957 (d x) z) := card_lem_107 fun z =>
    aux_sym_8141 (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.aux_sym_353 _) (.aux_sym_353 _) (.aux_sym_353 _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := card_eq_lem_122 hX aux_injective_lem_303 hd (k := fun x z => aux_sym_110 (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .aux_sym_353 _) fun _ _ => .aux_sym_353 _
  have aux_sym_2616 := card_eq_lem_28 hX (T := fun x => auxDef_10472 (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.aux_sym_353 _, aux_sym_9419.map (Φ := (d · z.1 (.inl true))) (.aux_sym_353 _) fun a => if a = 1 then _ else _])
    (fun _ _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _)
    (fun x => auxDef_11019 (d x) (π (c x))) fun x => ν (c x)
  have aux_sym_9157 : auxDef_9346 _ fun x : ι → F => aux_sym_294 (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    card_lem_107 fun j => aux_sym_8141 (.aux_sym_353 _) (.aux_sym_353 _) (.aux_sym_353 _) fun o a r => o = a + r
  refine (AuxStruct26.elim ((AuxStruct26.aux_decl_157 (aux_lem_26413 f1 f2) fun _ _ => .rfl).aux_decl_400 ((aux_sym_2616.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).aux_decl_400 (AuxStruct26.aux_decl_157 aux_sym_9157 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (aux_sym_389 (auxDef_11019 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (auxDef_8957 (fun j k => x (.inl (j, .inl k))) t.1))
      (aux_sym_7789 (σ + 2) (aux_sym_233 (fun z => aux_sym_8261 (aux_sym_110 (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + cardDef_90 z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact of_card_lem_33 (aux_sym_7415 aux_sym_5952).2 h.1
  · exact aux_lem_17369 h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card AuxStruct224 = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (aux_sym_4108 (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => aux_sym_845 ((aux_le_lem_6615 _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma aux_decl_82 {σ : ℕ} (aux_sym_5952 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F) → J → F,
    aux_sym_6047 (10 ^ 8 * card J * (card AuxStruct224 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, aux_sym_1152 (fun j k => c (j, .inl k)) →
      (∀ i j, auxDef_73 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, aux_lem_33111 aux_lem_2250 fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_decl_130 fun j k => c (j, .inl k)
  choose ν aux_sym_5277 h_step_53381 h_step_55506 using fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_lem_12883 (fun j => aux_sym_8261 (aux_sym_110 c j)) aux_injective_lem_303
    (W := 2 ^ (σ + 2)) (fun z => (card_lt_lem_14 z).trans (aux_sym_7415 aux_sym_5952).1) fun i j => by
      have := card_lt_lem_19 i
      simp only [cardDef_90, cond]; omega
  have aux_sym_10892 : auxDef_9346 _ fun c : J × ((Bool ⊕ AuxStruct224) ⊕ Kg) → F => aux_sym_294 (aux_sym_1152 fun j k => c (j, .inl k)) :=
    aux_lem_33111 (aux_lem_20789 (of_card_lem_8 (Kv := Empty) le_rfl aux_sym_5952 le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [aux_sym_7730]
  have aux_sym_10171 := AuxStruct26.aux_sym_134 (g := fun c j => aux_sym_389 (auxDef_11019 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) aux_sym_10892 ((card_eq_lem_168 aux_sym_5952 π ν aux_sym_5277).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, aux_lem_17531 aux_sym_10171 ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card AuxStruct224 = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := of_card_lem_33 (aux_sym_7415 aux_sym_5952).2 (hπ c hc)
  have aux_sym_1112 := aux_lem_17369 (w := σ + 1) (fun z => aux_sym_845 ((aux_le_lem_6615 _ z).trans_lt
    (by simpa [mul_comm] using (aux_sym_7415 aux_sym_5952).1))) (aux_sym_5277 c)
  have fl := aux_eq_lem_14287 m1.aux_sym_2919 m1.aux_sym_82 aux_sym_1112.aux_sym_2919 aux_sym_1112.aux_sym_82
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [auxDef_11019, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine aux_sym_4168 (v := v - ρ) (Function.Involutive.injective aux_sym_1112.aux_sym_2919) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (aux_iff_lem_842 c _ _).1 (h_step_53381 c (j, false))
      simpa only [this.1, this.2] using h
    · refine h_step_55506 c i j ((aux_iff_lem_842 c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end aux_sym_4249.AuxNs385.AuxNs135
