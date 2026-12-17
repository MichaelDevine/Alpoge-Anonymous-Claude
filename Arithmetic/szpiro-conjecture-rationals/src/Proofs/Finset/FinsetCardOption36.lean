module

public import Proofs.Finset.FinsetCardOption34
public import Proofs.ZMod.ZmodFinsetCard7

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

open AuxNs429

@[reducible] def Val.auxDef_10705 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.aux_sym_39 (V V' : Val) : Val := ⟨V.a + V'.a, V.aux_sym_2849 ⊕ V'.aux_sym_2849, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.aux_lem_4484 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.auxDef_10705 lo k φ).AuxNs346 j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.aux_lem_9078 (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.auxDef_10705 lo k φ).AuxNs149 D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.aux_lem_1442 : V.Le (V.aux_sym_39 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.aux_lem_13619 : V'.Le (V.aux_sym_39 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.AuxNs346.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.AuxNs346 j ψ) (h' : V.Le V') : V'.AuxNs346 j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.AuxNs149.aux_sym_39 (h : V.AuxNs149 D lo hi) (h' : V'.AuxNs149 D lo hi) : (V.aux_sym_39 V').AuxNs149 D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.AuxNs149.mono (h : V.AuxNs149 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.AuxNs149 D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_eq_lem_166 : card (@aux_sym_1505 V) = 6561 + card V.aux_sym_2849 * (4 * 4 ^ V.a) := by
  have aux_sym_10701 : card SignType = 3 := rfl
  simp [aux_sym_10701]
end

def auxDef_12428 (K C C' l : ℕ) : AuxNs841 := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * aux_sym_6360 (2 ^ l)⟩

def AuxNs345 (a e K n₀ : ℕ) : Prop := ∀ (aux_sym_5750 : Val) (D₁ i₀ l I C C' n M γ aux_sym_1352 : ℕ), aux_sym_5750.AuxNs149 D₁ 0 i₀ → 1 ≤ I →
  aux_sym_5750.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@aux_sym_1505 aux_sym_5750) + a * I < 2 ^ aux_sym_1352 →
  ∃ (V : Val) (E : (aux_sym_567 (a * I + 1) M γ aux_sym_1352 l (aux_sym_5750.a + a + 1) ⊕ auxDef_3888 (a * I + 1) M × zmodDef l → F) → aux_sym_7418),
    V.AuxNs149 D₁ 0 (i₀ + e * I) ∧ V.a = aux_sym_5750.a + K * n ∧ card V.aux_sym_2849 ≤ card aux_sym_5750.aux_sym_2849 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, aux_sym_2804 D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((aux_sym_5750.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * aux_sym_6360 (2 ^ l)))) ∧
      AuxNs6840 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@aux_sym_1505 aux_sym_5750) + a * I + aux_sym_1352 ≤ q → aux_sym_5750.a + a + 1000 ≤ q → l ≤ q →
      @aux_sym_5976 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * aux_sym_6360 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : zmodDef T' × zmodDef l ≃+ zmodDef T) (Pl : Type) [Fintype Pl] (P : AuxStruct66) (aux_sym_8227 : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ T' → (aux_sym_5750.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.aux_sym_2504.D → P.i₀ = i₀ → P.aux_sym_2504.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * aux_sym_6360 (2 ^ l)) + 3) + P.aux_sym_2504.s ≤ P.h →
      (auxDef_12428 K C C' l).AuxNs1035 P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ aux_sym_8227 false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ aux_sym_8227 true * 2 ^ M →
      ∀ f : (zmodDef T → Pl → F) → aux_sym_7418, @AuxNs5964 aux_sym_5750 _ _ y f →
        AuxNs55 P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + aux_sym_1352 + (aux_sym_5750.a + a + 1) * (l + (a * I + 1))) (2 ^ M) aux_sym_8227 E
          fun x : Pl × zmodDef T' → aux_sym_7815 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma aux_le_lem_3930 (w : ℕ) : 1 ≤ aux_sym_6360 w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def AuxNs5457 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.AuxNs346 j φ₁ → V.AuxNs346 j φ₂ →
        @aux_sym_6308 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) ∧
          @aux_sym_7208 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma aux_le_lem_9141 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma aux_le_lem_1039 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma aux_lem_4121 {aux_sym_5105 β K C C' n l D j : ℕ} {φ} (h : auxDef_6598 4 aux_sym_5105 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (aux_sym_5105 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.AuxNs346 j φ) :
    @aux_sym_6308 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) := by
  have aux_sym_1413 := h.2 V D j (2 ^ l) 4 hV (aux_le_lem_9141 hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * aux_sym_6360 (2 ^ l) := Nat.le_mul_of_pos_right _ (aux_le_lem_3930 _)
  refine (aux_lem_861 aux_sym_1413).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (aux_sym_5105 * 2 ^ l * aux_sym_6360 (2 ^ l) + 2 ^ l) ≤ 1000 * (aux_sym_5105 * 2 ^ l * aux_sym_6360 (2 ^ l) + 2 ^ l * aux_sym_6360 (2 ^ l)) := by omega
      _ = 1000 * (aux_sym_5105 + 1) * 2 ^ l * aux_sym_6360 (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (aux_le_lem_1039 hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma aux_lem_27056 {k d β ld aux_sym_10459 b K C C' n l D j : ℕ} {g : Fin d → zmodDef k} {φ}
    (h : auxDef_6332 g β ld aux_sym_10459 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < aux_sym_10459) (h1 : aux_sym_10459 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.AuxNs346 j φ) :
    @aux_sym_7208 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : aux_sym_10459 * 2 ^ l * aux_sym_6360 (2 ^ l) ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (aux_le_lem_9141 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using aux_le_lem_1039 (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma aux_lem_10510 (h₁ : auxDef_7339) {k d β ld aux_sym_10648 b aux_sym_10459 : ℕ} {g : Fin d → zmodDef k} (h0 : 0 < aux_sym_10459)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → aux_sym_10459 * (C + b) ≤ C' → aux_sym_10648 * (C + C') ^ 3 ≤ n → ∃ φ, auxDef_6332 g β ld aux_sym_10459 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ AuxNs5457 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨aux_sym_8639, h_step_8574, aux_sym_5105, -, hq⟩ := aux_lem_9507 h₁ 4
  have hb : 1 + b ≤ aux_sym_10459 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ : ∃ K, 160 * (1 + h_step_8574) ≤ K ∧ 1000 * (aux_sym_5105 + 1) ≤ K ∧ aux_sym_10459 * (1 + b) ≤ K ∧ 16 + aux_sym_10459 ≤ K :=
    ⟨160 * (1 + h_step_8574) + 1000 * (aux_sym_5105 + 1) + aux_sym_10459 * (1 + b) + (16 + aux_sym_10459), by omega, by omega, by omega, by omega⟩
  refine ⟨K, aux_sym_8639 + aux_sym_10648, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((aux_le_lem_1039 hC aux_sym_5336).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((aux_le_lem_1039 hC aux_sym_3657).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (aux_le_lem_9141 hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (aux_le_lem_9141 hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨aux_lem_4121 q hC aux_sym_5336 aux_sym_5555 hl hK hD V v₁, aux_lem_27056 r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + aux_sym_10459 * n ≤ (16 + aux_sym_10459) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ aux_sym_9236

private lemma card_le_lem_136 {aux_sym_5750 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : aux_sym_5750.AuxNs149 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.AuxNs149 D 0 (i₀ + m) ∧ V.a = aux_sym_5750.a + A ∧ card V.aux_sym_2849 ≤ card aux_sym_5750.aux_sym_2849 + 2 * m ∧ aux_sym_5750.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.AuxNs346 j φ₁ ∧ V.AuxNs346 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.auxDef_10705 i₀ m φ₁).aux_sym_39 (Val.auxDef_10705 i₀ m φ₂)).aux_sym_39 pad
  refine ⟨aux_sym_5750.aux_sym_39 new, ?_, ?_, ?_, Val.aux_lem_1442, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).aux_sym_39
      (((Val.aux_lem_9078 h₁ zero_le le_rfl).aux_sym_39 (Val.aux_lem_9078 h₂ zero_le le_rfl)).aux_sym_39 fun t => t.elim)
  · show aux_sym_5750.a + (a₁ + a₂ + (A - (a₁ + a₂))) = aux_sym_5750.a + A
    omega
  · show card (aux_sym_5750.aux_sym_2849 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.aux_lem_4484 l r).mono Val.aux_lem_1442).mono Val.aux_lem_1442).mono Val.aux_lem_13619
  · exact (((Val.aux_lem_4484 l r).mono Val.aux_lem_13619).mono Val.aux_lem_1442).mono Val.aux_lem_13619

private lemma aux_lem_9206 {A : Type} [Fintype A] {aux_sym_1352 : ℕ} (h : card A < 2 ^ aux_sym_1352) :
    ∃ cd : A → Fin aux_sym_1352 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := option_eq_zero_of_card_lem (A := A) (K := Fin aux_sym_1352) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma aux_lem_19599 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : AuxNs5457 fl β ld K n₀) (hc : Core a e fl β ld) : AuxNs345 a e K n₀ := by
  intro aux_sym_5750 D i₀ l I C C' n M γ aux_sym_1352 hV hI hα hC hC' hn hl h_step_21385 hD hγ hγ' hM aux_sym_8713
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, h_step_23546⟩ := hT D l C C' n hC hC' hn hl h_step_21385 hD
  obtain ⟨V, ok, arity, aux_sym_3100, le, aux_sym_10975⟩ := card_le_lem_136 (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have aux_sym_1531 : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (aux_le_lem_3930 _))
  obtain ⟨𝓜, kinds, args, h_step_16291, aux_sym_5798⟩ := hc aux_sym_5750 V D i₀ l _ I (auxDef_12428 K C C' l) aux_sym_1531 le hV hs hI hα
    fun j l r => h_step_23546 V j (aux_sym_10975 j l r).1 (aux_sym_10975 j l r).2
  obtain ⟨cd, inj, nz⟩ := aux_lem_9206 (kinds.trans_lt aux_sym_8713)
  have em : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (aux_sym_5750.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, aux_sym_7342 em cd (a * I + 1) M γ, ok, arity, aux_sym_3100, aux_eq_lem_5378 em cd nz, aux_le_lem_184 em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => of_card_lem_64 em cd h_step_16291 hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨aux_sym_5976.aux_sym_9458 (h_step_16291 k) ok fun p => x p.1 p.2, aux_sym_5976.aux_sym_2 (h_step_16291 k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P aux_sym_8227 aux_sym_2778 hPl hn₁ hT' hσ h_step_42762 hi flat aux_sym_7415 aux_sym_1605 h_step_44869 aux_sym_3514 f hf
  refine aux_sym_8493 em inj nz (aux_sym_5798 T' T y n₁ σ₁ ε Pl P aux_sym_2778 hPl hn₁ hT' hσ h_step_42762 hi flat (le_trans ?_ aux_sym_7415) aux_sym_1605 f hf)
    rfl hγ hγ' hM aux_sym_8227 (by simpa using h_step_44869) aux_sym_3514
  have : 2 ^ l + 2 * (K * 2 ^ l * aux_sym_6360 (2 ^ l)) + (auxDef_12428 K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * aux_sym_6360 (2 ^ l)) + 3 := by
    simp only [auxDef_12428]; omega
  gcongr

theorem aux_sym_217 (h₁ : auxDef_7339) (h₂ : submoduleDef_26) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ AuxNs345 a e K n₀ := by
  obtain ⟨K₀, aux_sym_6913⟩ := aux_le_lem_8114 h₂
  obtain ⟨ν, k₀, h_step_34866⟩ := aux_sym_216 (aux_sym_5742 aux_sym_10026) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, h_step_31829, h_step_42921, aux_sym_10648, b, aux_sym_10459, h_step_35995, hr⟩ := aux_sym_6913 ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := h_step_34866 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) h_step_31829 (by simpa using h_step_42921)
  obtain ⟨K, n₀, K1, hT⟩ := aux_lem_10510 h₁ h_step_35995 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, aux_lem_19599 K1 hT hc⟩

end
end aux_sym_4249.AuxNs385
