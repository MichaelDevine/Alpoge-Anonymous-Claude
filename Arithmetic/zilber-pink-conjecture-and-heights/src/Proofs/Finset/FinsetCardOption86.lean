module
public import Proofs.Finset.FinsetCardOption84
public import Proofs.ZMod.ZmodFinsetCard27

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
lemma Val.aux_lem_4484 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.auxDef_10705 lo k φ).AuxNs346 j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.aux_lem_9078 (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.auxDef_10705 lo k φ).AuxNs149 D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.aux_lem_1442 : V.Le (V.aux_sym_39 V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.aux_lem_13619 : V'.Le (V.aux_sym_39 V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.AuxNs346.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.AuxNs346 j ψ) (h' : V.Le V') : V'.AuxNs346 j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', h_step_48525, h2'⟩ := h' t
  exact ⟨t', e.trans e', h_step_48525 ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.AuxNs149.aux_sym_39 (h : V.AuxNs149 D lo hi) (h' : V'.AuxNs149 D lo hi) : (V.aux_sym_39 V').AuxNs149 D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.AuxNs149.mono (h : V.AuxNs149 D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.AuxNs149 D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma card_eq_lem_166 : card (@aux_sym_1505 V) = 6561 + card V.aux_sym_2849 * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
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

private lemma aux_le_lem_3930 (w : ℕ) : 1 ≤ aux_sym_6360 w := by
  unfold aux_sym_6360; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def AuxNs5457 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.AuxNs346 j φ₁ → V.AuxNs346 j φ₂ →
        @aux_sym_6308 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) ∧
          @aux_sym_7208 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma aux_le_lem_9141 {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma aux_le_lem_1039 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma aux_lem_4121 {aux_sym_5105 β K C C' n l D j : ℕ} {φ} (h : auxDef_6598 4 aux_sym_5105 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (aux_sym_5105 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.AuxNs346 j φ) :
    @aux_sym_6308 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) := by
  have h_step_8206 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (aux_le_lem_9141 hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := aux_le_lem_3930 (2 ^ l)
  refine aux_sym_6308.mono (aux_lem_861 hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (aux_sym_5105 * 2 ^ l * aux_sym_6360 (2 ^ l) + 2 ^ l) ≤ 1000 * (aux_sym_5105 + 1) * 2 ^ l * aux_sym_6360 (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * aux_sym_6360 (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := aux_le_lem_1039 (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show aux_sym_5105 * 2 ^ l * aux_sym_6360 (2 ^ l) ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma aux_lem_27056 {k d β ld aux_sym_10459 b K C C' n l D j : ℕ} {g : Fin d → zmodDef k} {φ}
    (h : auxDef_6332 g β ld aux_sym_10459 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < aux_sym_10459) (h1 : aux_sym_10459 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.AuxNs346 j φ) :
    @aux_sym_7208 V D j (auxDef_12428 K C C' l) l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (aux_le_lem_9141 hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine aux_sym_7208.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using aux_le_lem_1039 (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma aux_lem_10510 (h₁ : auxDef_7339) {k d β ld aux_sym_10648 b aux_sym_10459 : ℕ} {g : Fin d → zmodDef k} (h0 : 0 < aux_sym_10459)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → aux_sym_10459 * (C + b) ≤ C' → aux_sym_10648 * (C + C') ^ 3 ≤ n → ∃ φ, auxDef_6332 g β ld aux_sym_10459 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ AuxNs5457 (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨aux_sym_8639, h_step_8574, aux_sym_5105, h_step_47465, hq⟩ := aux_lem_9507 h₁ 4
  obtain ⟨K, hK1, hK2, h_step_2971, aux_sym_2065⟩ : ∃ K, 160 * (1 + h_step_8574) ≤ K ∧ 1000 * (aux_sym_5105 + 1) ≤ K ∧ aux_sym_10459 * (1 + b) ≤ K ∧ 16 + aux_sym_10459 ≤ K :=
    ⟨160 * (1 + h_step_8574) + 1000 * (aux_sym_5105 + 1) + aux_sym_10459 * (1 + b) + (16 + aux_sym_10459), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) h_step_2971
  refine ⟨K, aux_sym_8639 + aux_sym_10648, by omega, ?_⟩
  intro D l C C' n hC h_step_27643 hn hl h_step_21385 hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := aux_le_lem_1039 (c := 160) (K := K) (b := h_step_8574) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (aux_le_lem_1039 hC h_step_2971 |>.trans h_step_27643)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, aux_sym_10459 * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (aux_le_lem_9141 hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (aux_le_lem_9141 hC hb hD)), fun V j h1 h2 =>
      ⟨aux_lem_4121 hφ₁ hC hK1 hK2 hl h_step_21385 hD V h1, aux_lem_27056 hφ₂ hC h0 (by omega) hb hl h_step_21385 hD V h2⟩⟩
  have := Nat.mul_le_mul_right n aux_sym_2065
  nlinarith

private lemma card_le_lem_136 {aux_sym_5750 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : aux_sym_5750.AuxNs149 D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.AuxNs149 D 0 (i₀ + m) ∧ V.a = aux_sym_5750.a + A ∧ card V.aux_sym_2849 ≤ card aux_sym_5750.aux_sym_2849 + 2 * m ∧ aux_sym_5750.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.AuxNs346 j φ₁ ∧ V.AuxNs346 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.auxDef_10705 i₀ m φ₁).aux_sym_39 (Val.auxDef_10705 i₀ m φ₂)
  refine ⟨aux_sym_5750.aux_sym_39 (T.aux_sym_39 pad), ?_, ?_, ?_, Val.aux_lem_1442, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).aux_sym_39
      (((Val.aux_lem_9078 h₁ (Nat.zero_le _) le_rfl).aux_sym_39 (Val.aux_lem_9078 h₂ (Nat.zero_le _) le_rfl)).aux_sym_39 fun t => t.elim)
  · show aux_sym_5750.a + (a₁ + a₂ + (A - (a₁ + a₂))) = aux_sym_5750.a + A
    omega
  · show card (aux_sym_5750.aux_sym_2849 ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.aux_lem_4484 (k := m) h1 h2).mono (V' := T) Val.aux_lem_1442).mono (V' := T.aux_sym_39 pad)
      Val.aux_lem_1442).mono Val.aux_lem_13619
  · exact (((Val.aux_lem_4484 (k := m) h1 h2).mono (V' := T) Val.aux_lem_13619).mono (V' := T.aux_sym_39 pad)
      Val.aux_lem_1442).mono Val.aux_lem_13619

private lemma aux_lem_9206 {A : Type} [Fintype A] {aux_sym_1352 : ℕ} (h : card A < 2 ^ aux_sym_1352) :
    ∃ cd : A → Fin aux_sym_1352 → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := option_eq_zero_of_card_lem (K := Fin aux_sym_1352) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma aux_lem_19599 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : AuxNs5457 fl β ld K n₀) (hc : Core a e fl β ld) : AuxNs345 a e K n₀ := by
  intro aux_sym_5750 D₁ i₀ l I C C' n M γ aux_sym_1352 h_step_1174 hI hα hC h_step_27643 hn hl h_step_21385 hD hγ h_step_50173 hM aux_sym_8713
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC h_step_27643 hn hl h_step_21385 hD
  obtain ⟨V, h_step_18514, aux_sym_9141, h_step_33802, h_step_36575, h_step_3908⟩ := card_le_lem_136 (e * I) h_step_1174 ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := aux_le_lem_3930 (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * aux_sym_6360 (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, h_step_13652, h_step_25218, hbase, h_step_38133⟩ := hc aux_sym_5750 V D₁ i₀ l (K * 2 ^ l * aux_sym_6360 (2 ^ l)) I (auxDef_12428 K C C' l) hD0 h_step_36575 h_step_1174 hs hI hα
    fun j h1 h2 => hXR V j (h_step_3908 j h1 h2).1 (h_step_3908 j h1 h2).2
  obtain ⟨cd, h_step_55393, hc0⟩ := aux_lem_9206 (A := 𝓜.aux_sym_2821) (lt_of_le_of_lt h_step_13652 aux_sym_8713)
  let emb : ∀ k, 𝓜.aux_sym_6599 k ↪ Fin (aux_sym_5750.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := h_step_25218 k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, aux_sym_7342 emb cd (a * I + 1) M γ, h_step_18514, aux_sym_9141, h_step_33802, aux_eq_lem_5378 emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P aux_sym_8227 hy hPl hn₁ hT' hσ h_step_42762 hi₀ h_step_53365 hc' h_step_12484 h_step_36091 h_step_42641 f hf => ?_⟩
  · exact aux_le_lem_184 emb cd h_step_55393 (fun k x => ⟨(hbase k).aux_sym_9458 h_step_18514 (fun r => x r.1 r.2),
      (hbase k).aux_sym_2 h_step_18514 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact of_card_lem_64 emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := h_step_38133 T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ h_step_42762 hi₀ h_step_53365 (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * aux_sym_6360 (2 ^ l)) + K * 2 ^ l * aux_sym_6360 (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') h_step_12484 f hf
    exact aux_sym_8493 emb h_step_55393 hc0 hP rfl hγ h_step_50173 hM' aux_sym_8227 (by simpa [Fintype.card_prod] using h_step_36091) h_step_42641

theorem aux_sym_217 (h₁ : auxDef_7339) (h₂ : submoduleDef_26) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ AuxNs345 a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := aux_le_lem_8114 h₂
  obtain ⟨ν, k₀, h_step_20283⟩ := aux_sym_216 (aux_sym_5742 aux_sym_10026) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, h_step_38756, hβ, h_step_42921, aux_sym_10648, b, aux_sym_10459, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := h_step_20283 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using h_step_42921)
  obtain ⟨K, n₀, hK, hT⟩ := aux_lem_10510 h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, aux_lem_19599 hK hT hC⟩

end
end aux_sym_4249.AuxNs385
