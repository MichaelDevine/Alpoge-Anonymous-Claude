module

public import Proofs.Finset.FinsetCardOption14

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure AuxNs3363 where
  W : Type
  [aux_sym_7635 : Fintype W] [aux_sym_4725 : Zero W]
  aux_sym_6738 : ℕ → ∀ Λ : Type, ((Λ → W) → aux_sym_7418) → Prop
  aux_sym_9758 : ∀ {i Λ Λ' f}, aux_sym_6738 i Λ f → ∀ r : Λ → Option Λ', aux_sym_6738 i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), aux_sym_6738 i Λ fun a => aux_sym_294 (a j = a k)
  aux_sym_2745 : ∀ {i Λ} (c : aux_sym_7418), c = 0 ∨ c = 1 → aux_sym_6738 i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → aux_sym_6738 i Λ f → aux_sym_6738 i' Λ f
  D : ℕ
  aux_sym_1403 : ℕ
  lw : ℕ
  aux_sym_2 : ∀ {i Λ f}, aux_sym_6738 i Λ f → ∀ a, AuxNs6840 0 i (f a)
  aux_sym_2804 : ∀ {i Λ f}, aux_sym_6738 i Λ f → ∀ a, aux_sym_2804 D (f a) ≤ 2 ^ aux_sym_1403
  card : card W ≤ 2 ^ lw
attribute [instance] AuxNs3363.aux_sym_7635 AuxNs3363.aux_sym_4725
abbrev AuxNs3363.at (𝓕 : AuxNs3363) (i : ℕ) : AuxNs4427 := ⟨𝓕.W, 𝓕.aux_sym_6738 i, 𝓕.aux_sym_9758, 𝓕.eq, 𝓕.aux_sym_2745⟩

structure AuxNs6218 where
  𝓕 : AuxNs3363
  aux_sym_5128 : Type
  [fin : Fintype aux_sym_5128]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : aux_sym_190 (Fin z) z
  P : AuxStruct66
  p : AuxNs841
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (aux_sym_5128 → 𝓕.W) → aux_sym_7418
attribute [instance] AuxNs6218.hz AuxNs6218.fin
abbrev AuxNs6218.auxDef_573 (𝒜 : AuxNs6218) : AuxNs4427 := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev AuxNs6218.W (𝒜 : AuxNs6218) := 𝒜.𝓕.W
abbrev AuxNs6218.aux_sym_6738 (𝒜 : AuxNs6218) := 𝒜.𝓕.aux_sym_6738 (𝒜.P.i₀ + 𝒜.k)
abbrev AuxNs6218.up (𝒜 : AuxNs6218) (c : ℕ) : AuxNs6218 := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev AuxNs6218.next (𝒜 : AuxNs6218) (e : ℕ) : AuxNs6218 := { 𝒜 with k := 𝒜.k + e }
def AuxNs6218.AuxNs149 (𝒜 : AuxNs6218) : Prop := 𝒜.𝓕.D = 𝒜.P.aux_sym_2504.D ∧ 𝒜.P.aux_sym_2504.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.aux_sym_1403 + 𝒜.p.m + 3) + 𝒜.P.aux_sym_2504.s ≤ 𝒜.P.h ∧ 𝒜.p.AuxNs1035 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def aux_sym_8606 {R : Type} [Fintype R] (σ₁ : ℕ) (aux_sym_5829 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, aux_sym_4293 aux_sym_5829 κ j ≤ σ₁

variable {𝒜 : AuxNs6218} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def AuxStruct23 (𝒜 : AuxNs6218) (c N : ℕ) (AuxStruct77 : (R → F) → Prop) (V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418)
    (aux_sym_6097 : (R → F) → (X → Λ → 𝒜.W) → aux_sym_7418) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.aux_sym_5128))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → aux_sym_7418), card Λ ≤ 𝒜.Γ.aux_decl_53 c ∧ card C ≤ 𝒜.Γ.aux_decl_53 c ∧
    (∀ v i, AuxNs4571 𝒜.Γ c (st v i)) ∧ (∀ v j, AuxNs4571 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.aux_sym_6738 _ (op v j κ)) ∧
    (∀ κ, AuxStruct77 κ → ∑ v, (aux_sym_5 (st v · κ ≠ none) + aux_sym_5 (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * aux_sym_6097 κ a

variable {aux_sym_6097 : (R → F) → (X → Λ → 𝒜.W) → aux_sym_7418} {AuxStruct77 : (R → F) → Prop} {V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418}
lemma AuxStruct23.mono (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) (hc : c ≤ c') (hN : N ≤ N') : AuxStruct23 𝒜 c' N' AuxStruct77 V aux_sym_6097 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (aux_le_lem_9505 hc), h2.trans (aux_le_lem_9505 hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (aux_sym_10106 κ hκ).trans hN, h7⟩
lemma AuxStruct23.up (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) : AuxStruct23 (𝒜.up c) 0 N AuxStruct77 V aux_sym_6097 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]), h2.trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma AuxStruct23.congr (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) {h_step_3033} (e : ∀ ω a, h_step_3033 ω a = aux_sym_6097 ω a) : AuxStruct23 𝒜 c N AuxStruct77 V h_step_3033 := by
  rwa [funext₂ e]
lemma le_of_option_lem_12 (aux_sym_5829 : R → Option (ℕ × Bool)) (aux_sym_10838 : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    aux_sym_4293 aux_sym_5829 (fun r => ω (.inl r)) j ≤ aux_sym_4293 (Sum.elim aux_sym_5829 aux_sym_10838) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma aux_sym_8606.aux_lem_60 {σ₁ : ℕ} {aux_sym_5829 : R → Option (ℕ × Bool)} {aux_sym_10838 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : aux_sym_8606 σ₁ (Sum.elim aux_sym_5829 aux_sym_10838) ω) : aux_sym_8606 σ₁ aux_sym_5829 fun r => ω (.inl r) :=
  fun j => (le_of_option_lem_12 aux_sym_5829 aux_sym_10838 ω j).trans (h j)
lemma aux_sym_8606.aux_sym_256 (σ₁ : ℕ) (aux_sym_5829 : R → Option (ℕ × Bool)) : aux_sym_8606 σ₁ aux_sym_5829 0 := fun j => by simp [aux_sym_4293]

private lemma card_prod_le_lem_2 {𝓕 : AuxNs3363} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → aux_sym_7418) (h : ∀ v j, 𝓕.aux_sym_6738 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    aux_sym_2804 𝓕.D ((∏ v, aux_sym_294 (t v) * ∏ j, op v j (a v)) * aux_sym_294 q) ≤ 2 ^ (card X * card C * 𝓕.aux_sym_1403) := by
  have node : ∀ v, aux_sym_2804 𝓕.D (aux_sym_294 (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.aux_sym_1403) := fun v =>
    calc _ ≤ aux_sym_2804 𝓕.D (aux_sym_294 (t v)) * aux_sym_2804 𝓕.D (∏ j, op v j (a v)) := aux_le_lem_1846
      _ ≤ 1 * ∏ j, aux_sym_2804 𝓕.D (op v j (a v)) :=
        mul_le_mul (aux_le_lem_3759 _) (prod_le_of_finset_lem_17 ..) (aux_sym_6881 ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.aux_sym_1403 :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => aux_sym_6881 ..) fun j _ => 𝓕.aux_sym_2804 (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ aux_sym_2804 𝓕.D (∏ v, aux_sym_294 (t v) * ∏ j, op v j (a v)) * aux_sym_2804 𝓕.D (aux_sym_294 q) := aux_le_lem_1846
    _ ≤ (∏ v, aux_sym_2804 𝓕.D (aux_sym_294 (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (prod_le_of_finset_lem_17 ..) (aux_le_lem_3759 _) (aux_sym_6881 ..) (prod_nonneg fun _ _ => aux_sym_6881 ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.aux_sym_1403)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => aux_sym_6881 ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma card_le_lem_13 (𝓕 : AuxNs3363) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem AuxStruct23.aux_sym_302 {U B : Type} [Fintype U] [Fintype B] {aux_sym_5829 : R → Option (ℕ × Bool)} (ok : 𝒜.AuxNs149) (hk : 𝒜.k < 𝒜.km)
    (hR : AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → optionDef_97 → aux_sym_7418) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → aux_sym_7418)
    (hg : ∀ κ a u, AuxNs2322 𝒜.P.aux_sym_2504.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V fun κ a => aux_sym_294 (q κ a) * ∏ u, aux_sym_294 (I κ a u)) :
    ∃ V', AuxNs62 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      AuxStruct23 (𝒜.next 1) c N (aux_sym_8606 𝒜.σ₁ (Sum.elim aux_sym_5829 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => aux_sym_294 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, aux_sym_9003, aux_sym_6212, h_step_31185, hN, h_step_47829, hV⟩ := h
  obtain ⟨hD, hF, hc, h_step_34073⟩ := ok
  let M : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → (X → Λ → 𝒜.W) → aux_sym_7418 := fun κ x a =>
    (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * aux_sym_294 (q κ a)
  have hep : ∀ κ x a, AuxNs6840 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (AuxNs6840.aux_decl_100 fun v _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => 𝒜.𝓕.aux_sym_2 (h_step_31185 v j κ) _)).mul (AuxNs5954.aux_sym_294 _).aux_sym_2
  have h_step_33834 : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have h_step_14260 : ∀ x, ∑ κ, ∑ a, aux_sym_2804 𝒜.P.aux_sym_2504.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.aux_sym_1403)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.aux_sym_1403) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ card_prod_le_lem_2 _ _ (op · · κ) (h_step_31185 · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.aux_sym_1403) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.aux_sym_1403) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_13 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ h_step_33834)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.aux_sym_2504.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.aux_sym_60 le_rfl (by omega) (by omega)
  refine ⟨_, hR.aux_sym_302 hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep h_step_14260 (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) h_step_34073, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => AuxStruct4.comp (aux_sym_9003 v i) Sum.inl,
    fun v j => AuxStruct4.comp (aux_sym_6212 v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (h_step_31185 ..),
    fun ω hω => hN _ hω.aux_lem_60, fun ω => h_step_47829 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma sum_eq_lem_362 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : aux_sym_5 p = ∑ a, aux_sym_5 fun b => p (a, b) := by
  simp only [sum_eq_lem_83, Fintype.sum_prod_type]
lemma aux_eq_lem_13373 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    aux_sym_5 p = aux_sym_5 (fun a => p (.inl a)) + aux_sym_5 fun b => p (.inr b) := by simp only [sum_eq_lem_83, Fintype.sum_sum_type]
lemma aux_lem_21254 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : aux_sym_5 p ≤ aux_sym_5 q :=
  aux_sym_3424 id fun a ha => ⟨a, h a ha, rfl⟩

lemma aux_sym_734 {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → aux_sym_7418) (T' : X × S → (U → W) → aux_sym_7418)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = aux_sym_294 (∀ u, w u = d))
    (G : (Y → U → W) → aux_sym_7418) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_eq_lem_593, ← sum_eq_lem_564 (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_eq_lem_128,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_le_lem_137 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma AuxStruct23.aux_sym_195 {S : Type} [Fintype S] (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, aux_sym_3631 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    AuxStruct23 𝒜 (card S + c + 2 * c' + 414) N AuxStruct77 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      aux_sym_6097 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.aux_decl_53 c → card S * m ≤ 𝒜.Γ.aux_decl_53 (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((aux_lem_2726 _).trans (aux_le_lem_9505 (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).aux_lem_591 (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).aux_lem_591 (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (aux_sym_10106 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [AuxNs4427.comp (𝓦 := 𝒜.auxDef_573) (h5 ..) _, 𝒜.𝓕.aux_sym_2745 1 (.inr rfl)]
  ·
    simp only [sum_eq_lem_362, ← sum_add_distrib]
    refine sum_le_lem_137 _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (aux_lem_21254 fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h_step_21241, aux_sym_734 0 _ (hi κ) (fun v w => aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => aux_sym_294 (∀ i,
      aux_sym_305 x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, aux_sym_305]]
    simp only [prod_mul_distrib, prod_eq_lem_128, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q aux_sym_3723 aux_sym_7438 P : Type} [Fintype Q] [Fintype aux_sym_3723] [Fintype aux_sym_7438] [Fintype P] {en : P → Bool → aux_sym_7438} {c₁ c₂ : ℕ}
def sumProdDef_4 {𝓦 : AuxNs4427} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (aux_sym_7438 → Λ → 𝓦.W) → aux_sym_7418)
    (g' : (aux_sym_7438 → Λ ⊕ U → 𝓦.W) → Prop) (lv : aux_sym_7438 → U → Prop) (op : aux_sym_7438 → C → (Λ ⊕ U → 𝓦.W) → aux_sym_7418) : Prop :=
  (∀ v c, 𝓦.aux_sym_6738 _ (op v c)) ∧ ∑ v, (aux_sym_5 (lv v) + aux_sym_5 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : aux_sym_7438 → U → 𝓦.W, (∏ v, aux_sym_294 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * aux_sym_294 (g' fun v => Sum.elim (x v) (y v))
lemma AuxStruct23.aux_sym_2256 {U C' : Type} [Fintype U] [Fintype C'] (hU : aux_sym_10453 𝒜.z c₂ U) (hC : aux_sym_10453 𝒜.z c₂ C')
    (aux_sym_3879 : Q → aux_sym_7438 → aux_sym_3723 → X) (aux_sym_6589 : ∀ q v, (aux_sym_3879 q v).Injective)
    {g : Q → aux_sym_3723 → (R → F) → (aux_sym_7438 → Λ → 𝒜.W) → aux_sym_7418} {g' : Q → aux_sym_3723 → (R → F) → (aux_sym_7438 → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → aux_sym_3723 → (R → F) → ℕ}
    {lv : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → U → Prop} {op' : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → C' → (Λ ⊕ U → 𝒜.W) → aux_sym_7418}
    (aux_sym_9003 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (lv q o · v u)) (aux_sym_6212 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, sumProdDef_4 (𝓦 := 𝒜.auxDef_573) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, AuxStruct77 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_6097 ω a * ∏ q, ∏ o, g q o ω fun v => a (aux_sym_3879 q v o)) :
    AuxStruct23 𝒜 (c + card (Q × aux_sym_7438) + c₁ + c₂ + 2) (N + N') AuxStruct77 V
      fun ω (a : X → Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) => aux_sym_6097 ω (fun x l => a x (.inl l)) *
        aux_sym_294 (∀ q o, g' q o ω fun v l => a (aux_sym_3879 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  let pl : (Q × aux_sym_3723) × aux_sym_7438 → X × Q × aux_sym_7438 := fun s => (aux_sym_3879 s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : aux_sym_3879 q v o = aux_sym_3879 q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [aux_sym_6589 _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.aux_decl_53 c → aux_sym_10453 𝒜.z c₂ B →
      card (A ⊕ (Q × aux_sym_7438) × B) ≤ 𝒜.Γ.aux_decl_53 (c + card (Q × aux_sym_7438) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (aux_lem_7644 a (le_trans ((aux_sym_10453.aux_sym_2745 _).aux_decl_100 b) aux_le_lem_325)).trans (aux_le_lem_9505 (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × aux_sym_7438 → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → aux_sym_7418),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have aux_sym_6390 : ∀ y, (∀ u, aux_sym_3631 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, aux_sym_3631 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.aux_sym_6738 _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨aux_sym_9003 _ _ _, aux_sym_6212 _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => aux_sym_3631.const _, fun _ => aux_sym_3631.const _, fun _ _ => 𝒜.𝓕.aux_sym_2745 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × aux_sym_7438) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((aux_sym_6390 _).1 _).map fun p => if p then some none else none).aux_sym_1860.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [AuxNs4571.mono (AuxStruct4.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((aux_sym_6390 _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).aux_sym_1860.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [AuxNs4427.comp (𝓦 := 𝒜.auxDef_573) (h5 ..) _, AuxNs4427.comp (𝓦 := 𝒜.auxDef_573) ((aux_sym_6390 _).2.2 _ _) _]
  ·
    simp only [aux_eq_lem_13373, sum_eq_lem_362 (α := Q × aux_sym_7438), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (aux_lem_21254 fun j => mt fun e => by rw [e]; rfl)) (aux_sym_10106 κ hκ)) (le_trans (sum_le_lem_137 pl hi (fun s =>
      aux_sym_5 (lv s.1.1 s.1.2 κ s.2) + aux_sym_5 (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (aux_lem_21254 (by simp)) (aux_lem_21254 fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) → aux_sym_7418,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h_step_21241, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : aux_sym_3723) => _), ← sum_prod_eq_lem_34, ← sum_eq_lem_59]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := aux_sym_734 0 pl hi _ (fun s w => aux_sym_294 (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × aux_sym_3723, aux_sym_294 (g' s.1 s.2 ω fun v => Sum.elim (a (aux_sym_3879 s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × aux_sym_3723), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have aux_sym_7858 : ∀ (p : Prop) w, aux_sym_305 x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, aux_sym_305]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, aux_sym_7858, ← aux_eq_lem_2442, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × aux_sym_7438), Prod.forall (α := Q × aux_sym_7438), ← prod_eq_lem_128 (X := Q × aux_sym_7438),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := aux_sym_3723), ← prod_eq_lem_128 (X := Q), ← prod_eq_lem_128 (X := aux_sym_3723), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => aux_sym_294 (g' q o ω w))
    (funext fun v => e2 (aux_sym_3879 q v o) (q, v))]
  ring

lemma AuxStruct23.aux_sym_1666 {U C' : Type} [Fintype U] [Fintype C'] (hU : aux_sym_10453 𝒜.z c₂ U) (hC : aux_sym_10453 𝒜.z c₂ C')
    (aux_sym_3879 : Q → aux_sym_7438 → aux_sym_3723 → X) (aux_sym_6589 : ∀ q v, (aux_sym_3879 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → aux_sym_3723 → (R → F) → (aux_sym_7438 → Λ → 𝒜.W) → aux_sym_7418} {ld : Q → aux_sym_3723 → (R → F) → P → ℕ} {m : Q → aux_sym_3723 → (R → F) → ℕ}
    {lv : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → U → Prop} {op' : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → C' → (Λ ⊕ U → 𝒜.W) → aux_sym_7418}
    (aux_sym_9003 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (lv q o · v u)) (aux_sym_6212 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, aux_sym_2508 (𝓦 := 𝒜.auxDef_573) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, AuxStruct77 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_6097 ω a * ∏ q, ∏ o, g q o ω fun v => a (aux_sym_3879 q v o)) :
    AuxStruct23 𝒜 (c + card (Q × aux_sym_7438) + c₁ + c₂ + 2) (N + N') AuxStruct77 V
      fun ω (a : X → Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) => aux_sym_6097 ω (fun x l => a x (.inl l)) *
        aux_sym_294 (∀ q o, AuxStruct114 en (ld q o ω) fun v s => a (aux_sym_3879 q v o) (.inr ((q, v), cl s))) :=
  AuxStruct23.aux_sym_2256 (g' := fun q o ω w => AuxStruct114 en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC aux_sym_3879 aux_sym_6589 aux_sym_9003 aux_sym_6212 hg hm h

lemma AuxStruct23.rw {T : Type} (aux_sym_3879 : Q → aux_sym_7438 → aux_sym_3723 → X) (aux_sym_6589 : ∀ q v, (aux_sym_3879 q v).Injective)
    {ν : Q → aux_sym_3723 → (R → F) → T} (hν : ∀ q o, aux_sym_3631 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (aux_sym_7438 → Λ → 𝒜.W) → aux_sym_7418) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      aux_sym_8586 (𝓦 := 𝒜.auxDef_573) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, AuxStruct77 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_6097 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (aux_sym_3879 q v o)) :
    AuxStruct23 𝒜 (c + card (Q × aux_sym_7438) + c₁ + card P + 5) (N + card aux_sym_7438 * N') AuxStruct77 V
      fun ω (a : X → Λ ⊕ (Q × aux_sym_7438) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => aux_sym_6097 ω (fun x l => a x (.inl l)) *
        aux_sym_294 (∀ q o, AuxStruct114 en (ld q (ν q o ω)) fun v s => a (aux_sym_3879 q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : aux_sym_7438 → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      aux_sym_2508 (𝓦 := 𝒜.auxDef_573) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card aux_sym_7438 * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.aux_sym_249 (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact AuxStruct23.aux_sym_1666 (((aux_sym_10453.aux_sym_2745 P).aux_decl_100 aux_sym_10453.fin).aux_sym_39 aux_sym_10453.fin) (aux_sym_10453.fin.mono (by omega)) aux_sym_3879 aux_sym_6589 _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end aux_sym_4249.AuxNs385.AuxNs429
