module

public import Proofs.Finset.FinsetCardOption63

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
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.aux_sym_1403 + 𝒜.p.m + 3) + 𝒜.P.aux_sym_2504.s ≤ 𝒜.P.h ∧ 𝒜.p.AuxNs1035 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def aux_sym_8606 {R : Type} [Fintype R] (σ₁ : ℕ) (aux_sym_5829 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    aux_sym_4293 aux_sym_5829 κ j ≤ σ₁

variable {𝒜 : AuxNs6218} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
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
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (aux_sym_10106 κ hκ).trans hN, h7⟩
lemma AuxStruct23.up (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) : AuxStruct23 (𝒜.up c) 0 N AuxStruct77 V aux_sym_6097 := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]), h2.trans (by simp [aux_sym_190.up, aux_sym_190.aux_decl_53]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma AuxStruct23.congr (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) {h_step_3033} (e : ∀ ω a, h_step_3033 ω a = aux_sym_6097 ω a) : AuxStruct23 𝒜 c N AuxStruct77 V h_step_3033 := by
  exact funext₂ e ▸ h
lemma aux_sym_8606.aux_lem_60 {σ₁ : ℕ} {aux_sym_5829 : R → Option (ℕ × Bool)} {aux_sym_10838 : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : aux_sym_8606 σ₁ (Sum.elim aux_sym_5829 aux_sym_10838) ω) : aux_sym_8606 σ₁ aux_sym_5829 fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold aux_sym_4293; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma aux_sym_8606.aux_sym_256 (σ₁ : ℕ) (aux_sym_5829 : R → Option (ℕ × Bool)) : aux_sym_8606 σ₁ aux_sym_5829 0 := by
  intro j; simp [aux_sym_4293]

private lemma card_prod_le_lem_2 {𝓕 : AuxNs3363} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → aux_sym_7418) (h : ∀ v j, 𝓕.aux_sym_6738 i _ (op v j)) (a : X → Λ → 𝓕.W) :
    aux_sym_2804 𝓕.D ((∏ v, aux_sym_294 (t v) * ∏ j, op v j (a v)) * aux_sym_294 q) ≤ 2 ^ (card X * card C * 𝓕.aux_sym_1403) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → aux_sym_7418) (b : ℝ), (∀ i, aux_sym_2804 𝓕.D (f i) ≤ b) →
      aux_sym_2804 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (prod_le_of_finset_lem_17 _ _).trans ((prod_le_prod₀ (fun i _ => aux_sym_6881 _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine aux_le_lem_1846.trans ((mul_le_of_le_one_right (aux_sym_6881 _ _) (aux_le_lem_3759 q)).trans ?_)
  exact hp _ _ fun v => aux_le_lem_1846.trans ((mul_le_of_le_one_left (aux_sym_6881 _ _) (aux_le_lem_3759
      _)).trans
    (hp _ _ fun j => 𝓕.aux_sym_2804 (h v j) (a v)))

private lemma card_le_lem_13 (𝓕 : AuxNs3363) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem AuxStruct23.aux_sym_302 {U B : Type} [Fintype U] [Fintype B] {aux_sym_5829 : R → Option (ℕ × Bool)} (ok : 𝒜.AuxNs149) (hk
    : 𝒜.k < 𝒜.km)
    (hR : AuxNs62 𝒜.P 𝒜.k 𝒜.f aux_sym_5829 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → optionDef_97 → aux_sym_7418) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → aux_sym_7418)
    (hg : ∀ κ a u, AuxNs2322 𝒜.P.aux_sym_2504.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.aux_decl_53 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : AuxStruct23 𝒜 c N (aux_sym_8606 𝒜.σ₁ aux_sym_5829) V fun κ a => aux_sym_294 (q κ a) * ∏ u, aux_sym_294 (I κ a u)) :
    ∃ V', AuxNs62 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim aux_sym_5829 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      AuxStruct23 (𝒜.next 1) c N (aux_sym_8606 𝒜.σ₁ (Sum.elim aux_sym_5829 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => aux_sym_294 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, h_step_48525, h2', h_step_54981, h_step_6129, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  refine ⟨_, hR.aux_sym_302 (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.aux_sym_1403)) (ok.2.1.aux_sym_60 le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * aux_sym_294 (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [h_step_21241, mul_assoc])
    (fun κ x a => (AuxNs6840.aux_decl_100 fun v _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs6840.aux_decl_100 fun j _ => 𝒜.𝓕.aux_sym_2 (h5 v j κ) (a
        v))).mul
      (AuxNs5954.aux_sym_294 _).aux_sym_2) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), h_step_48525, h2', fun v i => AuxStruct4.comp (h_step_54981 v i) Sum.inl,
    fun v j => AuxStruct4.comp (h_step_6129 v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => aux_sym_10106 _ hκ.aux_lem_60, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    card_prod_le_lem_2 _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast card_le_lem_13 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      h_step_48525).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.aux_sym_1403 ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma sum_eq_lem_362 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : aux_sym_5 p = ∑ a, aux_sym_5 fun b => p
    (a, b) := by
  simp only [sum_eq_lem_83, Fintype.sum_prod_type]
lemma aux_eq_lem_13373 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    aux_sym_5 p = aux_sym_5 (fun a => p (.inl a)) + aux_sym_5 fun b => p (.inr b) := by
  simp only [sum_eq_lem_83, Fintype.sum_sum_type]
lemma aux_lem_21254 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : aux_sym_5 p ≤ aux_sym_5 q := by
  exact aux_sym_3424 id fun a ha => ⟨a, h a ha, rfl⟩

lemma aux_sym_734 {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → aux_sym_7418) (T' : X × S → (U → W) → aux_sym_7418)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = aux_sym_294 (∀ u, w u = d))
    (G : (Y → U → W) → aux_sym_7418) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sum_eq_lem_593]
  rw [← sum_eq_lem_564 (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← prod_eq_lem_128, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma sum_le_lem_137 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma AuxStruct23.aux_sym_195 {S : Type} [Fintype S] (h : AuxStruct23 𝒜 c N AuxStruct77 V aux_sym_6097) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, aux_sym_3631 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    AuxStruct23 𝒜 (card S + c + 2 * c' + 414) N AuxStruct77 V fun ω (a : X' → S × Λ → 𝒜.W) =>
      aux_sym_6097 ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((aux_lem_2726 _).trans (aux_le_lem_9505
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((aux_lem_2726 _).trans (aux_le_lem_9505
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).aux_lem_591 (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).aux_lem_591 (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.aux_sym_9758 (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.aux_sym_2745 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [sum_eq_lem_362, ← sum_add_distrib]
    refine (sum_le_lem_137 (pl κ) (hi κ) (fun y => aux_sym_5 (st y · κ ≠ none) + aux_sym_5 (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (aux_sym_10106 κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (aux_lem_21254 fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (h_step_21241 κ x).trans ((aux_sym_734 (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then aux_sym_294 (∀ i, aux_sym_305 x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else aux_sym_294 (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (aux_sym_6097 κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← prod_eq_lem_128, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, aux_sym_305]

variable {Q aux_sym_3723 aux_sym_7438 P : Type} [Fintype Q] [Fintype aux_sym_3723] [Fintype aux_sym_7438] [Fintype P] {en : P → Bool → aux_sym_7438}
    {c₁ c₂ : ℕ}
def sumProdDef_4 {𝓦 : AuxNs4427} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (aux_sym_7438 → Λ → 𝓦.W) → aux_sym_7418)
    (g' : (aux_sym_7438 → Λ ⊕ U → 𝓦.W) → Prop) (lv : aux_sym_7438 → U → Prop) (op : aux_sym_7438 → C → (Λ ⊕ U → 𝓦.W) → aux_sym_7418) : Prop
        :=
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
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × aux_sym_3723) × aux_sym_7438 → X × (Q × aux_sym_7438), ∀ y, pl y = (aux_sym_3879 y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [aux_sym_6589 q v e1]
  let h_step_47840 := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let aux_sym_4891 := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, aux_sym_3631 𝒜.Γ c₁ (h_step_47840 p u)) ∧ (∀ j, aux_sym_3631 𝒜.Γ c₁ (aux_sym_4891 p j)) ∧ ∀ j ω, 𝒜.aux_sym_6738 _ (aux_sym_4891 p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [h_step_47840, aux_sym_4891, hi.extend_apply]
      exact ⟨aux_sym_9003 _ _ _, aux_sym_6212 _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [h_step_47840, aux_sym_4891, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => aux_sym_3631.const _, fun _ => aux_sym_3631.const _, fun _ _ => 𝒜.𝓕.aux_sym_2745 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.aux_decl_53 c → aux_sym_10453 𝒜.z c₂ B →
      card (A ⊕ (Q × aux_sym_7438) × B) ≤ 𝒜.Γ.aux_decl_53 (c + card (Q × aux_sym_7438) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((aux_lem_7644 hA (le_trans ((aux_sym_10453.aux_sym_2745 (Q × aux_sym_7438)).aux_decl_100 hB) aux_le_lem_325)).trans (aux_le_lem_9505 (by
        omega)))
  refine ⟨C ⊕ (Q × aux_sym_7438) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if h_step_47840 (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => aux_sym_4891 (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).aux_sym_1860.mono
        (by omega)
  · rintro x (j | p)
    · exact AuxNs4571.mono (AuxStruct4.map (h4 x j) fun f (b : Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).aux_sym_1860.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.aux_sym_9758 (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.aux_sym_9758 ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (aux_sym_5 (st x · κ ≠ none) + aux_sym_5 (op x · κ ≠ 1)) +
      ∑ aux_sym_9275, (aux_sym_5 (h_step_47840 (x, aux_sym_9275) · κ) + aux_sym_5 (aux_sym_4891 (x, aux_sym_9275) · κ ≠ 1)))).trans ?_
    · simp only [aux_eq_lem_13373, sum_eq_lem_362, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact aux_lem_21254 fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (aux_sym_10106 κ hκ) ((sum_le_lem_137 pl hi
        (fun y => aux_sym_5 (lv y.1.1 y.1.2 κ y.2) + aux_sym_5 (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, h_step_47840, aux_sym_4891, hi.extend_apply, le_refl]
      · simp [h_step_47840, aux_sym_4891, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : h_step_47840 (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), aux_sym_305 x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [aux_sym_305, hP]
    have hsplit : ∀ aux_sym_6047 : (X → Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) → aux_sym_7418, ∑ a', aux_sym_6047 a' =
        ∑ a : X → _, ∑ b : X → _, aux_sym_6047 fun x => Sum.elim (a x) (b x) := fun aux_sym_6047 => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp aux_sym_6047).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [h_step_21241 κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (aux_sym_3879 q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sum_prod_eq_lem_34, ← sum_eq_lem_59 (A := Q × aux_sym_3723) (B := aux_sym_7438), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((aux_sym_734 0 pl hi
      (fun y w => aux_sym_294 (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (aux_sym_3879 y.1.1 y.2 y.1.2)) w))
      (fun p w => aux_sym_294 (∀ u, ¬ h_step_47840 p u κ → w u = 0) * ∏ j, aux_sym_4891 p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [h_step_47840, aux_sym_4891, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [h_step_47840, aux_sym_4891, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, aux_sym_294 (∀ i, aux_sym_305 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (aux_sym_6097 κ a *
        ∏ aux_sym_4692 : Q × aux_sym_3723, aux_sym_294 (g' aux_sym_4692.1 aux_sym_4692.2 κ fun v => Sum.elim (a (aux_sym_3879 aux_sym_4692.1 v aux_sym_4692.2)) (Z (aux_sym_4692,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← aux_eq_lem_2442, ← prod_eq_lem_128,
        prod_mul_distrib]
      ring

lemma AuxStruct23.aux_sym_1666 {U C' : Type} [Fintype U] [Fintype C'] (hU : aux_sym_10453 𝒜.z c₂ U) (hC : aux_sym_10453 𝒜.z c₂ C')
    (aux_sym_3879 : Q → aux_sym_7438 → aux_sym_3723 → X) (aux_sym_6589 : ∀ q v, (aux_sym_3879 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → aux_sym_3723 → (R → F) → (aux_sym_7438 → Λ → 𝒜.W) → aux_sym_7418} {ld : Q → aux_sym_3723 → (R → F) → P → ℕ} {m : Q → aux_sym_3723 → (R →
        F) → ℕ}
    {lv : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → U → Prop} {op' : Q → aux_sym_3723 → (R → F) → aux_sym_7438 → C' → (Λ ⊕ U → 𝒜.W) → aux_sym_7418}
    (aux_sym_9003 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (lv q o · v u)) (aux_sym_6212 : ∀ q o v u, aux_sym_3631 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, aux_sym_2508 (𝓦 := 𝒜.auxDef_573) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, AuxStruct77 ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_6097 ω a * ∏ q, ∏ o, g q o ω fun v => a (aux_sym_3879 q v o)) :
    AuxStruct23 𝒜 (c + card (Q × aux_sym_7438) + c₁ + c₂ + 2) (N + N') AuxStruct77 V
      fun ω (a : X → Λ ⊕ (Q × aux_sym_7438) × U → 𝒜.W) => aux_sym_6097 ω (fun x l => a x (.inl l)) *
        aux_sym_294 (∀ q o, AuxStruct114 en (ld q o ω) fun v s => a (aux_sym_3879 q v o) (.inr ((q, v), cl s))) := by
  exact AuxStruct23.aux_sym_2256 (g' := fun q o ω y => AuxStruct114 en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC aux_sym_3879 aux_sym_6589 aux_sym_9003
      aux_sym_6212 hg hm h

lemma AuxStruct23.rw {T : Type} (aux_sym_3879 : Q → aux_sym_7438 → aux_sym_3723 → X) (aux_sym_6589 : ∀ q v, (aux_sym_3879 q v).Injective)
    {ν : Q → aux_sym_3723 → (R → F) → T} (hν : ∀ q o, aux_sym_3631 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (aux_sym_7438 → Λ → 𝒜.W) → aux_sym_7418) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      aux_sym_8586 (𝓦 := 𝒜.auxDef_573) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, AuxStruct77 ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_6097 ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (aux_sym_3879 q v o)) :
    AuxStruct23 𝒜 (c + card (Q × aux_sym_7438) + c₁ + card P + 5) (N + card aux_sym_7438 * N') AuxStruct77 V
      fun ω (a : X → Λ ⊕ (Q × aux_sym_7438) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => aux_sym_6097 ω (fun x l => a x (.inl
          l)) *
        aux_sym_294 (∀ q o, AuxStruct114 en (ld q (ν q o ω)) fun v s => a (aux_sym_3879 q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → aux_sym_2508 (𝓦 := 𝒜.auxDef_573) (C := Fin 𝒜.z) (card aux_sym_7438 * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (aux_sym_8586.aux_sym_249 (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose aux_sym_3085 h_step_18004 h_step_46242 using key
  refine (AuxStruct23.aux_sym_1666 (((aux_sym_10453.aux_sym_2745 P).aux_decl_100 aux_sym_10453.fin).aux_sym_39 aux_sym_10453.fin) (aux_sym_10453.fin.mono (by omega)) aux_sym_3879 aux_sym_6589 Sum.inl
    (fun q o v u => (hν q o).map fun t => aux_sym_3085 q t v u) (fun q o v u => (hν q o).map fun t => h_step_18004 q t
        v u)
    (fun q o ω => h_step_46242 q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end aux_sym_4249.AuxNs385.AuxNs429
