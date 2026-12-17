module
public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Matrix.MatrixSubmoduleLinearMap50
import Proofs.ZMod.ZmodFinsetCard18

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

variable {ι κ κ' : Type} {T : ℕ}

def AuxStruct28 [Val] (aux_sym_2504 : Frame) (i c : ℕ) (p : AuxNs6451) [Fintype ι] (f : (zmodDef T → ι → F) → aux_sym_7418)
    (g : (zmodDef T → κ → F) → aux_sym_7418) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (zmodDef T → ι ⊕ A → F) → aux_sym_7418) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    auxDef_2463 p.s p.α L ∧ (∀ x, aux_sym_2804 aux_sym_2504.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ AuxNs6840 0 (i + p.aux_sym_2) (L x)) ∧ (∀ k, aux_sym_9419 (r · k)) ∧
    ∀ h, aux_sym_4500 aux_sym_2504 h i p.aux_sym_2 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : zmodDef T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma aux_lem_29762 {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : aux_sym_9419 φ) (hr : ∀ k, aux_sym_9419 (r · k)) :
    aux_sym_9419 fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sum_le_of_card_lem_9 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (zmodDef T → A → F) → aux_sym_7418}
    (hw : ∀ u, aux_sym_2804 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, aux_sym_2804 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (card_sum_le_lem_62 hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma aux_le_lem_2844 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma aux_sym_4500.sum_lem_239 {aux_sym_2504 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → aux_sym_7418} (H : aux_sym_4500 aux_sym_2504 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → aux_sym_7418)
    (r : Z' → A → Z) (he : ∀ z y, AuxNs6840 0 i (M z y)) (hn : ∀ z, ∑ y, aux_sym_2804 aux_sym_2504.D (M z y) ≤ 2 ^ m) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.aux_sym_234 (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).aux_lem_512 (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.aux_lem_28759 [Val] [Fintype ι] {aux_sym_2504 : Frame} {h i : ℕ} {p q : AuxNs6451} {f : (zmodDef T → ι → F) → aux_sym_7418}
    (H : Box aux_sym_2504 h i p f) (h0 : p.aux_sym_2 = q.aux_sym_2) (e : p.Le q) : Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := e
  refine ⟨S, inferInstance, B, hS.trans aux_sym_6595, aux_sym_4497.mono hB aux_sym_7858 aux_sym_755 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (aux_le_lem_2844 e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {aux_sym_2504 : Frame} {i c c' s α a : ℕ} {p q : AuxNs6451}
  {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418} {k : (zmodDef T → κ' → F) → aux_sym_7418}
lemma AuxStruct28.mono (H : AuxStruct28 aux_sym_2504 i c p f g) (hc : c' ≤ c) (h0 : p.aux_sym_2 = q.aux_sym_2) (h : p.Le q) : AuxStruct28 aux_sym_2504 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans aux_sym_6595, aux_sym_4497.mono hL aux_sym_7858 aux_sym_755 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (aux_le_lem_2844 e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma AuxStruct28.aux_decl_157 (H : AuxNs5492 s α a f g) : AuxStruct28 aux_sym_2504 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, aux_sym_4497.aux_lem_31319 hL, fun x => ⟨by simpa using (hs x).aux_sym_9458, (hs x).aux_sym_2⟩, hr,
    fun h => (aux_sym_4500.aux_sym_169 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma AuxStruct28.trans (H : AuxStruct28 aux_sym_2504 i c p f g) (H' : AuxStruct28 aux_sym_2504 (i + p.aux_sym_2) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    AuxStruct28 aux_sym_2504 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, aux_sym_9419 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have aux_sym_1247 : ∀ j, aux_sym_9419 (f2 · j) := by
    rintro (j | a)
    exacts [aux_lem_29762 (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 aux_sym_1247), fun x => ⟨?_, ?_⟩, fun j => aux_lem_29762 (hr' j) aux_sym_1247, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := aux_le_lem_2103 (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.aux_sym_2 ≤ i + (p.aux_sym_2 + q.aux_sym_2); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.aux_sym_2 + q.aux_sym_2 ≤ i + (p.aux_sym_2 + q.aux_sym_2); omega))
  · have H2 := aux_sym_4500.sum_lem_239 (hR' h) (fun (z : zmodDef T → ι → F) (u : zmodDef T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : zmodDef T → ι → F) (u : zmodDef T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_le_of_card_lem_9 hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [sum_eq_lem_218]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma AuxStruct28.both (H : AuxStruct28 aux_sym_2504 i c p f g) (hk : ∀ x, AuxNs5954 (k x)) : AuxStruct28 aux_sym_2504 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, aux_sym_9419 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have aux_sym_1247 : ∀ j, aux_sym_9419 fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, aux_lem_29762 (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, aux_sym_1247, fun h => ?_⟩
  refine (aux_sym_4500.sum_lem_239 (m := 0) (hR h) (fun (z : zmodDef T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).aux_sym_2) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).aux_sym_9458
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma card_lem_88 (𝓛 : aux_sym_4874) (Φ : (zmodDef 𝓛.T → 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F) → aux_sym_7418) :
    AuxNs5492 (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1)) (𝓛.aux_decl_164 Φ)
      (both (auxDef_5452 (J := 𝓛.aux_sym_8743) (AuxStruct224 := 𝓛.AuxStruct224) (Kv := zmodDef (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.aux_sym_209
  let P : (𝓛.aux_sym_8690 ⊕ (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : aux_sym_5976 (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1)) fun z => aux_sym_294 (P z) := by
    refine aux_lem_18852 (card_lem_107 fun s => card_lem_107 fun j => aux_sym_8141
      (f := fun z : 𝓛.aux_sym_8690 ⊕ (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.aux_sym_8690 ⊕ (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.aux_sym_8690 ⊕ (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.aux_sym_8690 ⊕ (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1) → F) →
      (𝓛.aux_sym_8743 × ((Bool ⊕ 𝓛.AuxStruct224) ⊕ zmodDef (𝓛.l + 1))) ⊕ 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.aux_sym_3743 (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, aux_sym_9419 (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1), inferInstance, fun x => ∏ g, aux_sym_294 (P (x g)), r, le_of_eq ?_, aux_sym_4497.aux_decl_367 hP,
    fun x => AuxNs5954.aux_decl_100 fun _ => AuxNs5954.aux_sym_294 _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prod_eq_lem_128]
  exact Finset.sum_congr rfl fun u _ => rfl

def auxDef_4204 [Val] (aux_sym_2504 : Frame) (𝓛 : aux_sym_4874) (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418) (h i₁ k₁ c m i₂ r : ℕ) (p : AuxNs6451) : Prop :=
  ∃ mid : (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → aux_sym_7418,
    aux_sym_4500 aux_sym_2504 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.aux_decl_164 (prodDef_15 E) z) (fun z _ _ => mid z) ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ AuxNs6840 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.aux_sym_2 ≤ r → Box aux_sym_2504 h i p mid

theorem aux_lem_10765 [Val] {aux_sym_2504 : Frame} {𝓛 : aux_sym_4874} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} [Fintype κ] {g : (zmodDef 𝓛.T → κ → F) → aux_sym_7418}
    {h i₁ c i₂ r : ℕ} {p q : AuxNs6451} (H : AuxStruct28 aux_sym_2504 i₁ c p (𝓛.aux_decl_164 (prodDef_15 E)) g) (hg : ∀ x, AuxNs5954 (g x))
    (hi : i₁ + p.aux_sym_2 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.aux_sym_2 ≤ r → Box aux_sym_2504 h i q g) :
    auxDef_4204 aux_sym_2504 𝓛 E h i₁ p.aux_sym_2 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → aux_sym_7418 :=
    fun z => ∑ u : zmodDef 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, AuxNs6840.aux_sym_39 fun u _ => (hn _).2.mul (hg _).aux_sym_2⟩, fun i aux_sym_3241 hir => ?_⟩
  · calc _ ≤ _ := sum_le_of_finset_lem_74 _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => aux_le_lem_1846.trans (mul_le_of_le_one_right (aux_sym_6881 _ _) (hg _).aux_sym_9458)
      _ ≤ _ := sum_le_of_card_lem_9 hA fun u => (hn _).1
  let f1 : ((𝓛.aux_sym_8690 ⊕ Bool × Empty) ⊕ A → F) → 𝓛.aux_sym_8690 ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, aux_sym_9419 (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.aux_lem_140 (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => aux_lem_29762 (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (aux_sym_4500.aux_sym_169 _).congr (fun z a b => by
      rw [Subsingleton.elim a b, aux_eq_lem_2840 rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i aux_sym_3241 (le_trans (by show i + q.aux_sym_2 ≤ i + (q.aux_sym_2 + 0); omega) hir))
  refine Box.aux_lem_28759 this (by show 0 + q.aux_sym_2 = q.aux_sym_2 + 0; omega) ?_
  show 0 + q.aux_sym_2 ≤ q.aux_sym_2 + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma prod_lem_43 {Q aux_sym_1456 : Type} [Fintype Q] {t : ℕ} (E : (aux_sym_1456 → F) → aux_sym_7418) :
    AuxNs5492 0 0 0 (prodDef_15 (T := T) (J := Q × zmodDef t) E)
      (prodDef_15 (J := Q) fun x : zmodDef t × aux_sym_1456 → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × zmodDef t × aux_sym_1456, aux_sym_9419 fun y : (Q × zmodDef t) × aux_sym_1456 → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert AuxNs5492.comp (T := T) (g := prodDef_15 (J := Q) fun x : zmodDef t × aux_sym_1456 → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [prodDef_15, Fintype.prod_prod_type]

end
end aux_sym_4249.AuxNs385
