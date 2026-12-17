module

public import Proofs.Finset.FinsetCardOptionDefs2
public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Matrix.MatrixSubmoduleLinearMap20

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
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma card_le_lem_162 {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (zmodDef T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (zmodDef T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_le_of_card_lem_9 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (zmodDef T → A → F) → aux_sym_7418}
    (hw : ∀ u, aux_sym_2804 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, aux_sym_2804 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_le_of_card_lem_5 (card_le_lem_162 h) hw

private lemma aux_le_lem_2844 {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma aux_sym_4500.sum_lem_239 {aux_sym_2504 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → aux_sym_7418} (H : aux_sym_4500 aux_sym_2504 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → aux_sym_7418)
    (r : Z' → A → Z) (he : ∀ z y, AuxNs6840 0 i (M z y)) (hn : ∀ z, ∑ y, aux_sym_2804 aux_sym_2504.D (M z y) ≤ 2 ^ m) :
    aux_sym_4500 aux_sym_2504 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.aux_sym_234 (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).aux_lem_512
    (Equiv.punitProd Unit).symm

private lemma Box.aux_lem_28759 [Val] [Fintype ι] {aux_sym_2504 : Frame} {h i : ℕ} {p q : AuxNs6451} {f : (zmodDef T → ι → F) → aux_sym_7418}
    (H : Box aux_sym_2504 h i p f) (h0 : p.aux_sym_2 = q.aux_sym_2) (e : p.Le q) : Box aux_sym_2504 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, aux_sym_7858, aux_sym_755⟩ := e
  refine ⟨S, _, B, hS.trans aux_sym_755, hB.mono e2 aux_sym_7858 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (aux_le_lem_2844 e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {aux_sym_2504 : Frame} {i c c' s α a : ℕ} {p q : AuxNs6451}
  {f : (zmodDef T → ι → F) → aux_sym_7418} {g : (zmodDef T → κ → F) → aux_sym_7418} {k : (zmodDef T → κ' → F) → aux_sym_7418}
lemma AuxStruct28.mono (H : AuxStruct28 aux_sym_2504 i c p f g) (hc : c' ≤ c) (h0 : p.aux_sym_2 = q.aux_sym_2) (h : p.Le q) : AuxStruct28 aux_sym_2504 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, aux_sym_7858, aux_sym_755⟩ := h
  exact ⟨A, _, L, r, hA.trans aux_sym_755, hL.mono e2 aux_sym_7858 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (aux_le_lem_2844 e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma AuxStruct28.aux_decl_157 (H : AuxNs5492 s α a f g) : AuxStruct28 aux_sym_2504 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, aux_sym_4497.lift' (V := Val.aux_sym_209) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).aux_sym_9458, (hs x).aux_sym_2⟩, hr,
    fun h => (aux_sym_4500.aux_sym_169 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma AuxStruct28.trans (H : AuxStruct28 aux_sym_2504 i c p f g) (H' : AuxStruct28 aux_sym_2504 (i + p.aux_sym_2) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    AuxStruct28 aux_sym_2504 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have h_step_55040 z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have h_step_37680 z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, h_step_55040, Sum.elim_inr]
  have h_step_8824 : ∀ j, aux_sym_9419 (snd · j) := by
    rintro (j | j)
    exacts [(hr j).aux_sym_9758 _, .aux_sym_353 _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.aux_sym_9758 _).mul (hL'.comp snd h_step_8824), fun x => ⟨?_, ?_⟩, fun j => aux_lem_29762 (hr' j) h_step_8824, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (aux_le_lem_2103 (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show AuxNs6840 0 (i + (p.aux_sym_2 + q.aux_sym_2)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).sum_lem_239
      (fun (z : zmodDef T → ι → F) (u : zmodDef T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_le_of_card_lem_9 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [sum_eq_lem_218, h_step_55040, h_step_37680, mul_sum, mul_assoc]

lemma AuxStruct28.both (H : AuxStruct28 aux_sym_2504 i c p f g) (hk : ∀ x, AuxNs5954 (k x)) : AuxStruct28 aux_sym_2504 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have h_step_13980 z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.aux_sym_9758 _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.aux_sym_353 _, (hr j).aux_sym_9758 _]
  · have aux_sym_5309 := aux_sym_4500.sum_lem_239 (c := c) (m := 0) (hR h)
      (fun (z : zmodDef T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).aux_sym_2) fun z => by simpa using (hk _).aux_sym_9458
    refine aux_sym_5309.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [AuxNs385.both, Fintype.sum_unique]
    · simp only [AuxNs385.both, Fintype.sum_unique, h_step_13980, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma card_lem_88 (𝓛 : aux_sym_4874) (Φ : (zmodDef 𝓛.T → 𝓛.aux_sym_5425 × 𝓛.aux_sym_1456 → F) → aux_sym_7418) :
    AuxNs5492 (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1)) (𝓛.aux_decl_164 Φ)
      (both (auxDef_5452 (J := 𝓛.aux_sym_8743) (AuxStruct224 := 𝓛.AuxStruct224) (Kv := zmodDef (𝓛.l + 1))) Φ) := by
  let A := (𝓛.aux_sym_5425 × 𝓛.aux_sym_9112) × zmodDef (𝓛.l + 1)
  have hA : card A = card 𝓛.aux_sym_5425 * card 𝓛.aux_sym_9112 * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, aux_sym_294 (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.aux_sym_3743 (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => AuxNs5954.aux_decl_100 fun g => AuxNs5954.aux_sym_294 _, ?_, fun x => ?_⟩
  · let _ := Val.aux_sym_209
    have v (j : 𝓛.aux_sym_8690 ⊕ A) : aux_sym_9419 fun x : 𝓛.aux_sym_8690 ⊕ A → F => x j := .aux_sym_353 j
    exact aux_sym_4497.aux_decl_367 (aux_lem_18852 (card_lem_107 fun a : A => aux_sym_8141 (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .aux_sym_353 _
  · simp only [aux_sym_4874.aux_decl_164, both, auxDef_5452, prod_eq_lem_128, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def auxDef_4204 [Val] (aux_sym_2504 : Frame) (𝓛 : aux_sym_4874) (E : (𝓛.aux_sym_1456 → F) → aux_sym_7418) (h i₁ k₁ c m i₂ r : ℕ) (p : AuxNs6451) : Prop :=
  ∃ mid : (zmodDef 𝓛.T → 𝓛.aux_sym_8690 → F) → aux_sym_7418,
    aux_sym_4500 aux_sym_2504 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.aux_decl_164 (prodDef_15 E) z) (fun z _ _ => mid z) ∧
    (∀ x, aux_sym_2804 aux_sym_2504.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ AuxNs6840 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.aux_sym_2 ≤ r → Box aux_sym_2504 h i p mid

theorem aux_lem_10765 [Val] {aux_sym_2504 : Frame} {𝓛 : aux_sym_4874} {E : (𝓛.aux_sym_1456 → F) → aux_sym_7418} [Fintype κ] {g : (zmodDef 𝓛.T → κ → F) → aux_sym_7418}
    {h i₁ c i₂ r : ℕ} {p q : AuxNs6451} (H : AuxStruct28 aux_sym_2504 i₁ c p (𝓛.aux_decl_164 (prodDef_15 E)) g) (hg : ∀ x, AuxNs5954 (g x))
    (hi : i₁ + p.aux_sym_2 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.aux_sym_2 ≤ r → Box aux_sym_2504 h i q g) :
    auxDef_4204 aux_sym_2504 𝓛 E h i₁ p.aux_sym_2 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(sum_le_of_finset_lem_74 _ _).trans (sum_le_of_card_lem_9 hA fun u => ?_), AuxNs6840.aux_sym_39 fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact aux_le_lem_1846.trans ((mul_le_of_le_one_right (aux_sym_6881 _ _) (hg _).aux_sym_9458).trans (hn _).1)
  · exact (hn _).2.mul (hg _).aux_sym_2
  let own (x : (𝓛.aux_sym_8690 ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.aux_sym_8690 ⊕ A) : F := x (j.map .inl id)
  have h_step_30418 z a b u g : own (Sum.elim (aux_decl_351 (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.aux_lem_140 (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).aux_sym_9758 _) (hL.aux_sym_9758 _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (aux_sym_4500.aux_sym_169 _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).aux_lem_28759 (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [h_step_30418, aux_eq_lem_2840 (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma prod_lem_43 {Q aux_sym_1456 : Type} [Fintype Q] {t : ℕ} (E : (aux_sym_1456 → F) → aux_sym_7418) :
    AuxNs5492 0 0 0 (prodDef_15 (T := T) (J := Q × zmodDef t) E)
      (prodDef_15 (J := Q) fun x : zmodDef t × aux_sym_1456 → F => ∏ g, E fun k => x (g, k)) := by
  convert AuxNs5492.comp (T := T) (g := prodDef_15 (J := Q) fun x : zmodDef t × aux_sym_1456 → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × zmodDef t) × aux_sym_1456 → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .aux_sym_353 _) using 2 with x
  simp only [prodDef_15, Fintype.prod_prod_type]

end
end aux_sym_4249.AuxNs385
