module

public import Proofs.Finset.FinsetCard10
public import Proofs.Finset.FinsetCardOption27

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs228
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

section
variable {I I' T T' U : Type} (aux_sym_8859 : I ≃ I') (eT : T ↪ T')
def aux_sym_9920 : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  aux_sym_8859.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def auxDef_569 (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (aux_sym_9920 aux_sym_8859 eT) y 0
lemma aux_eq_lem_4980 (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : auxDef_569 aux_sym_8859 eT y (aux_sym_9920 aux_sym_8859 eT p) = y p :=
  (aux_sym_9920 aux_sym_8859 eT).injective.extend_apply ..
lemma aux_eq_lem_1701 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : auxDef_569 aux_sym_8859 eT y (aux_sym_8859 i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  aux_eq_lem_4980 aux_sym_8859 eT y (i, .inl (.inl b))
lemma aux_eq_lem_8929 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : auxDef_569 aux_sym_8859 eT y (aux_sym_8859 i, .inr u) = y (i, .inr u) :=
  aux_eq_lem_4980 aux_sym_8859 eT y (i, .inr u)
lemma aux_lem_20717 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    auxDef_569 aux_sym_8859 eT y (aux_sym_8859 i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (aux_eq_lem_4980 aux_sym_8859 eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, auxDef_569, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [aux_sym_9920] at h
    exact q ⟨s, h.2⟩
lemma aux_eq_lem_4264 (y : I × ((Bool ⊕ T) ⊕ U) → F) : aux_sym_7730 (auxDef_569 aux_sym_8859 eT y) = aux_sym_7730 y := by
  rw [aux_lem_780, aux_lem_780]
  simp only [auxDef_5885, aux_sym_8859.surjective.forall, aux_sym_8859.surjective.exists, aux_eq_lem_1701, aux_eq_lem_8929, aux_lem_20717, funext_iff, aux_lem_10008,
    aux_sym_8859.injective.eq_iff]
lemma aux_eq_lem_4447 {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, aux_sym_9920 aux_sym_8859 eT a = p) → y p = 0) :
    y = auxDef_569 aux_sym_8859 eT fun p => y (aux_sym_9920 aux_sym_8859 eT p) := funext fun p => by
  by_cases q : ∃ a, aux_sym_9920 aux_sym_8859 eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [aux_eq_lem_4980]
  · rw [h p q, auxDef_569, Function.extend_apply' _ _ _ q]; rfl
end

variable {J AuxStruct224 R L S T : Type} [Fintype J] [Fintype AuxStruct224] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : AuxNs841} {γ : ℝ}

structure aux_sym_4874 (AuxStruct224 R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : AuxStruct224 ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : aux_sym_9112 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : aux_sym_3127 (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : aux_sym_4874 AuxStruct224 R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (aux_sym_5465 (Bool ⊕ R) w ⊕ Bool × L → F) → aux_sym_7418)

def aux_sym_4874.aux_sym_8859 (J : Type) : J × aux_sym_9112 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def aux_sym_4874.aux_sym_216 (c : J × (Bool ⊕ AuxStruct224) → F) (z : J × L → F) (y : (J × aux_sym_9112 (Bool ⊕ R)) × aux_sym_9070 (Bool ⊕ R) (t + 1) w → F) : aux_sym_7418 :=
  aux_sym_10171 E.e₁ E.e₂ E.e₃ A (aux_sym_135 g M E.e₄ E.e₅ c (aux_sym_1009 g M c n)) (fun p => aux_decl_142 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def aux_sym_4874.aux_sym_9593 (z : (J × (Bool ⊕ AuxStruct224) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : aux_sym_7418 :=
  aux_sym_294 (∀ p, (¬ ∃ a, aux_sym_9920 (E.aux_sym_8859 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.aux_sym_216 g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (aux_sym_9920 (E.aux_sym_8859 J) E.e₇ p))

variable {A}
lemma card_lem_87 (hA : ∀ b, aux_sym_5976 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    aux_sym_5976 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ auxDef_176 M * (n + card (aux_sym_5128 (t + 1) L) + 1) +
      1000 * (s + card (aux_sym_9112 (Bool ⊕ R) × aux_sym_9070 (Bool ⊕ R) (t + 1) w) + card (AuxNs4558 (Bool ⊕ R) k w L) + 1)))
      (E.aux_sym_9593 g M A) := by
  rcases isEmpty_or_nonempty J with aux_sym_5952 | aux_sym_5952
  · exact aux_lem_33111 aux_lem_2250 fun z => by simp [aux_sym_4874.aux_sym_9593, aux_sym_4874.aux_sym_216, aux_sym_10171]
  let ι := (J × (Bool ⊕ AuxStruct224) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := card_prod_lem_3 fun j : J => aux_lem_20789 (κ := ι ⊕ J × aux_sym_5128 (t + 1) L)
    (card_lem_130 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (aux_sym_9920 (E.aux_sym_8859 J) E.e₇ ((j, p.1), p.2))))
  have aux_sym_6388 := card_lem_58 g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := card_lem_107 fun p => aux_sym_8141 (ι := ι) (.aux_sym_353 (.inr p)) (.aux_sym_353 (.inr p)) (.aux_sym_353 (.inr p)) fun a _ _ =>
    (¬ ∃ a, aux_sym_9920 (E.aux_sym_8859 J) E.e₇ a = p) → a = 0
  refine aux_lem_18852 (aux_lem_33111 (zero.mul aux_sym_6388) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma card_le_lem_416 (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    AuxNs6840 i (i + 1) (E.aux_sym_9593 g M A z) ∧ aux_sym_2804 D (E.aux_sym_9593 g M A z) ≤ 2 ^ (card J * (card (AuxNs4558 (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(AuxNs5954.aux_sym_294 _).aux_sym_2.mul (.aux_decl_100 fun _ _ => (card_le_lem_115 _ _ _ A hA ..).1),
    aux_lem_13999.trans (card_prod_le_lem_7 fun _ => (card_le_lem_115 _ _ _ A hA ..).2)⟩

lemma sum_lem_223 (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → aux_sym_7418) :
    ∑ y, G y * (E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) =
      ∑ y, G (auxDef_569 (E.aux_sym_8859 J) E.e₇ y) * (E.aux_sym_216 g M A c z y * aux_sym_7730 y) := by
  simp only [aux_sym_4874.aux_sym_9593, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (aux_sym_294 _), sum_eq_zero_lem_33]
  exact sum_congr rfl fun y _ => by
    change G (auxDef_569 _ _ y) * (E.aux_sym_216 g M A c z (fun p => auxDef_569 _ _ y _) * aux_sym_7730 (auxDef_569 _ _ y)) = _
    simp only [aux_eq_lem_4980, aux_eq_lem_4264]

lemma aux_ne_zero_lem_283 {c z y} (h : E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0) :
    ∃ y₀, y = auxDef_569 (E.aux_sym_8859 J) E.e₇ y₀ ∧ E.aux_sym_216 g M A c z y₀ * aux_sym_7730 y₀ ≠ 0 := by
  rw [aux_sym_4874.aux_sym_9593, mul_assoc] at h
  have e := aux_eq_lem_4447 (y := y) _ _ (aux_lem_23864 (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← aux_eq_lem_4264 (E.aux_sym_8859 J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma aux_lem_6462 (y : (J × aux_sym_9112 (Bool ⊕ R)) × aux_sym_9070 (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    auxDef_569 (E.aux_sym_8859 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact aux_eq_lem_1701 (E.aux_sym_8859 J) E.e₇ y (j, _) r

def aux_sym_5614 (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma aux_eq_lem_12164 (y : (J × aux_sym_9112 (Bool ⊕ R)) × aux_sym_9070 (Bool ⊕ R) (t + 1) w → F) : aux_sym_5614 (auxDef_569 (E.aux_sym_8859 J) E.e₇ y) = aux_sym_4293 y := by
  funext b; simp only [aux_sym_5614, aux_sym_4293, aux_lem_6462]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : AuxStruct6 D i p γ A) {c : J × (Bool ⊕ AuxStruct224) → F} {μ : J → J}
  (hμ : AuxNs3984 c μ)
include hk hn h hμ

theorem card_eq_lem_155 : AuxNs408 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => aux_sym_294 (∀ a b, auxDef_73 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) fun _ y => aux_sym_5614 y := by
  obtain ⟨π, h1, h2⟩ := hμ.aux_decl_290 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (aux_lem_6987 (card_eq_lem_206 E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    aux_decl_142 g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => aux_eq_lem_4920 ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [sum_lem_223, aux_eq_lem_12164, aux_sym_4874.aux_sym_216]

theorem aux_le_lem_3834 (z y) (H : E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * aux_sym_5614 y b := by
  obtain ⟨π, h1, -⟩ := hμ.aux_decl_290 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := aux_ne_zero_lem_283 E g M H
  simp only [aux_eq_lem_12164, aux_lem_6462]
  exact le_of_card_lem_10 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem aux_ne_zero_lem_1180 : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.aux_decl_290 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := ne_zero_of_card_lem E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := aux_ne_zero_lem_283 E g M H
  exact (aux_lem_6462 E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem card_sum_eq_lem_26 (h_step_18614 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    AuxNs200 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (aux_sym_135 g M E.e₄ E.e₅ c (aux_sym_1009 g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (E.aux_sym_9593 g M A (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) := by
  obtain ⟨π, h1, -⟩ := hμ.aux_decl_290 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((card_sum_eq_lem_23 E.e₁ E.e₂ E.e₃ hk h_step_18614 h h1 fun j => α (E.aux_sym_8859 J j)).aux_sym_60 (fun (z : J × L → F) p =>
    aux_decl_142 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [aux_eq_lem_4881]
      split_ifs with t
      exacts [e _ (by simp [(aux_lem_31447 t).2]), rfl]
    · simp only [aux_eq_lem_16370]
      split_ifs with t
      exacts [e _ (by simp [t.2, aux_iff_lem_1527, t]), rfl]
  · have e1 : wt (fun j => α (E.aux_sym_8859 J j)) = wt α := card_equiv (E.aux_sym_8859 J) (by simp)
    rw [e1]
    simp [aux_sym_4874.aux_sym_8859, E.flag]
  · simp only [sum_lem_223, (E.aux_sym_8859 J).surjective.forall, aux_eq_lem_1701, aux_sym_4874.aux_sym_216]

end
end aux_sym_4249.AuxNs385.AuxNs228
