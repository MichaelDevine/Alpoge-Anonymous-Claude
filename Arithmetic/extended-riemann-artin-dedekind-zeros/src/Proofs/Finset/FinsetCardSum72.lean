module

public import Proofs.Finset.ExpFinsetCardLe5
public import Proofs.General.AuxLemmas1412
public import Proofs.Finset.FinsetCardSum73
import Proofs.Finset.FinsetCardSum84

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
variable [Val]

abbrev auxDef_6292 (x : ℕ) := (Bool × Bool) ⊕ Fin (4 * x + 6)
def aux_decl_947 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F)
    (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧
    y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def aux_sym_10769 (D i : ℕ) (p : AuxNs841) (x x' w s q C : ℕ) : Prop :=
  ∀ (J AuxStruct224 : Type) [Fintype J] [Fintype AuxStruct224] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card AuxStruct224 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ aux_sym_9593 : ((J × (Bool ⊕ AuxStruct224) ⊕ J × aux_sym_5109 x' w) ⊕ (J × auxDef_6292 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → aux_sym_7418,
  aux_sym_5976 (C * N * (s + w)) aux_sym_9593 ∧ (∀ z, AuxNs6840 i (i + 1) (aux_sym_9593 z) ∧ aux_sym_2804 D (aux_sym_9593 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ AuxStruct224) → F, aux_sym_1152 (fun j k => c (j, k)) →
    AuxNs408 D i p (2 * N) (N * (x * w))
      (fun z : J × aux_sym_5109 x' w → F => aux_sym_294 (∀ a b, auxDef_73 (fun j k => c (j, k)) a b →
        ∀ k, z (a, k) = z (b, k)))
      (fun z y => aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) (fun _ y => aux_decl_947 y) ∧
    (∀ z y, aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * aux_decl_947 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × auxDef_6292 x → F, AuxNs200 (fun r : J × aux_sym_5109 x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) *
        (aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y)

private def auxDef_9848 (R : Type) : AuxNs228.aux_sym_9112 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ AuxNs228.aux_sym_9112 R where
  toFun
    | .inl b => .inr (.inl b)
    | .inr (s, none) => .inr (.inr (s, none))
    | .inr (s, some (.inl b)) => .inl (s, b)
    | .inr (s, some (.inr r)) => .inr (.inr (s, some r))
  invFun
    | .inl (s, b) => .inr (s, some (.inl b))
    | .inr (.inl b) => .inl b
    | .inr (.inr (s, o)) => .inr (s, o.map .inr)
  left_inv := by rintro (b | ⟨s, _ | b | r⟩) <;> rfl
  right_inv := by rintro (⟨s, b⟩ | b | ⟨s, _ | r⟩) <;> rfl

private lemma nonempty_of_card_lem {AuxStruct224 : Type} [Fintype AuxStruct224] {x k τ C w : ℕ} (h1 : card AuxStruct224 ≤ τ)
    (h2 : 2 * k ≤ τ) (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (AuxNs228.aux_sym_4874 AuxStruct224 (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1)
      w) := by
  have e {α β : Type} [Fintype α] [Fintype β] (h : card α ≤ card β) : α ↪ β :=
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨e (by simp <;> omega), e (by simp <;> omega), e (by simp <;> omega),
    e (by simp <;> omega), e (by simp <;> omega), (auxDef_9848 _).trans ((Equiv.refl _).sumCongr
      (Fintype.equivFinOfCardEq (by simp <;> omega))), e (by simp <;> omega), fun _ _ => rfl⟩

private lemma card_le_lem_40 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w)
    (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a) (hC : C = 10 ^ 5 * (x + 1) * a) (aux_sym_3055 : C + 99 * τ ≤ w) :
    card (auxDef_6292 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) +
      50 * a * (k + 1 + card (AuxNs228.aux_sym_5128 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (AuxNs228.aux_sym_9112 (Bool ⊕ Fin (2 * x + 1)) ×
        AuxNs228.aux_sym_9070 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (AuxNs228.AuxNs4558 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (AuxNs228.AuxNs4558 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have h_step_39768 : 10 ^ 5 * (x + 1) ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ a1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option]
  have h_step_42554 : 4 * x + 10 ≤ 10 * (x + 1) := by omega
  have aux_sym_10729 := Nat.mul_le_mul h_step_42554 (show τ + C + 2 + w ≤ 3 * w by omega)
  have aux_sym_1455 := Nat.mul_le_mul h_step_42554 (show 4 * x + 13 + τ + w ≤ 3 * w by omega)
  have hxw : x ≤ x * w := Nat.le_mul_of_pos_right x (by omega)
  have aux_sym_7296 := Nat.mul_le_mul_left a (show k + 2 * τ + 7 + 2 * card L ≤ 2 * ((x + 1) * w) by linarith)
  have h_step_29593 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  have hCs : 1000 * s ≤ C * s := Nat.mul_le_mul_right s (by omega)
  have hay : (x + 1) * w ≤ a * ((x + 1) * w) := Nat.le_mul_of_pos_left _ a1
  have hy : 1000 ≤ (x + 1) * w := by linarith [Nat.zero_le (x * w)]
  constructor <;> linarith

private lemma aux_sym_2102 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) :
    (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at hq h1 h2 hx
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : (f * (x + 3) * w : ℝ) ≤ N * w / q := by rw [le_div_iff₀ hq]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w),
    (by positivity : (0 : ℝ) ≤ n * w),
    mul_nonneg (by positivity : (0 : ℝ) ≤ f * w) (sub_nonneg.2 hx)]

theorem transfer (x q : ℕ) (hq : 0 < q) :
    ∃ C, ∀ (V : Val) (D i : ℕ) (p : AuxNs841) (x' w s : ℕ), x' ≤ x →
    auxDef_251 D i p x x' w s → aux_sym_10769 D i p x x' w s q C := by
  obtain ⟨C, hC⟩ : ∃ C,
      C = 10 ^ 5 * (x + 1) * 2 ^ AuxNs228.auxDef_176 (2 * (q * (x + 3)) * (q * (x + 3))) := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, hA1, hA2, aux_sym_5044, aux_sym_9466, aux_sym_1810⟩ J AuxStruct224 _ _ N k τ aux_sym_5952 hN hK hk hw => ?_⟩
  have a1 : 1 ≤ 2 ^ AuxNs228.auxDef_176 (2 * (q * (x + 3)) * (q * (x + 3))) := Nat.one_le_two_pow
  have aux_sym_9197 : 100 * (x + 1) ≤ C := by rw [hC]; nlinarith
  have aux_sym_3055 : C + 99 * τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 99 ≤ C by omega)]
  obtain ⟨E⟩ := nonempty_of_card_lem (x := x) hK hk aux_sym_9197 aux_sym_3055
  obtain ⟨g, hg⟩ := finset_card_lt_lem_5 (J := J) (q * (x + 3))
  let g' : ℕ → Equiv.Perm J := fun r =>
    if h : r < 2 * (q * (x + 3)) * (q * (x + 3)) then g ⟨r, h⟩ else 1
  have hg' : ∀ A B : Finset J, card J < q * (x + 3) * #A → card J < q * (x + 3) * #B →
      ∃ r < 2 * (q * (x + 3)) * (q * (x + 3)), ∃ a ∈ A, g' r a ∈ B := fun A B h1 h2 => by
    obtain ⟨r, a, ha, hb⟩ := hg A B h1 h2
    exact ⟨r, r.2, a, ha, by simpa [g', r.2] using hb⟩
  have hk' : card J ≤ 2 ^ k := aux_sym_5952.trans hN
  have hn : card J < 2 ^ (k + 1) := hk'.trans_lt (Nat.pow_lt_pow_right one_lt_two k.lt_succ_self)
  have eL : (card (aux_sym_5109 x' w) : ℝ) = x' * w := by simp [aux_sym_5109]
  have hL : card (aux_sym_5109 x' w) ≤ x * w := by simpa [aux_sym_5109] using Nat.mul_le_mul_right w hx
  have hH : AuxNs228.AuxStruct6 D i p ((x + 1) * w : ℝ) A := ⟨fun b a θ y h => (aux_sym_5044 b a θ y h).1,
    fun b a θ y h => (aux_sym_5044 b a θ y h).2, aux_sym_9466, fun a => (aux_sym_1810 a).mono (by rw [eL]; linarith)⟩
  obtain ⟨hs1, aux_sym_4074⟩ := card_le_lem_40 (s := s) hL hk a1 hC aux_sym_3055
  refine ⟨E.aux_sym_9593 g' _ A, (AuxNs228.card_lem_87 E g' _ hA1 hk' hn).mono
    ((Nat.mul_le_mul aux_sym_5952 hs1).trans_eq (by ring)) fun _ => rfl, fun z => ?_, fun c hc => ?_⟩
  · exact (AuxNs228.card_le_lem_416 E g' _ hA2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul aux_sym_5952 aux_sym_4074).trans_eq (by ring)))
  obtain ⟨μ, hμ⟩ := AuxNs228.aux_exists_lem_326 hc
  refine ⟨(AuxNs228.card_eq_lem_155 E g' _ hk' hn hH hμ).mono (by omega) (Nat.mul_le_mul aux_sym_5952 hL),
    AuxNs228.aux_le_lem_3834 E g' _ hk' hn hH hμ, AuxNs228.aux_ne_zero_lem_1180 E g' _ hk' hn hH hμ, fun α => ?_⟩
  refine (AuxNs228.card_sum_eq_lem_26 E g' _ hk' hn hH hμ (by positivity) α).mono ?_
  have := aux_sym_2102 (w := w) hq hx
    (hμ.aux_le_lem_2845 E.e₄ E.e₅ (AuxNs228.aux_sym_1009 g' (2 * (q * (x + 3)) * (q * (x + 3))) c (k + 1)))
    ((hμ.aux_sym_3750 (g := g') hg').trans aux_sym_5952)
  rw [eL]; linarith

end
end aux_sym_4249.AuxNs385
