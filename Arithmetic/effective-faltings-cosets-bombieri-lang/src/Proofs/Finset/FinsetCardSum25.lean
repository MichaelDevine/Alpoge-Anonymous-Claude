module

public import Proofs.Matrix.MatrixExpFinsetLe
public import Proofs.General.AuxLemmas135
public import Proofs.Finset.FinsetCardSum28
import Proofs.Finset.FinsetCardSum45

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
def aux_decl_947 {J R T W : Type} [Fintype J] (y : (J × ((Bool × Bool) ⊕ R)) × ((Bool ⊕ T) ⊕ W) → F) (c : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, c)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, c)), .inl (.inl false)) = 1}

def aux_sym_10769 (D i : ℕ) (p : AuxNs841) (x x' w s q C : ℕ) : Prop := ∀ (J AuxStruct224 : Type) [Fintype J] [Fintype AuxStruct224] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card AuxStruct224 ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ aux_sym_9593 : ((J × (Bool ⊕ AuxStruct224) ⊕ J × aux_sym_5109 x' w) ⊕ (J × auxDef_6292 x) × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F) → aux_sym_7418,
  aux_sym_5976 (C * N * (s + w)) aux_sym_9593 ∧ (∀ z, AuxNs6840 i (i + 1) (aux_sym_9593 z) ∧ aux_sym_2804 D (aux_sym_9593 z) ≤ 2 ^ (C * N * (s + w))) ∧
  ∀ c : J × (Bool ⊕ AuxStruct224) → F, aux_sym_1152 (fun j k => c (j, k)) →
    AuxNs408 D i p (2 * N) (N * (x * w)) (fun z : J × aux_sym_5109 x' w → F => aux_sym_294 (∀ a b, auxDef_73 (fun j k => c (j, k)) a b →
      ∀ k, z (a, k) = z (b, k))) (fun z y => aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) (fun _ y => aux_decl_947 y) ∧
    (∀ z y, aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
      ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * aux_decl_947 y b) ∧
    (∃ ρ : J × Bool × Bool → F, ∀ z y, aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
      ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r) ∧
    ∀ α : J × auxDef_6292 x → F, AuxNs200 (fun r : J × aux_sym_5109 x' w => decide (c (r.1, .inl false) = 1))
      (wt (fun j => c (j, .inl true)) * (x' * w / 2 + 2 * w) + N * w / q - wt α * w / 4 +
        (x + 1) * w * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, aux_sym_294 (∀ j, y (j, .inl (.inl true)) = α j) * (aux_sym_9593 (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y)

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

private lemma nonempty_of_card_lem {AuxStruct224 : Type} [Fintype AuxStruct224] {x k τ C w : ℕ} (h1 : card AuxStruct224 ≤ τ) (h2 : 2 * k ≤ τ)
    (h3 : 100 * (x + 1) ≤ C) (h4 : C + 99 * τ ≤ w) :
    Nonempty (AuxNs228.aux_sym_4874 AuxStruct224 (Fin (2 * x + 1)) (Fin (4 * x + 6)) (Fin (τ + C)) k (τ + 1) (k + 1) w) := by
  have emb := fun (A B : Type) [Fintype A] [Fintype B] (h : card A ≤ card B) =>
    (Function.Embedding.nonempty_of_card_le h).some
  exact ⟨emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega), emb _ _ (by simp; omega),
    emb _ _ (by simp; omega),
    (auxDef_9848 _).trans ((Equiv.refl _).sumCongr (Fintype.equivFinOfCardEq (by simp; omega))),
    emb _ _ (by simp; omega), fun _ _ => rfl⟩

private lemma card_le_lem_40 {L : Type} [Fintype L] {x k τ a C w s : ℕ} (hL : card L ≤ x * w) (h2 : 2 * k ≤ τ) (a1 : 1 ≤ a)
    (hC : C = 10 ^ 5 * (x + 1) * a) (aux_sym_3055 : C + 99 * τ ≤ w) :
    card (auxDef_6292 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) + 50 * a * (k + 1 + card (AuxNs228.aux_sym_5128 (τ + 1 + 1) L) + 1) +
      1000 * (s + card (AuxNs228.aux_sym_9112 (Bool ⊕ Fin (2 * x + 1)) × AuxNs228.aux_sym_9070 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) +
        card (AuxNs228.AuxNs4558 (Bool ⊕ Fin (2 * x + 1)) k w L) + 1) ≤ C * (s + w) ∧
    card (AuxNs228.AuxNs4558 (Bool ⊕ Fin (2 * x + 1)) k w L) + 4 * s ≤ C * (s + w) := by
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have aux_sym_8407 : card (AuxNs228.AuxNs4558 (Bool ⊕ Fin (2 * x + 1)) k w L) ≤ 20 * ((x + 1) * w) := by
    have := Nat.mul_le_mul_left x (by omega : 1 ≤ w)
    simp; ring_nf; omega
  have aux_sym_6691 : card (auxDef_6292 x × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w)) ≤ 10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have aux_sym_5404 : card (AuxNs228.aux_sym_9112 (Bool ⊕ Fin (2 * x + 1)) × AuxNs228.aux_sym_9070 (Bool ⊕ Fin (2 * x + 1)) (τ + 1 + 1) w) ≤
      10 * (x + 1) * (3 * w) := by
    rw [Fintype.card_prod]; gcongr <;> simp <;> omega
  have aux_sym_9087 : k + 1 + card (AuxNs228.aux_sym_5128 (τ + 1 + 1) L) + 1 ≤ 2 * ((x + 1) * w) := by
    simp; ring_nf; omega
  have aux_sym_7089 : 1 ≤ (x + 1) * w := Nat.mul_pos x.succ_pos (by omega)
  have aux_sym_4226 := Nat.mul_le_mul_left (50 * a) aux_sym_9087
  have aux_sym_3940 := Nat.mul_le_mul_right ((x + 1) * w) a1
  have h_step_40029 := Nat.mul_le_mul_right s (by omega : 1000 ≤ C)
  have aux_sym_1136 : C * w = 10 ^ 5 * (a * ((x + 1) * w)) := by rw [hC]; ring
  rw [mul_add C, aux_sym_1136]
  constructor <;> linarith

private lemma aux_sym_2102 {U n f N x x' w q : ℕ} (hq : 0 < q) (hx : x' ≤ x) (h1 : 2 * U ≤ n + 2 * f)
    (h2 : q * (x + 3) * f ≤ N) : (U * (x' * w + 3 * w) : ℝ) ≤ n * (x' * w / 2 + 2 * w) + N * w / q := by
  rify at h1 h2 hx
  have a : (f * ((x + 3) * w) : ℝ) ≤ N * w / q := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_right h2 w.cast_nonneg]
  have b := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ x' * w + 3 * w)
  have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx w.cast_nonneg) f.cast_nonneg
  linarith [(by positivity : (0 : ℝ) ≤ n * w)]

theorem transfer (x q : ℕ) (hq : 0 < q) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : AuxNs841) (x' w s : ℕ), x' ≤ x →
    auxDef_251 D i p x x' w s → aux_sym_10769 D i p x x' w s q C := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (x + 3) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * Q * Q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ AuxNs228.auxDef_176 M := ⟨_, rfl⟩
  have a1 : 1 ≤ a := ha ▸ Nat.one_le_two_pow
  obtain ⟨C, hC⟩ : ∃ C, C = 10 ^ 5 * (x + 1) * a := ⟨_, rfl⟩
  refine ⟨C, fun V D i p x' w s hx ⟨A, A1, A2, aux_sym_8971, aux_sym_705, aux_sym_8648⟩ J AuxStruct224 _ _ N k τ h1 h2 h3 h4 h5 => ?_⟩
  have C1 : 10 ^ 5 * (x + 1) ≤ C := hC ▸ Nat.le_mul_of_pos_right _ a1
  have aux_sym_3055 : C + 99 * τ ≤ w := by nlinarith
  have hk := h1.trans h2
  have hn : card J < 2 ^ (k + 1) := by have := Nat.two_pow_pos k; omega
  have hL : card (aux_sym_5109 x' w) ≤ x * w := by simpa using Nat.mul_le_mul_right w hx
  obtain ⟨E⟩ := nonempty_of_card_lem (x := x) h3 h4 (by omega) aux_sym_3055
  obtain ⟨g₀, hg₀⟩ := hM ▸ finset_card_lt_lem_5 (J := J) Q
  let g : ℕ → Equiv.Perm J := fun r => if h : r < M then g₀ ⟨r, h⟩ else 1
  have hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < M, ∃ a ∈ A, g r a ∈ B := fun A B hA hB =>
    let ⟨r, hr⟩ := hg₀ A B hA hB
    ⟨r, r.2, by simpa [g] using hr⟩
  have host : AuxNs228.AuxStruct6 D i p ((x + 1) * w) A := ⟨fun b a θ y h => (aux_sym_8971 b a θ y h).1, fun b a θ y h => (aux_sym_8971 b a θ y h).2,
    aux_sym_705, fun a => (aux_sym_8648 a).mono (le_of_eq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring))⟩
  have size : ∀ m, m ≤ C * (s + w) → card J * m ≤ C * N * (s + w) := fun m hm =>
    (Nat.mul_le_mul h1 hm).trans_eq (by ring)
  obtain ⟨s1, s2⟩ := card_le_lem_40 (s := s) hL h4 a1 hC aux_sym_3055
  refine ⟨E.aux_sym_9593 g M A, aux_lem_18852 (AuxNs228.card_lem_87 E g M A1 hk hn) (size _ (ha ▸ s1)), fun z =>
    (AuxNs228.card_le_lem_416 E g M A2 z).imp_right fun h => h.trans (pow_le_pow_right₀ one_le_two (size _ s2)), fun c aux_sym_6589 => ?_⟩
  obtain ⟨μ, hμ⟩ := AuxNs228.aux_exists_lem_326 aux_sym_6589
  refine ⟨(AuxNs228.card_eq_lem_155 E g M hk hn host hμ).mono (by omega) (Nat.mul_le_mul h1 hL), AuxNs228.aux_le_lem_3834 E g M hk hn host hμ,
    AuxNs228.aux_ne_zero_lem_1180 E g M hk hn host hμ, fun α => (AuxNs228.card_sum_eq_lem_26 E g M hk hn host hμ (by positivity) α).mono ?_⟩
  have := aux_sym_2102 hq hx (hμ.aux_le_lem_2845 (g := g) (D := M) E.e₄ E.e₅ (AuxNs228.aux_sym_1009 g M c (k + 1))) (w := w)
    (hQ ▸ (hμ.aux_sym_3750 hg).trans h1)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  linarith

end
end aux_sym_4249.AuxNs385
