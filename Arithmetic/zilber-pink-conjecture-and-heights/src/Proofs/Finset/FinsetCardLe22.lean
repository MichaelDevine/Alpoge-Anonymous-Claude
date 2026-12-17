module
public import Proofs.Finset.FinsetCardOption87
public import Proofs.Finset.FinsetCardSumEq22

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs57
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
noncomputable section

lemma aux_le_lem_7686 {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma aux_lem_12239 {K x C C₀ C₀' β w h aux_sym_4937 : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ aux_sym_4937)
    (h1 : 256 * C * h ≤ C₀ * (aux_sym_4937 * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (auxDef_6937 K (x + 1) C₀ C₀' β w).AuxNs1035 h (C * aux_sym_4937) (aux_sym_4937 / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ aux_sym_4937 := hC.trans hN
  have hσ := aux_le_lem_7686 (a := aux_sym_4937) (b := 8 * (x + 2)) (by omega) hx
  have h_step_27643 : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have aux_sym_9197 : 16 ≤ C := by omega
  have aux_sym_9176 : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have h_step_35525 : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := aux_le_lem_7686 (a := C₀ * w) (b := 32) (by norm_num) aux_sym_9176
  have aux_sym_5944 := aux_le_lem_7686 (a := C₀' * w) (b := 32) (by norm_num) h_step_35525
  simp only [AuxNs841.AuxNs1035, auxDef_6937]
  generalize aux_sym_4937 / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at aux_sym_5944 ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * aux_sym_4937)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * aux_sym_4937)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * aux_sym_4937) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * aux_sym_4937) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (aux_sym_4937 * w) + C₀ * aux_sym_4937 * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * aux_sym_4937) = 512 * C ^ 2 * aux_sym_4937 := by ring
            _ ≤ C₀ * aux_sym_4937 := Nat.mul_le_mul_right aux_sym_4937 h2
            _ ≤ C₀ * aux_sym_4937 * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * aux_sym_4937 * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have aux_sym_3185 : C ^ 2 * ((C₀ + β) * w * aux_sym_4937) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * aux_sym_4937)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * aux_sym_4937)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * aux_sym_4937) := by ring
          _ ≤ C₀' * (w * aux_sym_4937) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * aux_sym_4937 := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul aux_sym_5944 hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * aux_sym_4937)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * aux_sym_4937))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * aux_sym_4937) := by ring
        _ ≤ (C₀ + β) * w * aux_sym_4937 + 4 * (x + 1) * C * ((C₀ + β) * w * aux_sym_4937) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (aux_sym_4937 * w) := h1
            _ ≤ (C₀ + β) * (aux_sym_4937 * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * aux_sym_4937 := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * aux_sym_4937) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * aux_sym_4937) := Nat.mul_le_mul_right _ h_step_27643
        _ ≤ 4 * (Z * σ) := aux_sym_3185
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma aux_lem_29913 [Val] {D i x w s s' : ℕ} {p : AuxNs841} (h : sumProdDef_10 D i p x w s) (e : s ≤ s') : sumProdDef_10 D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => aux_lem_18852 (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma of_card_lem_79 [Val] {T : ℕ} {Q J AuxStruct224 Kv h_step_41137 : Type} [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv] [Fintype h_step_41137]
    {aux_sym_2504 : Frame} {h i : ℕ} {p : AuxNs6451} (aux_sym_6589 : card Kv ≤ card h_step_41137)
    (H : Box aux_sym_2504 h i p (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := h_step_41137))) :
    Box aux_sym_2504 h i p (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le aux_sym_6589
  let r : (Q × J × ((Bool ⊕ AuxStruct224) ⊕ Kv) → F) → Q × J × ((Bool ⊕ AuxStruct224) ⊕ h_step_41137) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, aux_sym_9419 (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (AuxNs5492.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : AuxNs6451) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [prodDef_5]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [aux_sym_7730]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma aux_le_lem_10567 (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @aux_le_lem_5087 Val.aux_sym_209 (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have aux_sym_799 : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht aux_sym_799
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma aux_le_lem_4 {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma aux_lem_13769 {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have aux_sym_2616 := Nat.mul_le_mul_left (W * N * E) hs1
  have aux_sym_9157 := Nat.mul_le_mul_left (W * N * B) hs
  have aux_sym_3991 := Nat.mul_le_mul_left (W * N) hs
  have aux_sym_2362 := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end aux_sym_4249.AuxNs385.AuxNs57
