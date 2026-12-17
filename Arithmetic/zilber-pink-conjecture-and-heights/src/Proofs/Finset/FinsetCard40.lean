module

public import Proofs.Finset.FinsetCardSumDefs4
public import Proofs.Finset.FinsetCardSum78
import Proofs.Finset.FinsetCardOption82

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
attribute [local instance] Val.aux_sym_209
open AuxNs3241

theorem card_lem_9 (T k : ℕ) (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J] [Fintype AuxStruct224] [Fintype Kv]
    (aux_sym_5952 : card J ≤ 2 ^ k) :
    AuxNs5492 (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (prodDef_5 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (prodDef_32 (Q := Q) (J := J) (AuxStruct224 := Unit ⊕ AuxStruct224) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := card_sum_le_lem_9 (AuxStruct224 := AuxStruct224) (Kv := Kv) aux_sym_5952
  exact ((AuxNs2685.aux_decl_100 Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.aux_sym_9419.aux_sym_353 _, e⟩).prod_lem_15
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma aux_le_lem_3865 {G β L n d b τ₁ τ₂ : ℕ} (aux_sym_4746 : 0 < G) (h_step_31829 : 0 < β) (n0 : 0 < n)
    (h_step_43083 : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at h_step_43083)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_step_31829
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have aux_sym_5336 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have aux_sym_5555 : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have aux_sym_3657 : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have aux_sym_9236 : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add aux_sym_5336 aux_sym_5555),
    Nat.mul_le_mul_left L (add_le_add aux_sym_3657 aux_sym_9236), Nat.mul_le_mul_left L P]

theorem card_lem_138 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J AuxStruct224 Kv : Type) [Fintype Q] [Fintype J]
    [Fintype AuxStruct224] [Fintype Kv] (aux_sym_4746 : 0 < G) (h_step_31829 : 0 < β) (aux_sym_9577 : 0 < B) (aux_sym_5952 : card J ≤ G * B * β)
    (aux_sym_6589 : card AuxStruct224 + card Kv + 1 ≤ L * d) (hb : L * d + card AuxStruct224 + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    AuxNs5492 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (prodDef_32 (T := T) (Q := Q) (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv))
      (both
        (prodDef_5 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (AuxStruct224 := Fin τ₁) (Kv := Fin b))
        (prodDef_5 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (AuxStruct224 := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have aux_sym_6869 := aux_le_lem_3865 (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) aux_sym_4746 h_step_31829
    (by omega) (by omega) (by omega)
  have H := ((of_card_lem_46 (J := J) (AuxStruct224 := AuxStruct224) (Kv := Kv) (L := L) (B := B) (aux_lem_13936 b d h1)
    (aux_lem_13936 ((β + 1) * b) d h2) aux_sym_5952 (by omega) (by omega) hn).aux_decl_100 Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.aux_sym_9419.aux_sym_353 _)
    (g' := aux_sym_352
      (aux_decl_615 (Q × Fin L × Fin (G + 1))
        (aux_sym_7730 (J := Fin (2 * (n * (β + 1)))) (AuxStruct224 := Fin τ₁) (Kv := Fin b)))
      (aux_decl_615 (Q × Fin L)
        (aux_sym_7730 (J := Fin (2 * ((G + 1) * n))) (AuxStruct224 := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [aux_decl_615, aux_sym_352, prod_mul_distrib, Fintype.prod_prod_type]
  refine AuxNs5492.mono ?_ ((Nat.mul_le_mul_left (card Q) aux_sym_6869.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) aux_sym_6869.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.prod_lem_15 T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, prodDef_5, aux_sym_352, aux_decl_615, prod_mul_distrib])⟩

end
end aux_sym_4249.AuxNs385
