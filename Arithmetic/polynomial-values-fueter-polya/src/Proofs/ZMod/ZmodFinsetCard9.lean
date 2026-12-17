module

public import Proofs.ZMod.ZmodLogFinsetEq

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
namespace AuxNs32
variable {T : ℕ}

def aux_sym_303 (T i : ℕ) : zmodDef T := fun j => if j.1 = i then 1 else 0

lemma aux_eq_zero_lem_1757 (i : ℕ) : aux_sym_303 T i + aux_sym_303 T i = 0 := funext fun _ => CharTwo.add_self_eq_zero _

def auxDef_2630 (c : zmodDef T → ℕ) : ℕ → zmodDef T → ℕ
  | 0, g => c g
  | i + 1, g => auxDef_2630 c i g + auxDef_2630 c i (g + aux_sym_303 T i)

variable {c : zmodDef T → ℕ} {m : ℕ}

lemma aux_le_lem_5111 (h : ∀ g, c g ≤ m) : ∀ i g, auxDef_2630 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [auxDef_2630] using h g
  | i + 1, g => by
    have h1 := aux_le_lem_5111 h i g
    have h2 := aux_le_lem_5111 h i (g + aux_sym_303 T i)
    rw [auxDef_2630, pow_succ, mul_right_comm]; omega

lemma sum_eq_lem_694 : ∀ i, ∑ g, auxDef_2630 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [auxDef_2630]
  | i + 1 => by
    have : ∑ g, auxDef_2630 c i (g + aux_sym_303 T i) = ∑ g, auxDef_2630 c i g :=
      Equiv.sum_comp (Equiv.addRight (aux_sym_303 T i)) (auxDef_2630 c i)
    simp only [auxDef_2630, sum_add_distrib, this, sum_eq_lem_694 i]; ring

lemma aux_lt_lem_589 : ∀ i j, j < i → ∀ g, auxDef_2630 c i (g + aux_sym_303 T j) = auxDef_2630 c i g
  | i + 1, j, h, g => by
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl | l
    · rw [auxDef_2630, auxDef_2630, add_assoc, aux_eq_zero_lem_1757, add_zero, add_comm]
    · rw [auxDef_2630, auxDef_2630, add_right_comm, aux_lt_lem_589 i j l, aux_lt_lem_589 i j l]

lemma aux_eq_lem_9236 (h : ∀ j < T, ∀ g, c (g + aux_sym_303 T j) = c g) (g) : c g = c 0 := by
  have : ∀ S : Finset (Fin T), c (∑ i ∈ S, Pi.single i (g i)) = c 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : (Pi.single a 1 : zmodDef T) = aux_sym_303 T a := funext fun j => by simp [aux_sym_303, Pi.single_apply, Fin.ext_iff]
      rw [sum_insert ha, add_comm, ← ih]
      rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (g a) with k | k <;> simp [k, e, h a a.2]
  simpa [univ_sum_single] using this univ

lemma sum_eq_lem_162 (g) : auxDef_2630 c T g = ∑ g, c g := by
  have k := aux_eq_lem_9236 (aux_lt_lem_589 (c := c) T)
  have := sum_eq_lem_694 (c := c) T
  simp only [k, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at this
  rw [k]; exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma aux_iff_lem_889 (r : zmodDef T → Fin (T + 1) → ℕ) : (∀ g i, r g i = auxDef_2630 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + aux_sym_303 T i) i.castSucc := by
  refine ⟨fun h g => ⟨h g 0, fun i => by rw [h, h, h]; rfl⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => exact (h g).1
  | succ i ih => rw [(h g).2, ih, ih]; rfl

variable [Val] {ι J : Type} [Fintype J]

lemma card_sum_le_lem_72 {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (aux_sym_5952 : card J ≤ 2 ^ T) : AuxNs5964 (100 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) := by
  let B := Fin (T + 1) × Fin (2 * T + 1)
  have v : ∀ g i k, aux_sym_9419 fun x : zmodDef T × (ι ⊕ B) → F => x (g, .inr (i, k)) := fun _ _ _ => aux_sym_9419.aux_sym_353 _
  have : Nonempty (zmodDef T × (ι ⊕ B)) := ⟨0, .inr (0, 0)⟩
  refine aux_lem_11290 (sum_lem_71 (aux_lem_20457 (aux_lem_26413 (aux_lem_26413 (aux_decl_297 (fun j => (ha j).aux_sym_9758 fun i => (0, .inl i)) (v 0 0))
    (card_lem_107 fun i : Fin T => aux_eq_lem_3576 _ (v 0 i.castSucc) (v (aux_sym_303 T i) i.castSucc) (v 0 i.succ) (aux_sym_9419.const 0)))
    (ZmodFinsetNs5.aux_iff_lem_1013 _ (v 0 (.last T)) (fun k => aux_sym_9419.const (aux_sym_7789 (2 * T + 1) σ k)) (aux_sym_9419.const 1) (aux_sym_9419.const 1)))))
    (by simp [B]; nlinarith [Nat.zero_le (T ^ 2)]) fun x => ?_
  have hlt : ∀ (i : Fin (T + 1)) g, auxDef_2630 (fun g => wt (a (x g))) i g < 2 ^ (2 * T + 1) := fun i g =>
    calc _ ≤ 2 ^ i.1 * 2 ^ T := aux_le_lem_5111 (fun g => (aux_sym_6537 _).trans aux_sym_5952) i g
      _ < _ := by rw [← pow_add]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
  simp only [prod_eq_lem_128, add_zero, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, and_true, true_iff, aux_sym_845 hσ,
    ← le_iff_lt_or_eq]
  refine (ZmodFinsetNs5.sum_eq_lem_914 (fun g p => aux_sym_7789 _ (auxDef_2630 (fun g => wt (a (x g))) p.1 g) p.2) fun b => ?_).symm
  rw [forall_and, ← aux_iff_lem_889 (c := fun g => wt (a (x g))) fun g i => aux_sym_8261 fun k => b g (i, k)]
  refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (aux_sym_4108 (h g p.1)) p.2, ?_⟩).trans
    (and_congr_right ?_)
  · rintro rfl g i
    exact aux_sym_845 (hlt i g)
  · rintro rfl
    simp only [aux_sym_845 (hlt _ _)]
    simp only [Fin.val_last, sum_eq_lem_162, forall_const]

lemma aux_sym_3816 {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (σ : ℕ) (aux_sym_5952 : card J ≤ 2 ^ T) :
    AuxNs5964 (100 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F => aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) := by
  rcases lt_or_ge σ (2 ^ (2 * T + 1)) with h | h
  · exact card_sum_le_lem_72 ha h aux_sym_5952
  refine aux_lem_11290 (aux_sym_267.loc aux_lem_2250) le_rfl fun x => ?_
  rw [prod_const_one, aux_eq_lem_2840]
  calc _ ≤ #univ * 2 ^ T := sum_le_card_nsmul _ _ _ fun g _ => (aux_sym_6537 _).trans aux_sym_5952
    _ ≤ 2 ^ (2 * T + 1) := by simp [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ σ := h

end AuxNs32
end
end aux_sym_4249.AuxNs385
