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

lemma aux_eq_zero_lem_1757 (i : ℕ) : aux_sym_303 T i + aux_sym_303 T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def auxDef_2630 (c : zmodDef T → ℕ) : ℕ → zmodDef T → ℕ
  | 0, g => c g
  | i + 1, g => auxDef_2630 c i g + auxDef_2630 c i (g + aux_sym_303 T i)

variable {c : zmodDef T → ℕ} {m : ℕ}

lemma aux_le_lem_5111 (h : ∀ g, c g ≤ m) : ∀ i g, auxDef_2630 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [auxDef_2630] using h g
  | i + 1, g => by
    rw [auxDef_2630, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (aux_le_lem_5111 h i g) (aux_le_lem_5111 h i _)

lemma sum_eq_lem_694 : ∀ i, ∑ g, auxDef_2630 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [auxDef_2630]
  | i + 1 => by
    simp only [auxDef_2630, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (aux_sym_303 T i)) (fun x => auxDef_2630 c i (x + aux_sym_303 T i)) (auxDef_2630 c i)
      fun _ => rfl, sum_eq_lem_694 i]
    ring

lemma aux_lt_lem_589 : ∀ i j, j < i → ∀ g, auxDef_2630 c i (g + aux_sym_303 T j) = auxDef_2630 c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [auxDef_2630, auxDef_2630, add_assoc, aux_eq_zero_lem_1757, add_zero, add_comm]
    · rw [auxDef_2630, auxDef_2630, aux_lt_lem_589 i j h, add_right_comm, aux_lt_lem_589 i j h]

lemma aux_eq_lem_9236 (h : ∀ j < T, ∀ g, c (g + aux_sym_303 T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = aux_sym_303 T i := by
    funext j
    simp [aux_sym_303, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @aux_lem_24965 Val.aux_sym_209 T (fun g => aux_sym_294 (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [aux_sym_294] using this

lemma sum_eq_lem_162 (g) : auxDef_2630 c T g = ∑ g, c g := by
  have hc := aux_eq_lem_9236 (c := auxDef_2630 c T) (fun j hj g => aux_lt_lem_589 T j hj g)
  have := sum_eq_lem_694 (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [zmodDef] using this

lemma aux_iff_lem_889 (r : zmodDef T → Fin (T + 1) → ℕ) : (∀ g i, r g i = auxDef_2630 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + aux_sym_303 T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, auxDef_2630], fun i => by simp [h, auxDef_2630]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [auxDef_2630] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [auxDef_2630]

variable [Val] {ι J : Type} [Fintype J]

lemma card_sum_le_lem_72 {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (aux_sym_5952 : card J ≤ 2 ^ T) : AuxNs5964 (100 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : zmodDef T × (ι ⊕ B) → F) (h : zmodDef T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (zmodDef T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, aux_sym_9419 fun y : zmodDef T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : aux_sym_9419 fun _ : zmodDef T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : aux_sym_9419 fun y : zmodDef T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := aux_decl_297 (a := fun y : zmodDef T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := card_lem_107 (p := fun (i : Fin T) (y : zmodDef T × (ι ⊕ B) → F) =>
      aux_sym_8261 (R y 0 i.succ) = aux_sym_8261 (R y 0 i.castSucc) + aux_sym_8261 (R y (aux_sym_303 T i) i.castSucc) + (0 : F).val)
    fun i => aux_eq_lem_3576 w (hR 0 i.castSucc) (hR (aux_sym_303 T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := ZmodFinsetNs5.aux_iff_lem_1013 w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => aux_sym_7789 w σ)
    (hR 0 (Fin.last T)) (fun i => hK (aux_sym_7789 w σ i)) (hK 1) (hK 1)
  have hS := sum_lem_71 (B := B) (aux_lem_20457 (T := T) (aux_lem_26413 h1 (aux_lem_26413 h2 h3)))
  refine aux_lem_11290 hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [prod_eq_lem_128, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      aux_sym_845 hσ]
    set c : zmodDef T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : auxDef_2630 c i g < 2 ^ w := by
      refine (aux_le_lem_5111 (m := card J) (fun g => aux_sym_6537 _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) aux_sym_5952
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine ZmodFinsetNs5.sum_eq_lem_914 (fun g (p : B) => aux_sym_7789 w (auxDef_2630 c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (aux_iff_lem_889 (c := c) fun g i => aux_sym_8261 fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (aux_sym_4108 (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, sum_eq_lem_162] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : aux_sym_8261 (aux_sym_7789 w (auxDef_2630 c i g)) = auxDef_2630 c i g := aux_sym_845 (hf i g)
      have e := (aux_iff_lem_889 _).1 hr g
      have hl : aux_sym_8261 (aux_sym_7789 w (auxDef_2630 c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, sum_eq_lem_162]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma aux_sym_3816 {a : (ι → F) → J → F} (ha : ∀ j, aux_sym_9419 (a · j)) (σ : ℕ) (aux_sym_5952 : card J ≤ 2 ^ T) :
    AuxNs5964 (100 * (card J + (T + 1) ^ 2)) fun x : zmodDef T → ι → F => aux_sym_294 (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact card_sum_le_lem_72 ha hσ aux_sym_5952
  refine aux_lem_11290 (aux_lem_20457 (T := T) (aux_lem_2250 (ι := zmodDef T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, aux_eq_lem_2840]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : zmodDef T, card J := sum_le_sum fun g _ => aux_sym_6537 _
    _ = 2 ^ T * card J := by simp [zmodDef]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ aux_sym_5952
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end AuxNs32
end
end aux_sym_4249.AuxNs385
