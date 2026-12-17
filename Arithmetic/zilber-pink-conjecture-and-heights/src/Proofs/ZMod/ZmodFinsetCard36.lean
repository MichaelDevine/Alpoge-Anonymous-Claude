module
public import Proofs.ZMod.ZmodFinset5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {p n H N' : ℕ} {v : ℤ}

def zmodDef_114 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def zmodDef_31 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (zmodDef_114 p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - zmodDef_114 p n e R) / p

def zmodDef_296 (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  zmodDef_114 p n e R - v * zmodDef_31 p n e y R R'

def zmodDef_300 (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    auxDef_9358 H N' :=
  auxDef_13086 H N' (zmodDef_296 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (zmodDef_296 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (zmodDef_296 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + zmodDef_31 p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def zmodDef_258 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : auxDef_9358 H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((aux_sym_2083 v x : ZMod (p ^ (n + 1))), (auxDef_6355 x : ZMod (p ^ n)),
    auxDef_10426 _ ((aux_sym_2083 v x).toNat / p ^ (n + 1)), auxDef_10426 _ ((aux_sym_2083 (v + p) x).toNat / p ^ (n + 1)))

def auxDef_9807 (p n H N' : ℕ) (v : ℤ) (x : auxDef_9358 H N') : Prop :=
  0 ≤ aux_sym_2083 v x ∧ aux_sym_2083 v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ aux_sym_2083 (v + p) x ∧ aux_sym_2083 (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem aux_eq_lem_5684 (x : auxDef_9358 H N') : aux_sym_2083 (v + p) x = aux_sym_2083 v x + p * auxDef_6355 x := by
  unfold aux_sym_2083
  ring

theorem zmod_eq_lem_113 [NeZero p] (x : auxDef_9358 H N') :
    ((aux_sym_2083 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((auxDef_6355 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (aux_sym_2083 (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [zmod_eq_lem_248 rfl, aux_eq_lem_5684]
  push_cast
  ring

theorem aux_eq_lem_4353 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : auxDef_9358 H N'}
    (hx : auxDef_9807 p n H N' v x) : zmodDef_300 p n H N' v (zmodDef_258 p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : zmodDef_114 p n (aux_sym_2083 v x : ZMod (p ^ (n + 1)))
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 v x).toNat / p ^ (n + 1))).val = aux_sym_2083 v x :=
    zmod_eq_lem_239 h0 h1
  have e2 : zmodDef_114 p n ((aux_sym_2083 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((auxDef_6355 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 (v + p) x).toNat / p ^ (n + 1))).val = aux_sym_2083 (v + p) x := by
    rw [zmod_eq_lem_113]
    exact zmod_eq_lem_239 h2 h3
  have hY : zmodDef_31 p n (aux_sym_2083 v x : ZMod (p ^ (n + 1))) (auxDef_6355 x : ZMod (p ^ n))
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 v x).toNat / p ^ (n + 1))).val
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 (v + p) x).toNat / p ^ (n + 1))).val = auxDef_6355 x := by
    unfold zmodDef_31
    rw [e1, e2, aux_eq_lem_5684, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : zmodDef_296 p n v (aux_sym_2083 v x : ZMod (p ^ (n + 1))) (auxDef_6355 x : ZMod (p ^ n))
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 v x).toNat / p ^ (n + 1))).val
      (auxDef_10426 (H * N' / p ^ (n + 1)) ((aux_sym_2083 (v + p) x).toNat / p ^ (n + 1))).val = auxDef_5674 x := by
    unfold zmodDef_296
    rw [hY, e1]
    unfold aux_sym_2083
    ring
  unfold zmodDef_300 zmodDef_258
  dsimp only
  rw [hU, hY]
  exact aux_eq_lem_6844 hH x

theorem zmod_eq_lem_249 [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    zmodDef_240 p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using zmod_eq_lem_126 (p := p) (n := n) m

def zmodDef_232 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : auxDef_9358 H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((aux_sym_2083 v x : ZMod (p ^ n)), (auxDef_6355 x : ZMod (p ^ n))), (((aux_sym_2083 v x).toNat / p ^ n : ℕ) : ZMod p),
    auxDef_10426 _ ((aux_sym_2083 v x).toNat / p ^ (n + 1)), auxDef_10426 _ ((aux_sym_2083 (v + p) x).toNat / p ^ (n + 1)))

theorem zmod_eq_lem_154 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : auxDef_9358 H N'} (h0 : 0 ≤ aux_sym_2083 v x) :
    zmodDef_240 p n (zmodDef_232 p n H N' v x).1.1 (zmodDef_232 p n H N' v x).2.1 = (aux_sym_2083 v x : ZMod (p ^ (n + 1))) :=
  zmod_eq_lem_249 h0

theorem aux_lem_9198 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (zmodDef_232 p n H N' v) {x | auxDef_9807 p n H N' v x} := by
  have key : ∀ x, auxDef_9807 p n H N' v x → zmodDef_300 p n H N' v
      (zmodDef_240 p n (zmodDef_232 p n H N' v x).1.1 (zmodDef_232 p n H N' v x).2.1, (zmodDef_232 p n H N' v x).1.2,
        (zmodDef_232 p n H N' v x).2.2.1, (zmodDef_232 p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [zmod_eq_lem_154 hx.1]
    exact aux_eq_lem_4353 hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem aux_ne_lem_50 {q q' l l' : ℕ} (h : l ≠ l') : aux_sym_225 q l ≠ aux_sym_225 q' l' := by
  intro e
  have e' := congrArg (fun m : aux_sym_247 => m.2) e
  simp only [aux_sym_225] at e'
  exact h e'

theorem card_eq_lem_109 (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (auxDef_9358 H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (finsetDef_292 H N') (fun m => AuxClass.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨aux_ne_lem_50 (by omega), aux_ne_lem_50 (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact aux_ne_lem_50 (by omega)),
    Finset.prod_singleton, aux_eq_lem_10435 hH, aux_eq_lem_10435 hN, aux_eq_lem_10435 hN]

theorem zmod_card_le_lem_8 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (auxDef_9358 H N') := by
  rw [card_eq_lem_109 hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h_step_36346 : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left h_step_36346 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end aux_sym_9833
