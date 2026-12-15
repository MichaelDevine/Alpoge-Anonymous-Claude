module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1906

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p n H N' : ℕ} {v : ℤ}

def zmodZmodDef_124 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def zmodZmodDef_40 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (zmodZmodDef_124 p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - zmodZmodDef_124 p n e R) / p

def zmodZmodDef_268 (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  zmodZmodDef_124 p n e R - v * zmodZmodDef_40 p n e y R R'

def zmodDef_398 (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    CoreArithmeticStruct342 H N' :=
  coreArithmeticDef_2698 H N' (zmodZmodDef_268 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (zmodZmodDef_268 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (zmodZmodDef_268 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + zmodZmodDef_40 p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def zmodDef_354 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : CoreArithmeticStruct342 H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))), (coreArithmeticDef_1340 x : ZMod (p ^ n)),
    IsCombinatoricsGraphLtPred22 _ ((IsCoreArithmeticLePred80 v x).toNat / p ^ (n + 1)), IsCombinatoricsGraphLtPred22 _ ((IsCoreArithmeticLePred80 (v + p) x).toNat / p ^ (n + 1)))

def IsCoreArithmeticLePred356 (p n H N' : ℕ) (v : ℤ) (x : CoreArithmeticStruct342 H N') : Prop :=
  0 ≤ IsCoreArithmeticLePred80 v x ∧ IsCoreArithmeticLePred80 v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ IsCoreArithmeticLePred80 (v + p) x ∧ IsCoreArithmeticLePred80 (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem zmod_eq_lem_402 (x : CoreArithmeticStruct342 H N') : IsCoreArithmeticLePred80 (v + p) x = IsCoreArithmeticLePred80 v x + p * coreArithmeticDef_1340 x := by
  unfold IsCoreArithmeticLePred80
  ring

theorem zmod_eq_lem_500 [NeZero p] (x : CoreArithmeticStruct342 H N') :
    ((IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((coreArithmeticDef_1340 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (IsCoreArithmeticLePred80 (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [zmod_eq_lem_1104 rfl, zmod_eq_lem_402]
  push_cast
  ring

theorem core_arithmetic_eq_lem_6646 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : CoreArithmeticStruct342 H N'}
    (hx : IsCoreArithmeticLePred356 p n H N' v x) : zmodDef_398 p n H N' v (zmodDef_354 p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : zmodZmodDef_124 p n (IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1)))
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 v x).toNat / p ^ (n + 1))).val = IsCoreArithmeticLePred80 v x :=
    zmod_eq_lem_1070 h0 h1
  have e2 : zmodZmodDef_124 p n ((IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((coreArithmeticDef_1340 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 (v + p) x).toNat / p ^ (n + 1))).val = IsCoreArithmeticLePred80 (v + p) x := by
    rw [zmod_eq_lem_500]
    exact zmod_eq_lem_1070 h2 h3
  have hY : zmodZmodDef_40 p n (IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))) (coreArithmeticDef_1340 x : ZMod (p ^ n))
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 v x).toNat / p ^ (n + 1))).val
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 (v + p) x).toNat / p ^ (n + 1))).val = coreArithmeticDef_1340 x := by
    unfold zmodZmodDef_40
    rw [e1, e2, zmod_eq_lem_402, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : zmodZmodDef_268 p n v (IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))) (coreArithmeticDef_1340 x : ZMod (p ^ n))
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 v x).toNat / p ^ (n + 1))).val
      (IsCombinatoricsGraphLtPred22 (H * N' / p ^ (n + 1)) ((IsCoreArithmeticLePred80 (v + p) x).toNat / p ^ (n + 1))).val = coreArithmeticDef_1178 x := by
    unfold zmodZmodDef_268
    rw [hY, e1]
    unfold IsCoreArithmeticLePred80
    ring
  unfold zmodDef_398 zmodDef_354
  dsimp only
  rw [hU, hY]
  exact core_arithmetic_eq_lem_10642 hH x

theorem zmod_eq_lem_1106 [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    IsPrimeZmodZmodLePred p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using zmod_eq_lem_556 (p := p) (n := n) m

def zmodDef_316 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : CoreArithmeticStruct342 H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((IsCoreArithmeticLePred80 v x : ZMod (p ^ n)), (coreArithmeticDef_1340 x : ZMod (p ^ n))), (((IsCoreArithmeticLePred80 v x).toNat / p ^ n : ℕ) : ZMod p),
    IsCombinatoricsGraphLtPred22 _ ((IsCoreArithmeticLePred80 v x).toNat / p ^ (n + 1)), IsCombinatoricsGraphLtPred22 _ ((IsCoreArithmeticLePred80 (v + p) x).toNat / p ^ (n + 1)))

theorem zmod_eq_lem_684 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : CoreArithmeticStruct342 H N'} (h0 : 0 ≤ IsCoreArithmeticLePred80 v x) :
    IsPrimeZmodZmodLePred p n (zmodDef_316 p n H N' v x).1.1 (zmodDef_316 p n H N' v x).2.1 = (IsCoreArithmeticLePred80 v x : ZMod (p ^ (n + 1))) :=
  zmod_eq_lem_1106 h0

theorem abs_prop_lem_26 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (zmodDef_316 p n H N' v) {x | IsCoreArithmeticLePred356 p n H N' v x} := by
  have key : ∀ x, IsCoreArithmeticLePred356 p n H N' v x → zmodDef_398 p n H N' v
      (IsPrimeZmodZmodLePred p n (zmodDef_316 p n H N' v x).1.1 (zmodDef_316 p n H N' v x).2.1, (zmodDef_316 p n H N' v x).1.2,
        (zmodDef_316 p n H N' v x).2.2.1, (zmodDef_316 p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [zmod_eq_lem_684 hx.1]
    exact core_arithmetic_eq_lem_6646 hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem core_arithmetic_ne_lem_74 {q q' l l' : ℕ} (h : l ≠ l') : val_iff_lem_8 q l ≠ val_iff_lem_8 q' l' := by
  intro e
  have e' := congrArg (fun m : CombinatoricsGraphNs16 => m.2) e
  simp only [val_iff_lem_8] at e'
  exact h e'

theorem card_eq_lem_380 (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (CoreArithmeticStruct342 H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (coreArithmeticDef_1906 H N') (fun m => ConvexMeasureTypeclass.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨core_arithmetic_ne_lem_74 (by omega), core_arithmetic_ne_lem_74 (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact core_arithmetic_ne_lem_74 (by omega)),
    Finset.prod_singleton, combinatorics_graph_iff_lem_296 hH, combinatorics_graph_iff_lem_296 hN, combinatorics_graph_iff_lem_296 hN]

theorem card_zmod_le_lem_14 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (CoreArithmeticStruct342 H N') := by
  rw [card_eq_lem_380 hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h_eq_hyp_6320 : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left h_eq_hyp_6320 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end AnalyticZeroFree
