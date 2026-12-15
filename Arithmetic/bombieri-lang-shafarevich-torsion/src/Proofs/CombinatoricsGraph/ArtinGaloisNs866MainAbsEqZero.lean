import Mathlib
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.AbelianHeightsNs160CoeffTotDeg
import Proofs.AbelianHeights.AbelianHeightsNs342AbsLe816
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs930CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AbelianHeightsNs446.C.ArtinGaloisNs866
open Polynomial WeierstrassCurve.Affine


variable {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

theorem abs_eq_zero_lem_396 (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem combinatorics_graph_eq_zero_lem_112 {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases abs_eq_zero_lem_396 a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases abs_eq_zero_lem_396 b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases abs_eq_zero_lem_396 c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem abs_le_lem_1214 (w : AddValuation towerBound (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : towerBound) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem abs_eq_zero_lem_80 {l : towerBound} (P : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (-P) = wittSubspaceDef_1026 P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem combinatorics_graph_ne_zero_lem_86 {l : towerBound} : wittSubspaceDef_1026 (0 : (CoreArithmeticNs2748 l).toAffine.Point) = 0 := rfl

theorem combinatorics_graph_eq_lem_1612 {l : towerBound} (hl : l ≠ 0) (P : (CoreArithmeticNs2748 l).toAffine.Point) (hP : P ≠ 0)
    (hx : wittSubspaceDef_1026 P = 0) : P = absDef_32 l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [wittSubspaceDef_1026] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [CoreArithmeticNs2748] at heq
    subst heq
    rfl

theorem combinatorics_graph_ne_zero_lem_322 {l : towerBound} (hl : l ≠ 0) : -(absDef_32 l hl) = absDef_32 l hl := by
  unfold absDef_32
  rw [Point.neg_some]
  simp [negY, CoreArithmeticNs2748]

theorem combinatorics_graph_eq_zero_lem_388 {l : towerBound} (hl : l ≠ 0) : 2 • (absDef_32 l hl) = 0 := by
  calc 2 • (absDef_32 l hl) = absDef_32 l hl + absDef_32 l hl := two_nsmul _
    _ = absDef_32 l hl + -(absDef_32 l hl) := by rw [combinatorics_graph_ne_zero_lem_322]
    _ = 0 := add_neg_cancel _

theorem combinatorics_graph_ne_zero_lem_204 {l : towerBound} (hl : l ≠ 0) : wittSubspaceDef_1026 (absDef_32 l hl) = 0 := rfl

theorem artin_galois_eq_zero_lem (val_fld_1626 : IsAbelianHeightsNeZeroPred54) {l : towerBound} (hl : l ≠ 0) (val_fld_1682 : l ≠ 1) (w : AddValuation towerBound (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : towerBound) = 0)
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : n • T = 0) (val_fld_2864 : T ≠ 0) : 0 ≤ w (wittSubspaceDef_1026 T) := by
  have h := val_fld_1626 towerBound (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl val_fld_1682 T n hn hT val_fld_2864
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem supp_coeff_abs_le_lem_4 {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem abs_le_lem_898 {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem abs_le_lem_1696 {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem combinatorics_graph_eq_lem_4768 {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases abs_eq_zero_lem_396 Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h_eq_hyp_8490 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure MatrixLinearNs708 (l : towerBound) (w : AddValuation towerBound (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  val_fld_1682 : l ≠ 1
  val_fld_1626 : IsAbelianHeightsNeZeroPred54
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : towerBound) = 0
  core_arithmetic_exists_lem_718 : w (2 : towerBound) = 0
  he0 : n • absDef_32 l hl = 0

section Main
variable {l : towerBound} {w : AddValuation towerBound (WithTop ℤ)} {n : ℕ}

theorem MatrixLinearNs708.tensor_liouville_le_lem_6 (hS : MatrixLinearNs708 l w n) {P : (CoreArithmeticNs2748 l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (wittSubspaceDef_1026 P) :=
  artin_galois_eq_zero_lem hS.val_fld_1626 hS.hl hS.val_fld_1682 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem MatrixLinearNs708.complexAnalyticDef_66 (hS : MatrixLinearNs708 l w n) : w (4 : towerBound) = 0 := by
  have : (4 : towerBound) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.core_arithmetic_exists_lem_718, add_zero]

theorem MatrixLinearNs708.combinatorics_graph_eq_zero_lem_270 (hS : MatrixLinearNs708 l w n) : w (polynomial_rings_le_lem_2 l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [polynomial_rings_le_lem_2, AddValuation.map_neg, h]

theorem combinatorics_graph_ne_zero_lem_170 {x : towerBound} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem MatrixLinearNs708.combinatorics_graph_ne_zero_lem_350 (hS : MatrixLinearNs708 l w n) {P : (CoreArithmeticNs2748 l).toAffine.Point} {t : ℤ}
    (h : w (wittSubspaceDef_1026 P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [combinatorics_graph_ne_zero_lem_86, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem combinatorics_graph_eq_zero_lem_582 (hS : MatrixLinearNs708 l w n) {P Q : (CoreArithmeticNs2748 l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (h_ne_zero_hyp_604 : Q ≠ 0) (hwP : w (wittSubspaceDef_1026 P) = 0) (h_step_hyp_52394 : w (wittSubspaceDef_1026 Q) = 0)
    (hPQ : P ≠ Q) (h_ne_hyp_356 : P ≠ -Q) : w (wittSubspaceDef_1026 (P + Q)) = 0 ∧ w (wittSubspaceDef_1026 (P - Q)) = 0 := by
  have h := (abelian_heights_eq_lem_3104 towerBound l hS.hl hS.val_fld_1682 P Q hP0 h_ne_zero_hyp_604 hPQ h_ne_hyp_356).1
  have hs : 0 ≤ w (wittSubspaceDef_1026 P - wittSubspaceDef_1026 Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [h_step_hyp_52394])
  have hpq : w (wittSubspaceDef_1026 P * wittSubspaceDef_1026 Q) = 0 := by rw [AddValuation.map_mul, hwP, h_step_hyp_52394, add_zero]
  have hr : w (wittSubspaceDef_1026 P * wittSubspaceDef_1026 Q - l) = 0 := by
    rw [combinatorics_graph_ne_zero_lem_170 (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => h_ne_hyp_356 (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact combinatorics_graph_eq_zero_lem_112 (hS.tensor_liouville_le_lem_6 (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.tensor_liouville_le_lem_6 (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem combinatorics_graph_eq_zero_lem_512 (hS : MatrixLinearNs708 l w n) {P : (CoreArithmeticNs2748 l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (h_ne_zero_hyp_630 : 2 • P ≠ 0) (hwP : w (wittSubspaceDef_1026 P) = 0) : w (wittSubspaceDef_1026 (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := abelian_heights_eq_lem_1052 towerBound l hS.hl hS.val_fld_1682 P hP0 h_ne_zero_hyp_630
  have hfe : (f l).eval (wittSubspaceDef_1026 P) = wittSubspaceDef_1026 P * (wittSubspaceDef_1026 P - 1) * (wittSubspaceDef_1026 P - l) := by simp [f]
  have h4 : (4 : towerBound) * (f l).eval (wittSubspaceDef_1026 P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : wittSubspaceDef_1026 (2 • P) * (4 * (f l).eval (wittSubspaceDef_1026 P)) = (wittSubspaceDef_1026 P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (wittSubspaceDef_1026 P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (wittSubspaceDef_1026 P ^ 2 - l) = 0 := by rw [combinatorics_graph_ne_zero_lem_170 (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (wittSubspaceDef_1026 P - l) = 0 := by rw [combinatorics_graph_ne_zero_lem_170 (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (wittSubspaceDef_1026 P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have matrix_eq_lem_224 : 0 ≤ w (4 * (f l).eval (wittSubspaceDef_1026 P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.complexAnalyticDef_66, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (wittSubspaceDef_1026 (2 • P)) + w (4 * (f l).eval (wittSubspaceDef_1026 P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (combinatorics_graph_eq_zero_lem_112 (hS.tensor_liouville_le_lem_6 (by rw [smul_comm, hP, smul_zero]) h_ne_zero_hyp_630) matrix_eq_lem_224 le_rfl h3).1

def IsCombinatoricsGraphEqZeroPred2 (n : ℕ) (w : AddValuation towerBound (WithTop ℤ)) (P : (CoreArithmeticNs2748 l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (wittSubspaceDef_1026 P) = 0)

theorem combinatorics_graph_eq_lem_4066 {P : (CoreArithmeticNs2748 l).toAffine.Point} (hP : IsCombinatoricsGraphEqZeroPred2 n w P) : IsCombinatoricsGraphEqZeroPred2 n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [abs_eq_zero_lem_80]; exact h)⟩

theorem combinatorics_graph_prop_lem_1440 (hS : MatrixLinearNs708 l w n) {P Q : (CoreArithmeticNs2748 l).toAffine.Point} (hP : IsCombinatoricsGraphEqZeroPred2 n w P)
    (hQ : IsCombinatoricsGraphEqZeroPred2 n w Q) : IsCombinatoricsGraphEqZeroPred2 n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases h_ne_zero_hyp_604 : Q = 0
  · subst h_ne_zero_hyp_604; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have h_step_hyp_52394 := hQ.2.resolve_left h_ne_zero_hyp_604
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact combinatorics_graph_eq_zero_lem_512 hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (combinatorics_graph_eq_zero_lem_582 hS hP.1 hQ.1 hP0 h_ne_zero_hyp_604 hwP h_step_hyp_52394 hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def CoreArithmeticNs100 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (wittSubspaceDef_1026 T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (combinatorics_graph_prop_lem_1440 hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (combinatorics_graph_eq_lem_4066 ⟨hC a ha.1, ha.2⟩).2⟩

theorem combinatorics_graph_iff_lem_478 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (CoreArithmeticNs2748 l).toAffine.Point) :
    T ∈ CoreArithmeticNs100 hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (wittSubspaceDef_1026 T) = 0) := Iff.rfl

theorem combinatorics_graph_prop_lem_644 (hS : MatrixLinearNs708 l w n) {T : (CoreArithmeticNs2748 l).toAffine.Point} (hT : n • T = 0) (val_fld_2864 : T ≠ 0)
    (h_eq_hyp_5880 : w l ≤ w (wittSubspaceDef_1026 T)) : IsCombinatoricsGraphEqZeroPred2 n w (T + absDef_32 l hS.hl) := by
  have h_step_hyp_50694 : n • (T + absDef_32 l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨h_step_hyp_50694, ?_⟩
  by_cases he : T = absDef_32 l hS.hl
  · left; rw [he, ← two_nsmul, combinatorics_graph_eq_zero_lem_388]
  right
  have hx0 : wittSubspaceDef_1026 T ≠ 0 := fun h => he (combinatorics_graph_eq_lem_1612 hS.hl T val_fld_2864 h)
  have coeff_ne_zero_of_val_lem : T + absDef_32 l hS.hl ≠ 0 := by
    intro h; apply he; rw [← combinatorics_graph_ne_zero_lem_322 hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.tensor_liouville_le_lem_6 h_step_hyp_50694 coeff_ne_zero_of_val_lem
  rw [abelian_heights_eq_lem_2082 towerBound l hS.hl hS.val_fld_1682 T val_fld_2864 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have h_step_hyp_16180 : w (wittSubspaceDef_1026 T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have h_norm_hyp_30 : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases abs_eq_zero_lem_396 (w l) with h | ⟨a, ha⟩
  · exact absurd h h_norm_hyp_30
  rcases abs_eq_zero_lem_396 (w (wittSubspaceDef_1026 T)) with h | ⟨b, hb⟩
  · exact absurd h h_step_hyp_16180
  rw [ha, hb] at h1 h_eq_hyp_5880 ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h_eq_hyp_8490 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast h_eq_hyp_5880
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem combinatorics_graph_mem_lem_246 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (CoreArithmeticNs2748 l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (val_fld_2864 : T ≠ 0) (h_step_hyp_24714 : T' ≠ 0) (hw : w l ≤ w (wittSubspaceDef_1026 T)) (hw' : w l ≤ w (wittSubspaceDef_1026 T')) :
    T - T' ∈ CoreArithmeticNs100 hS C hC := by
  have hu := combinatorics_graph_prop_lem_1440 hS (combinatorics_graph_prop_lem_644 hS (hC T hT) val_fld_2864 hw) (combinatorics_graph_eq_lem_4066 (combinatorics_graph_prop_lem_644 hS (hC T' hT') h_step_hyp_24714 hw'))
  have he : T + absDef_32 l hS.hl + -(T' + absDef_32 l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem combinatorics_graph_mem_lem_106 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (CoreArithmeticNs2748 l).toAffine.Point} (hSC : S ∈ C) (h_lt_hyp_1882 : T ∈ C) (t : ℤ)
    (matrix_linear_exists_lem_1318 : 0 < t) (core_arithmetic_prop_lem_1342 : (t : WithTop ℤ) < w l) (h_step_hyp_60128 : w (wittSubspaceDef_1026 S) = t) (h_mem_hyp_3222 : w (wittSubspaceDef_1026 T) = t) :
    S - T ∈ CoreArithmeticNs100 hS C hC ∨ S + T ∈ CoreArithmeticNs100 hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (CoreArithmeticNs100 hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (CoreArithmeticNs100 hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.combinatorics_graph_ne_zero_lem_350 h_step_hyp_60128
  have val_fld_2864 : T ≠ 0 := hS.combinatorics_graph_ne_zero_lem_350 h_mem_hyp_3222
  have h := (abelian_heights_eq_lem_3104 towerBound l hS.hl hS.val_fld_1682 S T hS0 val_fld_2864 h1 h2).2
  have hb : w (4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.complexAnalyticDef_66, hS.combinatorics_graph_eq_zero_lem_270, h_step_hyp_60128, h_mem_hyp_3222,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) := AddValuation.map_le_add w h_step_hyp_60128.ge h_mem_hyp_3222.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, h_step_hyp_60128, h_mem_hyp_3222, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact abs_le_lem_898 core_arithmetic_prop_lem_1342
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.core_arithmetic_exists_lem_718, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := supp_coeff_abs_le_lem_4 e1 e2
  have hR : w (2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) := AddValuation.map_le_sub w h_step_hyp_60128.ge h_mem_hyp_3222.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (wittSubspaceDef_1026 (S + T)) :=
    abs_le_lem_1696 (hS.tensor_liouville_le_lem_6 (by rw [nsmul_add, hC S hSC, hC T h_lt_hyp_1882, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC h_lt_hyp_1882, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (wittSubspaceDef_1026 (S - T)) :=
    abs_le_lem_1696 (hS.tensor_liouville_le_lem_6 (by rw [nsmul_sub, hC S hSC, hC T h_lt_hyp_1882, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC h_lt_hyp_1882, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) := by
    rw [two_nsmul]; exact supp_coeff_abs_le_lem_4 hs hs
  have := supp_coeff_abs_le_lem_4 hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem combinatorics_graph_eq_lem_4058 (hS : MatrixLinearNs708 l w n) {T1 S : (CoreArithmeticNs2748 l).toAffine.Point} (hS0 : S ≠ 0)
    (h_step_hyp_60128 : w (wittSubspaceDef_1026 S) = 0) (t1 : ℤ) (matrix_linear_exists_lem_1318 : 0 < t1) (core_arithmetic_prop_lem_1342 : (t1 : WithTop ℤ) < w l)
    (h_mem_hyp_3222 : w (wittSubspaceDef_1026 T1) = t1) :
    w (wittSubspaceDef_1026 (T1 + S)) + w (wittSubspaceDef_1026 (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have val_fld_2864 : T1 ≠ 0 := hS.combinatorics_graph_ne_zero_lem_350 h_mem_hyp_3222
  have coeff_ne_zero_of_val_lem : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [h_step_hyp_60128] at h_mem_hyp_3222; exact coeff_ne_zero_of_val_lem (by exact_mod_cast h_mem_hyp_3222.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [abs_eq_zero_lem_80, h_step_hyp_60128] at h_mem_hyp_3222; exact coeff_ne_zero_of_val_lem (by exact_mod_cast h_mem_hyp_3222.symm)
  have h := (abelian_heights_eq_lem_3104 towerBound l hS.hl hS.val_fld_1682 T1 S val_fld_2864 hS0 h1 h2).1
  have hd : w (wittSubspaceDef_1026 T1 - wittSubspaceDef_1026 S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, h_step_hyp_60128, h_mem_hyp_3222]; exact_mod_cast matrix_linear_exists_lem_1318), AddValuation.map_neg, h_step_hyp_60128]
  have hp : w (wittSubspaceDef_1026 T1 * wittSubspaceDef_1026 S) = t1 := by rw [AddValuation.map_mul, h_mem_hyp_3222, h_step_hyp_60128, add_zero]
  have hr : w (wittSubspaceDef_1026 T1 * wittSubspaceDef_1026 S - l) = t1 := by rw [combinatorics_graph_ne_zero_lem_170 (by rw [hp]; exact core_arithmetic_prop_lem_1342), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem combinatorics_graph_eq_lem_1822 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (CoreArithmeticNs2748 l).toAffine.Point} (h_lt_hyp_1882 : T ∈ C) (t : ℤ) (matrix_linear_exists_lem_1318 : 0 < t)
    (core_arithmetic_prop_lem_1342 : (t : WithTop ℤ) < w l) (h_mem_hyp_3222 : w (wittSubspaceDef_1026 T) = t) {S' : (CoreArithmeticNs2748 l).toAffine.Point}
    (hS' : S' ∈ CoreArithmeticNs100 hS C hC) : w (wittSubspaceDef_1026 (T + S')) = t := by
  have hfin : (CoreArithmeticNs100 hS C hC : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (CoreArithmeticNs2748 l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image _ (fun S => w (wittSubspaceDef_1026 (T + S))) hfin
    ⟨0, (CoreArithmeticNs100 hS C hC).zero_mem⟩
  have h_mem_hyp_2166 : T + S1 ∈ C := C.add_mem h_lt_hyp_1882 hS1.1
  have hle : w (wittSubspaceDef_1026 (T + S1)) ≤ t := by
    have := artin_galois_exists_of_submodule_matrix_lem 0 (CoreArithmeticNs100 hS C hC).zero_mem; rwa [add_zero, h_mem_hyp_3222] at this
  have h_le_hyp_8724 : T + S1 ∉ CoreArithmeticNs100 hS C hC := by
    intro h
    have h' : T ∈ CoreArithmeticNs100 hS C hC := by
      have := (CoreArithmeticNs100 hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.combinatorics_graph_ne_zero_lem_350 h_mem_hyp_3222 h0
    · rw [h_mem_hyp_3222] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have h_ne_zero_hyp_2010 : T + S1 ≠ 0 := fun h => h_le_hyp_8724 (h ▸ (CoreArithmeticNs100 hS C hC).zero_mem)
  have hnn : 0 ≤ w (wittSubspaceDef_1026 (T + S1)) := hS.tensor_liouville_le_lem_6 (hC _ h_mem_hyp_2166) h_ne_zero_hyp_2010
  have coeff_ne_zero_of_val_lem : w (wittSubspaceDef_1026 (T + S1)) ≠ 0 := fun h => h_le_hyp_8724 ⟨h_mem_hyp_2166, Or.inr h⟩
  rcases abs_eq_zero_lem_396 (w (wittSubspaceDef_1026 (T + S1))) with h | ⟨t1, core_arithmetic_eq_lem_1284⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [core_arithmetic_eq_lem_1284] at hle hnn coeff_ne_zero_of_val_lem
  have h_le_hyp_8758 : t1 ≤ t := by exact_mod_cast hle
  have h_lt_hyp_244 : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h]; rfl)
    omega
  have h_lt_hyp_148 : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle core_arithmetic_prop_lem_1342
  have key : ∀ S ∈ CoreArithmeticNs100 hS C hC, w (wittSubspaceDef_1026 (T + S1 + S)) = t1 := by
    intro S h_step_hyp_57186
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, core_arithmetic_eq_lem_1284]
    have hp := combinatorics_graph_eq_lem_4058 hS hS0 (h_step_hyp_57186.2.resolve_left hS0) t1 h_lt_hyp_244 h_lt_hyp_148 core_arithmetic_eq_lem_1284
    have a1 : w (wittSubspaceDef_1026 (T + S1)) ≤ w (wittSubspaceDef_1026 (T + S1 + S)) := by
      have := artin_galois_exists_of_submodule_matrix_lem (S1 + S) ((CoreArithmeticNs100 hS C hC).add_mem hS1 h_step_hyp_57186); rwa [← add_assoc] at this
    have a2 : w (wittSubspaceDef_1026 (T + S1)) ≤ w (wittSubspaceDef_1026 (T + S1 - S)) := by
      have := artin_galois_exists_of_submodule_matrix_lem (S1 - S) ((CoreArithmeticNs100 hS C hC).sub_mem hS1 h_step_hyp_57186); rwa [← add_sub_assoc] at this
    rw [core_arithmetic_eq_lem_1284] at a1 a2
    exact combinatorics_graph_eq_lem_4768 a1 a2 hp
  have h_tendsto_hyp_58 : w (wittSubspaceDef_1026 T) = t1 := by
    have := key (-S1) ((CoreArithmeticNs100 hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((CoreArithmeticNs100 hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [h_mem_hyp_3222] at h_tendsto_hyp_58; exact h_tendsto_hyp_58.symm

end Main

section Count
variable {l : towerBound} {w : AddValuation towerBound (WithTop ℤ)}

def val (w : AddValuation towerBound (WithTop ℤ)) (T : (CoreArithmeticNs2748 l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (wittSubspaceDef_1026 T))

theorem abs_iff_lem_202 {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem combinatorics_graph_iff_lem_32 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem combinatorics_graph_iff_lem_284 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases abs_eq_zero_lem_396 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem card_sum_le_lem_22 (LinearRecurrenceNs138 : Finset (CoreArithmeticNs2748 l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) ≤ (t : WithTop ℤ)))
    (fun T => w (wittSubspaceDef_1026 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => combinatorics_graph_iff_lem_32 (w (wittSubspaceDef_1026 T)) t),
    Finset.filter_congr (fun T _ => combinatorics_graph_iff_lem_284 (w (wittSubspaceDef_1026 T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem combinatorics_graph_mem_of_poly_card_lem (K0 : Subfield towerBound) (s : Multiset towerBound)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem poly_prod_ne_zero_lem (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) (LinearRecurrenceNs138 : Finset (CoreArithmeticNs2748 l).toAffine.Point)
    (hCs : (LinearRecurrenceNs138 : Set (CoreArithmeticNs2748 l).toAffine.Point) = abelianHeightsDef_522 l C) :
    CoreArithmeticNs3878 l C = ((LinearRecurrenceNs138.val.map wittSubspaceDef_1026).map fun x => X - Polynomial.C x).prod := by
  rw [CoreArithmeticNs3878, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem sum_eq_lem_334 (K0 : Subfield towerBound) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (LinearRecurrenceNs138 : Finset (CoreArithmeticNs2748 l).toAffine.Point)
    (h_step_hyp_40776 : ∀ i, (((LinearRecurrenceNs138.val.map wittSubspaceDef_1026).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (LinearRecurrenceNs138.val.map wittSubspaceDef_1026) → ∀ z : ℤ,
      w ((LinearRecurrenceNs138.val.map wittSubspaceDef_1026).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have core_arithmetic_prop_lem_2620 := combinatorics_graph_mem_of_poly_card_lem K0 _ h_step_hyp_40776 m hm
    have coeff_ne_zero_of_val_lem : (LinearRecurrenceNs138.val.map wittSubspaceDef_1026).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ core_arithmetic_prop_lem_2620 coeff_ne_zero_of_val_lem
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := AbelianHeightsNs446.G.abs_eq_lem_52 towerBound w (LinearRecurrenceNs138.val.map wittSubspaceDef_1026) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ wittSubspaceDef_1026)
      (q := fun T => w (wittSubspaceDef_1026 T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (abs_iff_lem_202 (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section WittSubspaceNs138
variable {l : towerBound} {w : AddValuation towerBound (WithTop ℤ)} {n : ℕ}

theorem combinatorics_graph_eq_lem_5332 (hS : MatrixLinearNs708 l w n) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (LinearRecurrenceNs138 : Finset (CoreArithmeticNs2748 l).toAffine.Point)
    (hCs : ∀ T, T ∈ LinearRecurrenceNs138 ↔ T ∈ C ∧ T ≠ 0) (h_step_hyp_15934 : Finset (CoreArithmeticNs2748 l).toAffine.Point)
    (h_iff_hyp_88 : ∀ T, T ∈ h_step_hyp_15934 ↔ T ∈ CoreArithmeticNs100 hS C hC) {MatrixLinearNs2180 : (CoreArithmeticNs2748 l).toAffine.Point} (val_fld_2864 : MatrixLinearNs2180 ∈ C) (t : ℤ)
    (matrix_linear_exists_lem_1318 : 0 < t) (core_arithmetic_prop_lem_1342 : (t : WithTop ℤ) < w l) (h_step_hyp_4744 : w (wittSubspaceDef_1026 MatrixLinearNs2180) = t) :
    (LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = (t : WithTop ℤ))).card = h_step_hyp_15934.card ∨
      (LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = (t : WithTop ℤ))).card = 2 * h_step_hyp_15934.card := by
  classical
  have h_step_hyp_61688 : (h_step_hyp_15934.image (fun S => MatrixLinearNs2180 + S)).card = h_step_hyp_15934.card :=
    Finset.card_image_of_injective _ (add_right_injective MatrixLinearNs2180)
  have h_eq_hyp_5226 : (h_step_hyp_15934.image (fun S => -MatrixLinearNs2180 + S)).card = h_step_hyp_15934.card :=
    Finset.card_image_of_injective _ (add_right_injective (-MatrixLinearNs2180))
  have hwn : w (wittSubspaceDef_1026 (-MatrixLinearNs2180)) = t := by rw [abs_eq_zero_lem_80]; exact h_step_hyp_4744
  have hL : LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = (t : WithTop ℤ)) =
      h_step_hyp_15934.image (fun S => MatrixLinearNs2180 + S) ∪ h_step_hyp_15934.image (fun S => -MatrixLinearNs2180 + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, h_iff_hyp_88]
    constructor
    · rintro ⟨⟨h_lt_hyp_1882, _⟩, h_mem_hyp_3222⟩
      rcases combinatorics_graph_mem_lem_106 hS C hC h_lt_hyp_1882 val_fld_2864 t matrix_linear_exists_lem_1318 core_arithmetic_prop_lem_1342 h_mem_hyp_3222 h_step_hyp_4744 with h | h
      · left; exact ⟨T - MatrixLinearNs2180, h, by abel⟩
      · right; exact ⟨T + MatrixLinearNs2180, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := combinatorics_graph_eq_lem_1822 hS C hC val_fld_2864 t matrix_linear_exists_lem_1318 core_arithmetic_prop_lem_1342 h_step_hyp_4744 hS'
        exact ⟨⟨C.add_mem val_fld_2864 hS'.1, hS.combinatorics_graph_ne_zero_lem_350 hw⟩, hw⟩
      · have hw := combinatorics_graph_eq_lem_1822 hS C hC (C.neg_mem val_fld_2864) t matrix_linear_exists_lem_1318 core_arithmetic_prop_lem_1342 hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem val_fld_2864) hS'.1, hS.combinatorics_graph_ne_zero_lem_350 hw⟩, hw⟩
  rw [hL]
  by_cases hm : -MatrixLinearNs2180 - MatrixLinearNs2180 ∈ CoreArithmeticNs100 hS C hC
  · left
    have hsub : h_step_hyp_15934.image (fun S => -MatrixLinearNs2180 + S) ⊆ h_step_hyp_15934.image (fun S => MatrixLinearNs2180 + S) := by
      intro T hT
      simp only [Finset.mem_image, h_iff_hyp_88] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-MatrixLinearNs2180 - MatrixLinearNs2180 + S, (CoreArithmeticNs100 hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, h_step_hyp_61688]
  · right
    have hd : Disjoint (h_step_hyp_15934.image (fun S => MatrixLinearNs2180 + S)) (h_step_hyp_15934.image (fun S => -MatrixLinearNs2180 + S)) := by
      rw [Finset.disjoint_left]
      intro T h_mem_hyp_672 h_step_hyp_44922
      simp only [Finset.mem_image, h_iff_hyp_88] at h_mem_hyp_672 h_step_hyp_44922
      obtain ⟨S, hS', rfl⟩ := h_mem_hyp_672
      obtain ⟨S', hS'', h⟩ := h_step_hyp_44922
      apply hm
      have he : -MatrixLinearNs2180 - MatrixLinearNs2180 = S - S' := by
        rw [show -MatrixLinearNs2180 - MatrixLinearNs2180 = (-MatrixLinearNs2180 + S') - S' - MatrixLinearNs2180 by abel, h]; abel
      rw [he]; exact (CoreArithmeticNs100 hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, h_step_hyp_61688, h_eq_hyp_5226]; ring

theorem card_le_lem_680 (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (h_step_hyp_45142 : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left h_step_hyp_45142 _
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have h_step_hyp_34306 : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h_step_hyp_34306 h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, h_prod_eq_hyp_8, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left h_prod_eq_hyp_8 this
    constructor
    · by_contra core_arithmetic_exists_lem_758; rw [not_lt] at core_arithmetic_exists_lem_758
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le core_arithmetic_exists_lem_758
      linarith
    · by_contra core_arithmetic_exists_lem_758; rw [not_lt] at core_arithmetic_exists_lem_758
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_758 he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end WittSubspaceNs138

theorem combinatorics_graph_le_lem_1326 (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (IsConvexMeasureExistsPred82 : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (h_step_hyp_24042 : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left h_step_hyp_24042 (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem matrix_linear_eq_lem_13562 (val_fld_1626 : IsAbelianHeightsNeZeroPred54) : PolynomialRingsNs2338 := by
  intro towerBound _ _ _ w l hl val_fld_1682 C _ K0 e wl h_step_hyp_18246 hwl h_lt_hyp_2196 h_eq_hyp_1922 h_step_hyp_40776 hK
  classical
  have h_step_hyp_44056 : ∀ T ∈ C, nat_deg_exists_lem l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (CoreArithmeticNs2748 l).toAffine.Point) =
        ((0 : C) : (CoreArithmeticNs2748 l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * nat_deg_exists_lem l C) • T = 0 := by
    intro T hT; rw [mul_smul, h_step_hyp_44056 T hT, smul_zero]
  have h_le_hyp_1950 : 0 < nat_deg_exists_lem l C := Nat.card_pos
  have h_le_hyp_2256 : 0 ≤ w (2 : towerBound) := by
    have := abs_le_lem_1214 w 2; simpa using this
  have hsplit := h_step_hyp_18246
  rw [AddValuation.map_mul] at hsplit
  have core_arithmetic_exists_lem_718 : w (2 : towerBound) = 0 :=
    (combinatorics_graph_eq_zero_lem_112 h_le_hyp_2256 (abs_le_lem_1214 w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have h_lt_hyp_1320 : 0 < w l := by rw [hwl]; exact_mod_cast h_lt_hyp_2196
  have hS : MatrixLinearNs708 l w (2 * nat_deg_exists_lem l C) :=
    { hl := hl, val_fld_1682 := val_fld_1682, val_fld_1626 := val_fld_1626, hwl := h_lt_hyp_1320, hn := by omega,
      hwn := by push_cast; exact h_step_hyp_18246, core_arithmetic_exists_lem_718 := core_arithmetic_exists_lem_718,
      he0 := by rw [mul_comm, mul_smul, combinatorics_graph_eq_zero_lem_388, smul_zero] }
  obtain ⟨k, hk⟩ := hK l h_eq_hyp_1922 hl
  rw [hwl] at hk
  have h_eq_hyp_62 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have h_lt_hyp_36 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at h_eq_hyp_62; simp at h_eq_hyp_62; omega
    · exact h
  have h_dvd_hyp_160 : (e : ℤ) ∣ (wl : ℤ) := ⟨k, h_eq_hyp_62⟩
  have hfin : (C : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite := Set.toFinite _
  have h_step_hyp_31564 : (CoreArithmeticNs100 hS C hC : Set (CoreArithmeticNs2748 l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set LinearRecurrenceNs138 := hfin.toFinset.erase 0 with h_step_hyp_37932
  have hCs : ∀ T, T ∈ LinearRecurrenceNs138 ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [h_step_hyp_37932, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have h_eq_hyp_132 : (LinearRecurrenceNs138 : Set (CoreArithmeticNs2748 l).toAffine.Point) = abelianHeightsDef_522 l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set h_step_hyp_15934 := h_step_hyp_31564.toFinset with h_step_hyp_61492
  have h_iff_hyp_88 : ∀ T, T ∈ h_step_hyp_15934 ↔ T ∈ CoreArithmeticNs100 hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : nat_deg_exists_lem l C = LinearRecurrenceNs138.card + 1 := by
    rw [h_step_hyp_37932, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), nat_deg_exists_lem,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (CoreArithmeticNs100 hS C hC) = h_step_hyp_15934.card := by
    rw [h_step_hyp_61492, ← Set.ncard_eq_toFinset_card _ h_step_hyp_31564, ← Nat.card_coe_set_eq]
    rfl
  have h_lt_hyp_1922 : 0 < h_step_hyp_15934.card := Finset.card_pos.2 ⟨0, (h_iff_hyp_88 0).2 (CoreArithmeticNs100 hS C hC).zero_mem⟩
  have h_step_hyp_26520 : ∀ i, (((LinearRecurrenceNs138.val.map wittSubspaceDef_1026).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← poly_prod_ne_zero_lem C LinearRecurrenceNs138 h_eq_hyp_132]; exact h_step_hyp_40776 i

  have hnn : ∀ T ∈ LinearRecurrenceNs138, 0 ≤ w (wittSubspaceDef_1026 T) := fun T hT =>
    hS.tensor_liouville_le_lem_6 (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = 0) with h_step_hyp_32496
  set CoreArithmeticNs2922 := LinearRecurrenceNs138.filter (fun T => 0 < w (wittSubspaceDef_1026 T) ∧ w (wittSubspaceDef_1026 T) < w l) with h_step_hyp_44632
  set CoreArithmeticNs1650 := LinearRecurrenceNs138.filter (fun T => w l ≤ w (wittSubspaceDef_1026 T)) with h_step_hyp_21346
  have hcover : LinearRecurrenceNs138.card ≤ Z.card + CoreArithmeticNs2922.card + CoreArithmeticNs1650.card := by
    have hsub : LinearRecurrenceNs138 ⊆ Z ∪ CoreArithmeticNs2922 ∪ CoreArithmeticNs1650 := by
      intro T hT
      simp only [h_step_hyp_32496, h_step_hyp_44632, h_step_hyp_21346, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (wittSubspaceDef_1026 T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc LinearRecurrenceNs138.card ≤ (Z ∪ CoreArithmeticNs2922 ∪ CoreArithmeticNs1650).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ CoreArithmeticNs2922).card + CoreArithmeticNs1650.card := Finset.card_union_le _ _
      _ ≤ Z.card + CoreArithmeticNs2922.card + CoreArithmeticNs1650.card := by have := Finset.card_union_le Z CoreArithmeticNs2922; omega
  have IsConvexMeasureExistsPred82 : Z.card + 1 ≤ h_step_hyp_15934.card := by
    have hsub : Z ⊆ h_step_hyp_15934.erase 0 := by
      intro T hT
      rw [h_step_hyp_32496, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, h_iff_hyp_88]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((h_iff_hyp_88 0).2 (CoreArithmeticNs100 hS C hC).zero_mem)] at this
    omega
  have hH : CoreArithmeticNs1650.card ≤ h_step_hyp_15934.card := by
    rcases CoreArithmeticNs1650.eq_empty_or_nonempty with h | ⟨T1, val_fld_5822⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [h_step_hyp_21346, Finset.mem_filter, hCs] at val_fld_5822
    have hsub : CoreArithmeticNs1650 ⊆ h_step_hyp_15934.image (fun S => T1 + S) := by
      intro T hT
      rw [h_step_hyp_21346, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (h_iff_hyp_88 _).2 (combinatorics_graph_mem_lem_246 hS C hC hT.1.1 val_fld_5822.1.1 hT.1.2 val_fld_5822.1.2 hT.2 val_fld_5822.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h_step_hyp_33556 : ∀ MatrixLinearNs2180 ∈ CoreArithmeticNs2922, 0 < val w MatrixLinearNs2180 ∧ ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ) < w l ∧
      w (wittSubspaceDef_1026 MatrixLinearNs2180) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ) ∧ MatrixLinearNs2180 ∈ C := by
    intro MatrixLinearNs2180 val_fld_2864
    rw [h_step_hyp_44632, Finset.mem_filter, hCs] at val_fld_2864
    obtain ⟨⟨h_lt_hyp_1882, _⟩, h0, hl'⟩ := val_fld_2864
    have coeff_ne_zero_of_val_lem : w (wittSubspaceDef_1026 MatrixLinearNs2180) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (wittSubspaceDef_1026 MatrixLinearNs2180) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ) := (abs_iff_lem_202 coeff_ne_zero_of_val_lem).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, h_lt_hyp_1882⟩
    rw [heq] at h0; exact_mod_cast h0
  have h_mem_hyp_2698 : ∀ MatrixLinearNs2180 ∈ CoreArithmeticNs2922,
      (LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ))).card = h_step_hyp_15934.card ∨
        (LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ))).card = 2 * h_step_hyp_15934.card := by
    intro MatrixLinearNs2180 val_fld_2864
    obtain ⟨h0, hl', heq, h_lt_hyp_1882⟩ := h_step_hyp_33556 MatrixLinearNs2180 val_fld_2864
    exact combinatorics_graph_eq_lem_5332 hS C hC LinearRecurrenceNs138 hCs h_step_hyp_15934 h_iff_hyp_88 h_lt_hyp_1882 _ h0 hl' heq
  have h_step_hyp_10188 : CoreArithmeticNs2922.card ≤ (2 * h_step_hyp_15934.card) * (CoreArithmeticNs2922.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨MatrixLinearNs2180, val_fld_2864, rfl⟩ := ht
    have hsub : CoreArithmeticNs2922.filter (fun T => val w T = val w MatrixLinearNs2180) ⊆
        LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := h_step_hyp_33556 T hT.1
      have h_step_hyp_10942 := hT.1
      rw [h_step_hyp_44632, Finset.mem_filter] at h_step_hyp_10942
      rw [Finset.mem_filter]
      exact ⟨h_step_hyp_10942.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases h_mem_hyp_2698 MatrixLinearNs2180 val_fld_2864 with h | h <;> omega
  have hdvd : ∀ t ∈ CoreArithmeticNs2922.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (h_step_hyp_15934.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨MatrixLinearNs2180, val_fld_2864, rfl⟩ := ht
    obtain ⟨h0, hl', heq, h_lt_hyp_1882⟩ := h_step_hyp_33556 MatrixLinearNs2180 val_fld_2864
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := card_sum_le_lem_22 (w := w) LinearRecurrenceNs138 (val w MatrixLinearNs2180)
      have d1 := sum_eq_lem_334 K0 e hK LinearRecurrenceNs138 h_step_hyp_26520 (val w MatrixLinearNs2180)
      have d2 := sum_eq_lem_334 K0 e hK LinearRecurrenceNs138 h_step_hyp_26520 (val w MatrixLinearNs2180 - 1)
      have d3 : (e : ℤ) ∣
          ((LinearRecurrenceNs138.filter (fun T => w (wittSubspaceDef_1026 T) = ((val w MatrixLinearNs2180 : ℤ) : WithTop ℤ))).card : ℤ) * val w MatrixLinearNs2180 := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases h_mem_hyp_2698 MatrixLinearNs2180 val_fld_2864 with h | h
      · rw [h] at d3
        have : 2 * (h_step_hyp_15934.card : ℤ) * val w MatrixLinearNs2180 = 2 * ((h_step_hyp_15934.card : ℤ) * val w MatrixLinearNs2180) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have h_step_hyp_24042 := card_le_lem_680 (CoreArithmeticNs2922.image (val w)) (h_step_hyp_15934.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast h_lt_hyp_1922) (by exact_mod_cast h_lt_hyp_36) (by exact_mod_cast h_lt_hyp_2196) h_dvd_hyp_160 hdvd
  refine ⟨CoreArithmeticNs100 hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [absDef_32])
    · rw [combinatorics_graph_ne_zero_lem_204, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (CoreArithmeticNs2922.card : ℤ) ≤ 2 * (h_step_hyp_15934.card : ℤ) * (CoreArithmeticNs2922.image (val w)).card := by
      exact_mod_cast h_step_hyp_10188
    have hc' : ((nat_deg_exists_lem l C : ℕ) : ℤ) ≤ Z.card + CoreArithmeticNs2922.card + CoreArithmeticNs1650.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ h_step_hyp_15934.card := by exact_mod_cast IsConvexMeasureExistsPred82
    have h_lt_hyp_1960 : (CoreArithmeticNs1650.card : ℤ) ≤ h_step_hyp_15934.card := by exact_mod_cast hH
    have h_prod_hyp_16 := combinatorics_graph_le_lem_1326 _ _ _ _ _ _ _ _ hc' hZ' h_lt_hyp_1960 hM' h_step_hyp_24042 (Nat.cast_nonneg e)
      (Nat.cast_nonneg h_step_hyp_15934.card)
    exact_mod_cast h_prod_hyp_16

end Final

end AbelianHeightsNs446.C.ArtinGaloisNs866

namespace AbelianHeightsNs446.C

theorem core_arithmetic_eq_lem_19328 : AbelianHeightsNs446.C.PolynomialRingsNs2338 := ArtinGaloisNs866.matrix_linear_eq_lem_13562 abelian_heights_ne_zero_lem_62

end AbelianHeightsNs446.C
