import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldValuation
import Proofs.Weierstrass.WeierstrassPolyEvalEq
import Proofs.Weierstrass.WeierstrassValuationPolyLe2
import Proofs.General.CardMultisetSumEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace aux_sym_8266.C.AuxNs2065
open Polynomial WeierstrassCurve.Affine


variable {aux_sym_1797 : Type} [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797]

theorem aux_sym_9208 (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem aux_eq_zero_lem_407 {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases aux_sym_9208 a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases aux_sym_9208 b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases aux_sym_9208 c with rfl | ⟨c, rfl⟩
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

theorem aux_le_lem_5345 (w : AddValuation aux_sym_1797 (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : aux_sym_1797) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem aux_sym_2613 {l : aux_sym_1797} (P : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (-P) = aux_sym_10735 P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem aux_eq_zero_lem_323 {l : aux_sym_1797} : aux_sym_10735 (0 : (aux_sym_7379 l).toAffine.Point) = 0 := rfl

theorem aux_eq_lem_4619 {l : aux_sym_1797} (hl : l ≠ 0) (P : (aux_sym_7379 l).toAffine.Point) (hP : P ≠ 0)
    (hx : aux_sym_10735 P = 0) : P = aux_sym_390 l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [aux_sym_10735] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [aux_sym_7379] at heq
    subst heq
    rfl

theorem aux_sym_7025 {l : aux_sym_1797} (hl : l ≠ 0) : -(aux_sym_390 l hl) = aux_sym_390 l hl := by
  unfold aux_sym_390
  rw [Point.neg_some]
  simp [negY, aux_sym_7379]

theorem aux_eq_zero_lem_1353 {l : aux_sym_1797} (hl : l ≠ 0) : 2 • (aux_sym_390 l hl) = 0 := by
  calc 2 • (aux_sym_390 l hl) = aux_sym_390 l hl + aux_sym_390 l hl := two_nsmul _
    _ = aux_sym_390 l hl + -(aux_sym_390 l hl) := by rw [aux_sym_7025]
    _ = 0 := add_neg_cancel _

theorem aux_eq_zero_lem_821 {l : aux_sym_1797} (hl : l ≠ 0) : aux_sym_10735 (aux_sym_390 l hl) = 0 := rfl

theorem aux_decl_40 (aux_sym_2909 : valuationDef_19) {l : aux_sym_1797} (hl : l ≠ 0) (aux_sym_2961 : l ≠ 1) (w : AddValuation aux_sym_1797 (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : aux_sym_1797) = 0)
    (T : (aux_sym_7379 l).toAffine.Point) (hT : n • T = 0) (aux_sym_4786 : T ≠ 0) : 0 ≤ w (aux_sym_10735 T) := by
  have h := aux_sym_2909 aux_sym_1797 (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl aux_sym_2961 T n hn hT aux_sym_4786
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

theorem aux_le_lem_3022 {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem aux_le_lem_3993 {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases aux_sym_9208 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem aux_le_lem_7515 {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases aux_sym_9208 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem aux_eq_lem_12606 {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases aux_sym_9208 X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases aux_sym_9208 Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h_step_48525 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure AuxNs1802 (l : aux_sym_1797) (w : AddValuation aux_sym_1797 (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  aux_sym_2961 : l ≠ 1
  aux_sym_2909 : valuationDef_19
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : aux_sym_1797) = 0
  aux_sym_5848 : w (2 : aux_sym_1797) = 0
  he0 : n • aux_sym_390 l hl = 0

section Main
variable {l : aux_sym_1797} {w : AddValuation aux_sym_1797 (WithTop ℤ)} {n : ℕ}

theorem AuxNs1802.aux_sym_189 (hS : AuxNs1802 l w n) {P : (aux_sym_7379 l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (aux_sym_10735 P) :=
  aux_decl_40 hS.aux_sym_2909 hS.hl hS.aux_sym_2961 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem AuxNs1802.aux_sym_4648 (hS : AuxNs1802 l w n) : w (4 : aux_sym_1797) = 0 := by
  have : (4 : aux_sym_1797) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.aux_sym_5848, add_zero]

theorem AuxNs1802.aux_eq_zero_lem_916 (hS : AuxNs1802 l w n) : w (aux_decl_67 l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [aux_decl_67, AddValuation.map_neg, h]

theorem aux_eq_lem_5243 {x : aux_sym_1797} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem AuxNs1802.aux_ne_zero_lem_827 (hS : AuxNs1802 l w n) {P : (aux_sym_7379 l).toAffine.Point} {t : ℤ}
    (h : w (aux_sym_10735 P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [aux_eq_zero_lem_323, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem aux_eq_zero_lem_2011 (hS : AuxNs1802 l w n) {P Q : (aux_sym_7379 l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (h_step_17208 : Q ≠ 0) (hwP : w (aux_sym_10735 P) = 0) (h_step_46369 : w (aux_sym_10735 Q) = 0)
    (hPQ : P ≠ Q) (h_step_43366 : P ≠ -Q) : w (aux_sym_10735 (P + Q)) = 0 ∧ w (aux_sym_10735 (P - Q)) = 0 := by
  have h := (aux_lem_31930 aux_sym_1797 l hS.hl hS.aux_sym_2961 P Q hP0 h_step_17208 hPQ h_step_43366).1
  have hs : 0 ≤ w (aux_sym_10735 P - aux_sym_10735 Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [h_step_46369])
  have hpq : w (aux_sym_10735 P * aux_sym_10735 Q) = 0 := by rw [AddValuation.map_mul, hwP, h_step_46369, add_zero]
  have hr : w (aux_sym_10735 P * aux_sym_10735 Q - l) = 0 := by
    rw [aux_eq_lem_5243 (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => h_step_43366 (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact aux_eq_zero_lem_407 (hS.aux_sym_189 (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.aux_sym_189 (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem aux_eq_zero_lem_1811 (hS : AuxNs1802 l w n) {P : (aux_sym_7379 l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (h_step_18055 : 2 • P ≠ 0) (hwP : w (aux_sym_10735 P) = 0) : w (aux_sym_10735 (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := aux_lem_10741 aux_sym_1797 l hS.hl hS.aux_sym_2961 P hP0 h_step_18055
  have hfe : (f l).eval (aux_sym_10735 P) = aux_sym_10735 P * (aux_sym_10735 P - 1) * (aux_sym_10735 P - l) := by simp [f]
  have h4 : (4 : aux_sym_1797) * (f l).eval (aux_sym_10735 P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : aux_sym_10735 (2 • P) * (4 * (f l).eval (aux_sym_10735 P)) = (aux_sym_10735 P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (aux_sym_10735 P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (aux_sym_10735 P ^ 2 - l) = 0 := by rw [aux_eq_lem_5243 (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (aux_sym_10735 P - l) = 0 := by rw [aux_eq_lem_5243 (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (aux_sym_10735 P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have aux_sym_875 : 0 ≤ w (4 * (f l).eval (aux_sym_10735 P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.aux_sym_4648, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (aux_sym_10735 (2 • P)) + w (4 * (f l).eval (aux_sym_10735 P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (aux_eq_zero_lem_407 (hS.aux_sym_189 (by rw [smul_comm, hP, smul_zero]) h_step_18055) aux_sym_875 le_rfl h3).1

def auxDef_5643 (n : ℕ) (w : AddValuation aux_sym_1797 (WithTop ℤ)) (P : (aux_sym_7379 l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (aux_sym_10735 P) = 0)

theorem aux_lem_21694 {P : (aux_sym_7379 l).toAffine.Point} (hP : auxDef_5643 n w P) : auxDef_5643 n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [aux_sym_2613]; exact h)⟩

theorem aux_lem_28992 (hS : AuxNs1802 l w n) {P Q : (aux_sym_7379 l).toAffine.Point} (hP : auxDef_5643 n w P)
    (hQ : auxDef_5643 n w Q) : auxDef_5643 n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases h_step_17208 : Q = 0
  · subst h_step_17208; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have h_step_46369 := hQ.2.resolve_left h_step_17208
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact aux_eq_zero_lem_1811 hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (aux_eq_zero_lem_2011 hS hP.1 hQ.1 hP0 h_step_17208 hwP h_step_46369 hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def AuxNs195 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (aux_sym_7379 l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (aux_sym_10735 T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (aux_lem_28992 hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (aux_lem_21694 ⟨hC a ha.1, ha.2⟩).2⟩

theorem aux_iff_lem_1966 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (aux_sym_7379 l).toAffine.Point) :
    T ∈ AuxNs195 hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (aux_sym_10735 T) = 0) := Iff.rfl

theorem aux_lem_14084 (hS : AuxNs1802 l w n) {T : (aux_sym_7379 l).toAffine.Point} (hT : n • T = 0) (aux_sym_4786 : T ≠ 0)
    (h_step_33833 : w l ≤ w (aux_sym_10735 T)) : auxDef_5643 n w (T + aux_sym_390 l hS.hl) := by
  have h_step_44887 : n • (T + aux_sym_390 l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨h_step_44887, ?_⟩
  by_cases he : T = aux_sym_390 l hS.hl
  · left; rw [he, ← two_nsmul, aux_eq_zero_lem_1353]
  right
  have hx0 : aux_sym_10735 T ≠ 0 := fun h => he (aux_eq_lem_4619 hS.hl T aux_sym_4786 h)
  have aux_sym_8036 : T + aux_sym_390 l hS.hl ≠ 0 := by
    intro h; apply he; rw [← aux_sym_7025 hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.aux_sym_189 h_step_44887 aux_sym_8036
  rw [aux_lem_21575 aux_sym_1797 l hS.hl hS.aux_sym_2961 T aux_sym_4786 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have h_step_14262 : w (aux_sym_10735 T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have h_step_10141 : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases aux_sym_9208 (w l) with h | ⟨a, ha⟩
  · exact absurd h h_step_10141
  rcases aux_sym_9208 (w (aux_sym_10735 T)) with h | ⟨b, hb⟩
  · exact absurd h h_step_14262
  rw [ha, hb] at h1 h_step_33833 ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h_step_48525 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast h_step_33833
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem aux_mem_lem_1581 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (aux_sym_7379 l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (aux_sym_4786 : T ≠ 0) (h_step_21873 : T' ≠ 0) (hw : w l ≤ w (aux_sym_10735 T)) (hw' : w l ≤ w (aux_sym_10735 T')) :
    T - T' ∈ AuxNs195 hS C hC := by
  have hu := aux_lem_28992 hS (aux_lem_14084 hS (hC T hT) aux_sym_4786 hw) (aux_lem_21694 (aux_lem_14084 hS (hC T' hT') h_step_21873 hw'))
  have he : T + aux_sym_390 l hS.hl + -(T' + aux_sym_390 l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem aux_sym_3117 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (aux_sym_7379 l).toAffine.Point} (hSC : S ∈ C) (h_step_45494 : T ∈ C) (t : ℤ)
    (aux_sym_9449 : 0 < t) (aux_sym_3877 : (t : WithTop ℤ) < w l) (h_step_53232 : w (aux_sym_10735 S) = t) (h_step_41654 : w (aux_sym_10735 T) = t) :
    S - T ∈ AuxNs195 hS C hC ∨ S + T ∈ AuxNs195 hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (AuxNs195 hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (AuxNs195 hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.aux_ne_zero_lem_827 h_step_53232
  have aux_sym_4786 : T ≠ 0 := hS.aux_ne_zero_lem_827 h_step_41654
  have h := (aux_lem_31930 aux_sym_1797 l hS.hl hS.aux_sym_2961 S T hS0 aux_sym_4786 h1 h2).2
  have hb : w (4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.aux_sym_4648, hS.aux_eq_zero_lem_916, h_step_53232, h_step_41654,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (aux_sym_10735 S + aux_sym_10735 T) := AddValuation.map_le_add w h_step_53232.ge h_step_41654.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (aux_sym_10735 S * aux_sym_10735 T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, h_step_53232, h_step_41654, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact aux_le_lem_3993 aux_sym_3877
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.aux_sym_5848, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := aux_le_lem_3022 e1 e2
  have hR : w (2 * (aux_sym_10735 S + aux_sym_10735 T) * (aux_sym_10735 S * aux_sym_10735 T + l) + 4 * aux_decl_67 l * aux_sym_10735 S * aux_sym_10735 T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (aux_sym_10735 S - aux_sym_10735 T) := AddValuation.map_le_sub w h_step_53232.ge h_step_41654.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (aux_sym_10735 (S + T)) :=
    aux_le_lem_7515 (hS.aux_sym_189 (by rw [nsmul_add, hC S hSC, hC T h_step_45494, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC h_step_45494, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (aux_sym_10735 (S - T)) :=
    aux_le_lem_7515 (hS.aux_sym_189 (by rw [nsmul_sub, hC S hSC, hC T h_step_45494, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC h_step_45494, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (aux_sym_10735 (S + T) + aux_sym_10735 (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (aux_sym_10735 S - aux_sym_10735 T) := by
    rw [two_nsmul]; exact aux_le_lem_3022 hs hs
  have := aux_le_lem_3022 hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem aux_eq_lem_10798 (hS : AuxNs1802 l w n) {T1 S : (aux_sym_7379 l).toAffine.Point} (hS0 : S ≠ 0)
    (h_step_53232 : w (aux_sym_10735 S) = 0) (t1 : ℤ) (aux_sym_9449 : 0 < t1) (aux_sym_3877 : (t1 : WithTop ℤ) < w l)
    (h_step_41654 : w (aux_sym_10735 T1) = t1) :
    w (aux_sym_10735 (T1 + S)) + w (aux_sym_10735 (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have aux_sym_4786 : T1 ≠ 0 := hS.aux_ne_zero_lem_827 h_step_41654
  have aux_sym_8036 : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [h_step_53232] at h_step_41654; exact aux_sym_8036 (by exact_mod_cast h_step_41654.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [aux_sym_2613, h_step_53232] at h_step_41654; exact aux_sym_8036 (by exact_mod_cast h_step_41654.symm)
  have h := (aux_lem_31930 aux_sym_1797 l hS.hl hS.aux_sym_2961 T1 S aux_sym_4786 hS0 h1 h2).1
  have hd : w (aux_sym_10735 T1 - aux_sym_10735 S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, h_step_53232, h_step_41654]; exact_mod_cast aux_sym_9449), AddValuation.map_neg, h_step_53232]
  have hp : w (aux_sym_10735 T1 * aux_sym_10735 S) = t1 := by rw [AddValuation.map_mul, h_step_41654, h_step_53232, add_zero]
  have hr : w (aux_sym_10735 T1 * aux_sym_10735 S - l) = t1 := by rw [aux_eq_lem_5243 (by rw [hp]; exact aux_sym_3877), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem aux_eq_lem_5124 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (aux_sym_7379 l).toAffine.Point} (h_step_45494 : T ∈ C) (t : ℤ) (aux_sym_9449 : 0 < t)
    (aux_sym_3877 : (t : WithTop ℤ) < w l) (h_step_41654 : w (aux_sym_10735 T) = t) {S' : (aux_sym_7379 l).toAffine.Point}
    (hS' : S' ∈ AuxNs195 hS C hC) : w (aux_sym_10735 (T + S')) = t := by
  have hfin : (AuxNs195 hS C hC : Set (aux_sym_7379 l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (aux_sym_7379 l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, aux_sym_2099⟩ := Set.exists_min_image _ (fun S => w (aux_sym_10735 (T + S))) hfin
    ⟨0, (AuxNs195 hS C hC).zero_mem⟩
  have h_step_28056 : T + S1 ∈ C := C.add_mem h_step_45494 hS1.1
  have hle : w (aux_sym_10735 (T + S1)) ≤ t := by
    have := aux_sym_2099 0 (AuxNs195 hS C hC).zero_mem; rwa [add_zero, h_step_41654] at this
  have h_step_31187 : T + S1 ∉ AuxNs195 hS C hC := by
    intro h
    have h' : T ∈ AuxNs195 hS C hC := by
      have := (AuxNs195 hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.aux_ne_zero_lem_827 h_step_41654 h0
    · rw [h_step_41654] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have h_step_53901 : T + S1 ≠ 0 := fun h => h_step_31187 (h ▸ (AuxNs195 hS C hC).zero_mem)
  have hnn : 0 ≤ w (aux_sym_10735 (T + S1)) := hS.aux_sym_189 (hC _ h_step_28056) h_step_53901
  have aux_sym_8036 : w (aux_sym_10735 (T + S1)) ≠ 0 := fun h => h_step_31187 ⟨h_step_28056, Or.inr h⟩
  rcases aux_sym_9208 (w (aux_sym_10735 (T + S1))) with h | ⟨t1, aux_sym_799⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [aux_sym_799] at hle hnn aux_sym_8036
  have h_step_31335 : t1 ≤ t := by exact_mod_cast hle
  have h_step_6260 : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => aux_sym_8036 (by rw [h]; rfl)
    omega
  have h_step_4052 : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle aux_sym_3877
  have key : ∀ S ∈ AuxNs195 hS C hC, w (aux_sym_10735 (T + S1 + S)) = t1 := by
    intro S h_step_50624
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, aux_sym_799]
    have hp := aux_eq_lem_10798 hS hS0 (h_step_50624.2.resolve_left hS0) t1 h_step_6260 h_step_4052 aux_sym_799
    have a1 : w (aux_sym_10735 (T + S1)) ≤ w (aux_sym_10735 (T + S1 + S)) := by
      have := aux_sym_2099 (S1 + S) ((AuxNs195 hS C hC).add_mem hS1 h_step_50624); rwa [← add_assoc] at this
    have a2 : w (aux_sym_10735 (T + S1)) ≤ w (aux_sym_10735 (T + S1 - S)) := by
      have := aux_sym_2099 (S1 - S) ((AuxNs195 hS C hC).sub_mem hS1 h_step_50624); rwa [← add_sub_assoc] at this
    rw [aux_sym_799] at a1 a2
    exact aux_eq_lem_12606 a1 a2 hp
  have h_step_23726 : w (aux_sym_10735 T) = t1 := by
    have := key (-S1) ((AuxNs195 hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((AuxNs195 hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [h_step_41654] at h_step_23726; exact h_step_23726.symm

end Main

section Count
variable {l : aux_sym_1797} {w : AddValuation aux_sym_1797 (WithTop ℤ)}

def val (w : AddValuation aux_sym_1797 (WithTop ℤ)) (T : (aux_sym_7379 l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (aux_sym_10735 T))

theorem aux_eq_lem_14996 {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases aux_sym_9208 X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem aux_iff_lem_175 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases aux_sym_9208 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem aux_iff_lem_1324 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases aux_sym_9208 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem card_sum_le_of_finset_lem_3 (aux_sym_8737 : Finset (aux_sym_7379 l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ aux_sym_8737.filter (fun T => w (aux_sym_10735 T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ aux_sym_8737.filter (fun T => w (aux_sym_10735 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (aux_sym_8737.filter (fun T => w (aux_sym_10735 T) ≤ (t : WithTop ℤ)))
    (fun T => w (aux_sym_10735 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => aux_iff_lem_175 (w (aux_sym_10735 T)) t),
    Finset.filter_congr (fun T _ => aux_iff_lem_1324 (w (aux_sym_10735 T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem mem_of_poly_subfield_lem (K0 : Subfield aux_sym_1797) (s : Multiset aux_sym_1797)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem aux_sym_496 (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) (aux_sym_8737 : Finset (aux_sym_7379 l).toAffine.Point)
    (hCs : (aux_sym_8737 : Set (aux_sym_7379 l).toAffine.Point) = auxDef_8330 l C) :
    aux_sym_10647 l C = ((aux_sym_8737.val.map aux_sym_10735).map fun x => X - Polynomial.C x).prod := by
  rw [aux_sym_10647, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem sum_lem_29 (K0 : Subfield aux_sym_1797) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (aux_sym_8737 : Finset (aux_sym_7379 l).toAffine.Point)
    (h_step_36023 : ∀ i, (((aux_sym_8737.val.map aux_sym_10735).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ aux_sym_8737.filter (fun T => w (aux_sym_10735 T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (aux_sym_8737.val.map aux_sym_10735) → ∀ z : ℤ,
      w ((aux_sym_8737.val.map aux_sym_10735).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have aux_sym_7472 := mem_of_poly_subfield_lem K0 _ h_step_36023 m hm
    have aux_sym_8036 : (aux_sym_8737.val.map aux_sym_10735).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ aux_sym_7472 aux_sym_8036
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := aux_sym_8266.G.aux_lem_954 aux_sym_1797 w (aux_sym_8737.val.map aux_sym_10735) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ aux_sym_10735)
      (q := fun T => w (aux_sym_10735 T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (aux_eq_lem_14996 (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section AuxNs896
variable {l : aux_sym_1797} {w : AddValuation aux_sym_1797 (WithTop ℤ)} {n : ℕ}

theorem card_eq_of_finset_lem_19 (hS : AuxNs1802 l w n) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (aux_sym_8737 : Finset (aux_sym_7379 l).toAffine.Point)
    (hCs : ∀ T, T ∈ aux_sym_8737 ↔ T ∈ C ∧ T ≠ 0) (h_step_14048 : Finset (aux_sym_7379 l).toAffine.Point)
    (h_step_45322 : ∀ T, T ∈ h_step_14048 ↔ T ∈ AuxNs195 hS C hC) {aux_sym_8380 : (aux_sym_7379 l).toAffine.Point} (aux_sym_4786 : aux_sym_8380 ∈ C) (t : ℤ)
    (aux_sym_9449 : 0 < t) (aux_sym_3877 : (t : WithTop ℤ) < w l) (h_step_4161 : w (aux_sym_10735 aux_sym_8380) = t) :
    (aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = (t : WithTop ℤ))).card = h_step_14048.card ∨
      (aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = (t : WithTop ℤ))).card = 2 * h_step_14048.card := by
  classical
  have h_step_54585 : (h_step_14048.image (fun S => aux_sym_8380 + S)).card = h_step_14048.card :=
    Finset.card_image_of_injective _ (add_right_injective aux_sym_8380)
  have h_step_30259 : (h_step_14048.image (fun S => -aux_sym_8380 + S)).card = h_step_14048.card :=
    Finset.card_image_of_injective _ (add_right_injective (-aux_sym_8380))
  have hwn : w (aux_sym_10735 (-aux_sym_8380)) = t := by rw [aux_sym_2613]; exact h_step_4161
  have hL : aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = (t : WithTop ℤ)) =
      h_step_14048.image (fun S => aux_sym_8380 + S) ∪ h_step_14048.image (fun S => -aux_sym_8380 + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, h_step_45322]
    constructor
    · rintro ⟨⟨h_step_45494, _⟩, h_step_41654⟩
      rcases aux_sym_3117 hS C hC h_step_45494 aux_sym_4786 t aux_sym_9449 aux_sym_3877 h_step_41654 h_step_4161 with h | h
      · left; exact ⟨T - aux_sym_8380, h, by abel⟩
      · right; exact ⟨T + aux_sym_8380, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := aux_eq_lem_5124 hS C hC aux_sym_4786 t aux_sym_9449 aux_sym_3877 h_step_4161 hS'
        exact ⟨⟨C.add_mem aux_sym_4786 hS'.1, hS.aux_ne_zero_lem_827 hw⟩, hw⟩
      · have hw := aux_eq_lem_5124 hS C hC (C.neg_mem aux_sym_4786) t aux_sym_9449 aux_sym_3877 hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem aux_sym_4786) hS'.1, hS.aux_ne_zero_lem_827 hw⟩, hw⟩
  rw [hL]
  by_cases hm : -aux_sym_8380 - aux_sym_8380 ∈ AuxNs195 hS C hC
  · left
    have hsub : h_step_14048.image (fun S => -aux_sym_8380 + S) ⊆ h_step_14048.image (fun S => aux_sym_8380 + S) := by
      intro T hT
      simp only [Finset.mem_image, h_step_45322] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-aux_sym_8380 - aux_sym_8380 + S, (AuxNs195 hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, h_step_54585]
  · right
    have hd : Disjoint (h_step_14048.image (fun S => aux_sym_8380 + S)) (h_step_14048.image (fun S => -aux_sym_8380 + S)) := by
      rw [Finset.disjoint_left]
      intro T h_step_8167 h_step_39657
      simp only [Finset.mem_image, h_step_45322] at h_step_8167 h_step_39657
      obtain ⟨S, hS', rfl⟩ := h_step_8167
      obtain ⟨S', hS'', h⟩ := h_step_39657
      apply hm
      have he : -aux_sym_8380 - aux_sym_8380 = S - S' := by
        rw [show -aux_sym_8380 - aux_sym_8380 = (-aux_sym_8380 + S') - S' - aux_sym_8380 by abel, h]; abel
      rw [he]; exact (AuxNs195 hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, h_step_54585, h_step_30259]; ring

theorem card_le_of_finset_lem_34 (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (h_step_39866 : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left h_step_39866 _
  have h_step_30515 : 0 < K := by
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
    have h_step_30231 : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h_step_30231 h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, h_step_25290, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left h_step_25290 this
    constructor
    · by_contra aux_sym_6142; rw [not_lt] at aux_sym_6142
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le aux_sym_6142
      linarith
    · by_contra aux_sym_6142; rw [not_lt] at aux_sym_6142
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left aux_sym_6142 he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end AuxNs896

theorem aux_le_lem_4588 (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (aux_sym_5944 : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (h_step_21305 : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left h_step_21305 (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem aux_lem_32275 (aux_sym_2909 : valuationDef_19) : aux_sym_11020 := by
  intro aux_sym_1797 _ _ _ w l hl aux_sym_2961 C _ K0 e wl h_step_16116 hwl h_step_53748 h_step_10913 h_step_36023 hK
  classical
  have h_step_38920 : ∀ T ∈ C, aux_sym_61 l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (aux_sym_7379 l).toAffine.Point) =
        ((0 : C) : (aux_sym_7379 l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * aux_sym_61 l C) • T = 0 := by
    intro T hT; rw [mul_smul, h_step_38920 T hT, smul_zero]
  have h_step_7190 : 0 < aux_sym_61 l C := Nat.card_pos
  have h_step_8273 : 0 ≤ w (2 : aux_sym_1797) := by
    have := aux_le_lem_5345 w 2; simpa using this
  have hsplit := h_step_16116
  rw [AddValuation.map_mul] at hsplit
  have aux_sym_5848 : w (2 : aux_sym_1797) = 0 :=
    (aux_eq_zero_lem_407 h_step_8273 (aux_le_lem_5345 w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have h_step_32541 : 0 < w l := by rw [hwl]; exact_mod_cast h_step_53748
  have hS : AuxNs1802 l w (2 * aux_sym_61 l C) :=
    { hl := hl, aux_sym_2961 := aux_sym_2961, aux_sym_2909 := aux_sym_2909, hwl := h_step_32541, hn := by omega,
      hwn := by push_cast; exact h_step_16116, aux_sym_5848 := aux_sym_5848,
      he0 := by rw [mul_comm, mul_smul, aux_eq_zero_lem_1353, smul_zero] }
  obtain ⟨k, hk⟩ := hK l h_step_10913 hl
  rw [hwl] at hk
  have h_step_527 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have h_step_1284 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at h_step_527; simp at h_step_527; omega
    · exact h
  have h_step_37804 : (e : ℤ) ∣ (wl : ℤ) := ⟨k, h_step_527⟩
  have hfin : (C : Set (aux_sym_7379 l).toAffine.Point).Finite := Set.toFinite _
  have h_step_27840 : (AuxNs195 hS C hC : Set (aux_sym_7379 l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set aux_sym_8737 := hfin.toFinset.erase 0 with h_step_33506
  have hCs : ∀ T, T ∈ aux_sym_8737 ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [h_step_33506, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have h_step_849 : (aux_sym_8737 : Set (aux_sym_7379 l).toAffine.Point) = auxDef_8330 l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set h_step_14048 := h_step_27840.toFinset with h_step_54410
  have h_step_45322 : ∀ T, T ∈ h_step_14048 ↔ T ∈ AuxNs195 hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : aux_sym_61 l C = aux_sym_8737.card + 1 := by
    rw [h_step_33506, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), aux_sym_61,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (AuxNs195 hS C hC) = h_step_14048.card := by
    rw [h_step_54410, ← Set.ncard_eq_toFinset_card _ h_step_27840, ← Nat.card_coe_set_eq]
    rfl
  have h_step_46541 : 0 < h_step_14048.card := Finset.card_pos.2 ⟨0, (h_step_45322 0).2 (AuxNs195 hS C hC).zero_mem⟩
  have h_step_23452 : ∀ i, (((aux_sym_8737.val.map aux_sym_10735).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← aux_sym_496 C aux_sym_8737 h_step_849]; exact h_step_36023 i

  have hnn : ∀ T ∈ aux_sym_8737, 0 ≤ w (aux_sym_10735 T) := fun T hT =>
    hS.aux_sym_189 (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = 0) with h_step_28647
  set aux_sym_7899 := aux_sym_8737.filter (fun T => 0 < w (aux_sym_10735 T) ∧ w (aux_sym_10735 T) < w l) with h_step_39420
  set aux_sym_4240 := aux_sym_8737.filter (fun T => w l ≤ w (aux_sym_10735 T)) with h_step_18864
  have hcover : aux_sym_8737.card ≤ Z.card + aux_sym_7899.card + aux_sym_4240.card := by
    have hsub : aux_sym_8737 ⊆ Z ∪ aux_sym_7899 ∪ aux_sym_4240 := by
      intro T hT
      simp only [h_step_28647, h_step_39420, h_step_18864, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (aux_sym_10735 T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc aux_sym_8737.card ≤ (Z ∪ aux_sym_7899 ∪ aux_sym_4240).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ aux_sym_7899).card + aux_sym_4240.card := Finset.card_union_le _ _
      _ ≤ Z.card + aux_sym_7899.card + aux_sym_4240.card := by have := Finset.card_union_le Z aux_sym_7899; omega
  have aux_sym_5944 : Z.card + 1 ≤ h_step_14048.card := by
    have hsub : Z ⊆ h_step_14048.erase 0 := by
      intro T hT
      rw [h_step_28647, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, h_step_45322]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((h_step_45322 0).2 (AuxNs195 hS C hC).zero_mem)] at this
    omega
  have hH : aux_sym_4240.card ≤ h_step_14048.card := by
    rcases aux_sym_4240.eq_empty_or_nonempty with h | ⟨T1, aux_sym_9572⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [h_step_18864, Finset.mem_filter, hCs] at aux_sym_9572
    have hsub : aux_sym_4240 ⊆ h_step_14048.image (fun S => T1 + S) := by
      intro T hT
      rw [h_step_18864, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (h_step_45322 _).2 (aux_mem_lem_1581 hS C hC hT.1.1 aux_sym_9572.1.1 hT.1.2 aux_sym_9572.1.2 hT.2 aux_sym_9572.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h_step_29544 : ∀ aux_sym_8380 ∈ aux_sym_7899, 0 < val w aux_sym_8380 ∧ ((val w aux_sym_8380 : ℤ) : WithTop ℤ) < w l ∧
      w (aux_sym_10735 aux_sym_8380) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ) ∧ aux_sym_8380 ∈ C := by
    intro aux_sym_8380 aux_sym_4786
    rw [h_step_39420, Finset.mem_filter, hCs] at aux_sym_4786
    obtain ⟨⟨h_step_45494, _⟩, h0, hl'⟩ := aux_sym_4786
    have aux_sym_8036 : w (aux_sym_10735 aux_sym_8380) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (aux_sym_10735 aux_sym_8380) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ) := (aux_eq_lem_14996 aux_sym_8036).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, h_step_45494⟩
    rw [heq] at h0; exact_mod_cast h0
  have h_step_34792 : ∀ aux_sym_8380 ∈ aux_sym_7899,
      (aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ))).card = h_step_14048.card ∨
        (aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ))).card = 2 * h_step_14048.card := by
    intro aux_sym_8380 aux_sym_4786
    obtain ⟨h0, hl', heq, h_step_45494⟩ := h_step_29544 aux_sym_8380 aux_sym_4786
    exact card_eq_of_finset_lem_19 hS C hC aux_sym_8737 hCs h_step_14048 h_step_45322 h_step_45494 _ h0 hl' heq
  have h_step_8966 : aux_sym_7899.card ≤ (2 * h_step_14048.card) * (aux_sym_7899.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨aux_sym_8380, aux_sym_4786, rfl⟩ := ht
    have hsub : aux_sym_7899.filter (fun T => val w T = val w aux_sym_8380) ⊆
        aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := h_step_29544 T hT.1
      have h_step_9608 := hT.1
      rw [h_step_39420, Finset.mem_filter] at h_step_9608
      rw [Finset.mem_filter]
      exact ⟨h_step_9608.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases h_step_34792 aux_sym_8380 aux_sym_4786 with h | h <;> omega
  have hdvd : ∀ t ∈ aux_sym_7899.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (h_step_14048.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨aux_sym_8380, aux_sym_4786, rfl⟩ := ht
    obtain ⟨h0, hl', heq, h_step_45494⟩ := h_step_29544 aux_sym_8380 aux_sym_4786
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := card_sum_le_of_finset_lem_3 (w := w) aux_sym_8737 (val w aux_sym_8380)
      have d1 := sum_lem_29 K0 e hK aux_sym_8737 h_step_23452 (val w aux_sym_8380)
      have d2 := sum_lem_29 K0 e hK aux_sym_8737 h_step_23452 (val w aux_sym_8380 - 1)
      have d3 : (e : ℤ) ∣
          ((aux_sym_8737.filter (fun T => w (aux_sym_10735 T) = ((val w aux_sym_8380 : ℤ) : WithTop ℤ))).card : ℤ) * val w aux_sym_8380 := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases h_step_34792 aux_sym_8380 aux_sym_4786 with h | h
      · rw [h] at d3
        have : 2 * (h_step_14048.card : ℤ) * val w aux_sym_8380 = 2 * ((h_step_14048.card : ℤ) * val w aux_sym_8380) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have h_step_21305 := card_le_of_finset_lem_34 (aux_sym_7899.image (val w)) (h_step_14048.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast h_step_46541) (by exact_mod_cast h_step_1284) (by exact_mod_cast h_step_53748) h_step_37804 hdvd
  refine ⟨AuxNs195 hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [aux_sym_390])
    · rw [aux_eq_zero_lem_821, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (aux_sym_7899.card : ℤ) ≤ 2 * (h_step_14048.card : ℤ) * (aux_sym_7899.image (val w)).card := by
      exact_mod_cast h_step_8966
    have hc' : ((aux_sym_61 l C : ℕ) : ℤ) ≤ Z.card + aux_sym_7899.card + aux_sym_4240.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ h_step_14048.card := by exact_mod_cast aux_sym_5944
    have h_step_47210 : (aux_sym_4240.card : ℤ) ≤ h_step_14048.card := by exact_mod_cast hH
    have h_step_30417 := aux_le_lem_4588 _ _ _ _ _ _ _ _ hc' hZ' h_step_47210 hM' h_step_21305 (Nat.cast_nonneg e)
      (Nat.cast_nonneg h_step_14048.card)
    exact_mod_cast h_step_30417

end Final

end aux_sym_8266.C.AuxNs2065

namespace aux_sym_8266.C

theorem aux_lem_25090 : aux_sym_8266.C.aux_sym_11020 := AuxNs2065.aux_lem_32275 aux_lem_7645

end aux_sym_8266.C
