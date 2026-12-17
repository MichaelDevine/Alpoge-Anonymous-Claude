module

public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureFilterDistLt
public import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_223
variable {T : aux_sym_223} {A B n : T.Sub Unit}

theorem aux_ne_lem_64 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  AuxStruct262.aux_ne_lem_71 (N := T.toAuxStruct262) ⟨A, hA⟩ ⟨B, hB⟩

theorem aux_eq_lem_1732 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (aux_sym_6589 : T.toAuxStruct262.aux_sym_10069 B ≤ T.toAuxStruct262.aux_sym_10069 A) : A = B := by
  refine le_antisymm h (T.strict ?_)
  have e := aux_eq_lem_9079 hB hA h
  have z : (T.rel B A).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 z).resolve_right (aux_ne_lem_64 hB hA)

theorem aux_le_lem_2134 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) :
    A ≤ B := by
  refine T.strict (((ENNReal.toReal_eq_zero_iff _).1 ?_).resolve_right hfin)
  refine le_antisymm (le_of_not_gt fun hpos => ?_) ENNReal.toReal_nonneg
  linarith [h _ (half_pos hpos)]

theorem aux_eq_lem_7377 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    (T.rel (T.aux_sym_9569 (-ε) n) n).toReal = ε := by
  have hC := T.fld_1412 _ hn
  have le : n ≤ T.aux_sym_9569 (-ε) n := (aux_eq_lem_845 hC).ge.trans (aux_sym_9837 (by linarith) hC)
  rw [aux_eq_lem_9079 (aux_mem_lem_1060 _ hn) hn le, card_eq_lem_172 _ hn]
  simp

theorem aux_le_lem_6588 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.aux_sym_9569 (-ε) n) : A ≤ n := by
  have fin : ∀ ε, T.rel (T.aux_sym_9569 (-ε) n) n ≠ ∞ := fun ε =>
    aux_ne_lem_64 (aux_mem_lem_1060 _ hn) hn
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.aux_sym_9569 (-ε) n) n := fun ε hε => by
    simpa only [T.aux_sym_7315 (h ε hε), zero_add] using T.aux_le_lem_7259 A (T.aux_sym_9569 (-ε) n) n
  refine aux_le_lem_2134 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε => ?_
  rw [← aux_eq_lem_7377 hn hε.le]
  exact ENNReal.toReal_mono (fin ε) (key ε hε)

theorem aux_sym_388.aux_sym_9569 {φ : ℝ} (h : T.aux_sym_388 n φ) (hn : n ∈ T.C Unit) (t : ℝ) :
    T.aux_sym_388 (T.aux_sym_9569 t n) (φ + |t|) := by
  have ho : T.o ∈ T.C Unit := aux_mem_lem_932
  exact ⟨(aux_sym_9837 (by linarith [le_abs_self t]) ho).trans
      ((aux_lem_19528 t φ ho).trans_le ((aux_sym_4375 t (T.aux_sym_7336 _ _ ho) hn).2 h.1)),
    ((aux_sym_4375 t hn (T.aux_sym_7336 _ _ ho)).2 h.2).trans
      ((aux_lem_19528 t (-φ) ho).symm.trans_le (aux_sym_9837 (by linarith [neg_abs_le t]) ho))⟩

end aux_sym_223

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {y : aux_sym_6440 𝔏} {R φ δ : ℝ}

theorem aux_le_lem_1704 (hy : y.AuxNs381 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (y.step β)) ≤ n) : (v.fld_2693 y).pt.1 ≤ n := by
  refine aux_sym_223.aux_le_lem_2134 (aux_sym_223.aux_ne_lem_64 (v.fld_2693 y).pt.2 hn) fun δ hδ => ?_
  set z := y.aux_decl_82 δ 0 hδ
  have hz : (v.fld_2693 z).pt.1 ≤ n := (v.fld_791 z (hy.aux_lem_13000 hδ)).2 <|
    Set.forall_mem_range.2 fun β =>
      ((aux_sym_223.aux_sym_4375 _ (v.pure _).1 (v.pure _).1).2 (v.aux_sym_2528.mono (aux_sym_6440.aux_le_lem_3295 y hδ β))).trans
        (h β)
  have aux_sym_9805 : v.T.rel (v.fld_2693 y).pt.1 n ≤ v.T.rel (v.fld_2693 y).pt.1 (v.fld_2693 z).pt.1 := by
    simpa only [v.T.aux_sym_7315 hz, add_zero] using v.T.aux_le_lem_7259 _ (v.fld_2693 z).pt.1 n
  refine (ENNReal.toReal_mono (aux_sym_223.aux_ne_lem_64 (v.fld_2693 y).pt.2 (v.fld_2693 z).pt.2) aux_sym_9805).trans
    <| (aux_sym_223.dist_le_lem_31 _ _).trans <| (v.aux_lem_30343.dist_le_mul y z).trans ?_
  simpa [v.aux_sym_1852] using aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y

theorem dist_le_lem_354 (y y' : aux_sym_6440 𝔏) {n} (h0 : v.aux_sym_10069 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n AuxNs423.o := by
  have key := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o h0 v.aux_eq_zero_lem_1065
  simp only [v.aux_eq_zero_lem_492, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact aux_sym_6440.dist_le_lem_362 v.aux_sym_1852 y y'

theorem dist_le_lem_147 (y : aux_sym_6440 𝔏) {n n'} (h0 : v.aux_sym_10069 n = 0) (h_step_51736 : v.aux_sym_10069 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * aux_sym_2804 y * dist n n' := by
  have aux_sym_4556 : ∀ m, v.b 0 m = 0 := fun m => by simpa using v.aux_sym_1544 0 0 0 m
  have key := (v.dist_nnreal_eq_zero_lem y 0).2.2.2.2 n n' h0 h_step_51736
  simp only [aux_sym_4556, sub_zero] at key
  refine key.trans ?_
  gcongr
  exact aux_sym_6440.dist_le_lem_362 v.aux_sym_1852 y 0

theorem aux_eq_zero_lem_1659 (n : v.T.toAuxStruct262.X) : v.T.aux_sym_6907 (v.aux_sym_2528 ⊥) n.pt.1 = 0 := by
  rw [v.aux_eq_lem_7196]
  exact aux_sym_223.aux_eq_zero_lem_1671 n.pt.2

theorem aux_eq_zero_lem_1902 {n : v.T.toAuxStruct262.X} (h0 : v.aux_sym_10069 n = 0) :
    v.T.aux_sym_6907 (v.aux_sym_2528 ⊤) n.pt.1 = 0 := by
  have e := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at e
  rw [v.aux_eq_lem_9487, e, show v.T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 from h0, mul_zero]

theorem aux_le_lem_2525 {n : v.T.toAuxStruct262.X} (hb : v.T.aux_sym_388 n.pt.1 φ) {S S' : 𝔏}
    (h : S ≤ S') :
    |v.T.aux_sym_6907 (v.aux_sym_2528 S') n.pt.1 - v.T.aux_sym_6907 (v.aux_sym_2528 S) n.pt.1| ≤ φ * (val S' - val S) := by
  simpa only [v.aux_sym_3865] using
    aux_sym_223.aux_le_lem_4877 (v.pure S) (v.pure S') (v.aux_sym_2528.mono h) n.pt.2 hb

theorem dist_finset_le_lem_7 (hy : y.AuxNs381 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toAuxStruct262.X}
    (h0 : v.aux_sym_10069 n = 0) (hb : v.T.aux_sym_388 n.pt.1 φ) {C : ℤ → 𝔏}
    (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i) (high : ∀ i : ℤ, C i ≤ y.step (i * δ))
    {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.aux_sym_6907 (v.aux_sym_2528 (C i)) n.pt.1| ≤
      δ * (2 * dist n AuxNs423.o + φ) := by
  set z := y.aux_decl_82 δ 0 hδ
  have hz : v.b z n =
      δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.aux_sym_6907 (v.aux_sym_2528 (y.step (i * δ))) n.pt.1 := by
    rw [v.integral_eq_lem_105 z (hy.aux_lem_13000 hδ) n h0]
    exact hy.integral_finset_eq_lem_4 hδ (fun S => v.T.aux_sym_6907 (v.aux_sym_2528 S) n.pt.1) (v.aux_eq_zero_lem_1659 n)
      (v.aux_eq_zero_lem_1902 h0) hK
  have move : |v.b y n - v.b z n| ≤ 2 * δ * dist n AuxNs423.o :=
    (v.dist_le_lem_354 y z h0).trans (by
    gcongr; simpa [v.aux_sym_1852] using aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y)
  have aux_sym_3364 := finset_sum_eq_lem_33 (fun i : ℤ => val (y.step (i * δ))) (-K) (2 * K)
  rw [show -(K : ℤ) + ((2 * K : ℕ) : ℤ) = K by push_cast; ring] at aux_sym_3364
  have vb : ∀ a b : 𝔏, val a - val b ≤ 1 := fun a b => by
    linarith [aux_sym_7861.aux_sym_630 a, aux_sym_7861.aux_sym_10201 b, v.aux_sym_1852]
  have steps : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K,
      (v.T.aux_sym_6907 (v.aux_sym_2528 (y.step (i * δ))) n.pt.1 - v.T.aux_sym_6907 (v.aux_sym_2528 (C i)) n.pt.1)| ≤ φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ =>
      (v.aux_le_lem_2525 hb (high i)).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (AuxStruct315.aux_sym_5520 (low i)) _) hφ)).trans ?_
    rw [← Finset.mul_sum, aux_sym_3364]
    exact mul_le_of_le_one_right hφ (vb _ _)
  rw [Finset.sum_sub_distrib, abs_le] at steps
  rw [abs_le] at move ⊢
  have u := mul_le_mul_of_nonneg_left steps.2 hδ.le
  have w := mul_le_mul_of_nonneg_left steps.1 hδ.le
  constructor <;> linarith

end aux_sym_9762

end aux_sym_4249
