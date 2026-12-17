module

public import Proofs.Measure.MeasureIntegralFilterExists
public import Proofs.Measure.MeasureTendstoNhdsLt
public import Proofs.Measure.MeasureIntegralFilterEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace aux_sym_223
variable {T : aux_sym_223} {A B n : T.Sub Unit}

theorem aux_ne_lem_64 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.aux_le_lem_7259 A _ B)

theorem aux_eq_lem_1732 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (aux_sym_6589 : T.toAuxStruct262.aux_sym_10069 B ≤ T.toAuxStruct262.aux_sym_10069 A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.aux_lem_13520 Unit lt).not_ge aux_sym_6589)

theorem aux_le_lem_2134 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg

theorem aux_eq_lem_7377 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.aux_sym_9569 (-ε) n) n).toReal = ε := by
  have hC := T.fld_1412 _ hn
  have le : n ≤ T.aux_sym_9569 (-ε) n := (aux_eq_lem_845 hC).ge.trans (aux_sym_9837 (by linarith) hC)
  have := aux_eq_lem_10697 (aux_mem_lem_1060 (-ε) hn) hn
  rw [aux_sym_204, T.aux_sym_7315 le, card_eq_lem_172 _ hn] at this
  simpa using this

theorem aux_le_lem_6588 (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.aux_sym_9569 (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.aux_sym_9569 (-ε) n) n := fun ε hε =>
    (T.aux_le_lem_7259 A _ n).trans (by rw [T.aux_sym_7315 (h ε hε), zero_add])
  have fin := fun ε => aux_ne_lem_64 (aux_mem_lem_1060 (-ε) hn) hn
  exact aux_le_lem_2134 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (aux_eq_lem_7377 hn hε.le).le

theorem aux_sym_388.aux_sym_9569 {φ : ℝ} (h : T.aux_sym_388 n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.aux_sym_388 (T.aux_sym_9569 t n) (φ + |t|) := by
  have ho := fun s => T.aux_sym_7336 s _ (aux_mem_lem_932 (T := T))
  constructor
  · refine (aux_sym_9837 (show t + φ ≤ _ by linarith [le_abs_self t]) aux_mem_lem_932).trans ?_
    rw [aux_lem_19528 _ _ aux_mem_lem_932]
    exact (aux_sym_4375 t (ho _) hn).2 h.1
  · refine le_trans ?_ (aux_sym_9837 (show _ ≤ t + -φ by linarith [neg_abs_le t]) aux_mem_lem_932)
    rw [aux_lem_19528 _ _ aux_mem_lem_932]
    exact (aux_sym_4375 t hn (ho _)).2 h.2
end aux_sym_223

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏) {y : aux_sym_6440 𝔏} {R φ δ : ℝ}

theorem aux_le_lem_1704 (hy : y.AuxNs381 R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.aux_sym_9569 (-β) (v.aux_sym_2528 (y.step β)) ≤ n) : (v.fld_2693 y).pt.1 ≤ n := by
  refine aux_sym_223.aux_le_lem_2134 (aux_sym_223.aux_ne_lem_64 (v.fld_2693 y).pt.2 hn) fun δ hδ => ?_
  have le : (v.fld_2693 (y.aux_decl_82 δ 0 hδ)).pt.1 ≤ n := by
    refine (v.fld_791 _ (hy.aux_lem_13000 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((aux_sym_223.aux_sym_4375 _ (v.pure _).1 (v.pure _).1).2 (v.aux_sym_2528.mono (aux_sym_6440.aux_le_lem_3295 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.fld_2693 y).pt.1 n ≤ v.T.rel (v.fld_2693 y).pt.1 (v.fld_2693 (y.aux_decl_82 δ 0 hδ)).pt.1 :=
    (v.T.aux_le_lem_7259 _ _ n).trans (by rw [v.T.aux_sym_7315 le, add_zero])
  have h₂ := v.aux_lem_30343.dist_le_mul y (y.aux_decl_82 δ 0 hδ)
  have h₃ := aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y
  rw [v.aux_sym_1852, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (aux_sym_223.aux_ne_lem_64 (v.fld_2693 y).pt.2 (v.fld_2693 _).pt.2) h₁).trans
    ((aux_sym_223.dist_le_lem_31 _ _).trans (h₂.trans h₃))

theorem dist_le_lem_354 (y y' : aux_sym_6440 𝔏) {n} (h0 : v.aux_sym_10069 n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n AuxNs423.o := by
  have h := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o h0 v.aux_eq_zero_lem_1065
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_362 v.aux_sym_1852 y y') dist_nonneg)

theorem dist_le_lem_147 (y : aux_sym_6440 𝔏) {n n'} (h0 : v.aux_sym_10069 n = 0) (h_step_51736 : v.aux_sym_10069 n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * aux_sym_2804 y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.aux_sym_1544 0 0 0 n
  have h := (v.dist_nnreal_eq_zero_lem y 0).2.2.2.2 n n' h0 h_step_51736
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_362 v.aux_sym_1852 y 0) dist_nonneg)

theorem aux_eq_zero_lem_1659 (n : v.T.toAuxStruct262.X) : v.T.aux_sym_6907 (v.aux_sym_2528 ⊥) n.pt.1 = 0 := by
  rw [v.aux_eq_lem_7196, aux_sym_223.aux_eq_zero_lem_1671 n.pt.2]

theorem aux_eq_zero_lem_1902 {n : v.T.toAuxStruct262.X} (h0 : v.aux_sym_10069 n = 0) : v.T.aux_sym_6907 (v.aux_sym_2528 ⊤) n.pt.1 = 0 := by
  have := aux_sym_223.card_eq_lem_13 (ι := Unit) n.pt.2
  rw [aux_sym_223.aux_eq_lem_16223] at this
  rw [v.aux_eq_lem_9487, this]
  exact mul_eq_zero_of_right _ h0

theorem aux_le_lem_2525 {n : v.T.toAuxStruct262.X} (hb : v.T.aux_sym_388 n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.aux_sym_6907 (v.aux_sym_2528 S') n.pt.1 - v.T.aux_sym_6907 (v.aux_sym_2528 S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.aux_sym_3865, ← v.aux_sym_3865]
  exact aux_sym_223.aux_le_lem_4877 (v.pure S) (v.pure S') (v.aux_sym_2528.mono h) n.pt.2 hb

theorem dist_finset_le_lem_7 (hy : y.AuxNs381 R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toAuxStruct262.X} (h0 : v.aux_sym_10069 n = 0)
    (hb : v.T.aux_sym_388 n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.aux_sym_6907 (v.aux_sym_2528 (C i)) n.pt.1| ≤
      δ * (2 * dist n AuxNs423.o + φ) := by
  have h₁ := v.dist_le_lem_354 y (y.aux_decl_82 δ 0 hδ) h0
  have h₂ := aux_sym_6440.dist_le_lem_299 (θ := 0) hδ y
  rw [v.aux_sym_1852, Real.sqrt_one, mul_one] at h₂
  rw [v.integral_eq_lem_105 _ (hy.aux_lem_13000 hδ) n h0, hy.integral_finset_eq_lem_4 hδ (fun S => v.T.aux_sym_6907 (v.aux_sym_2528 S) n.pt.1)
    (v.aux_eq_zero_lem_1659 n) (v.aux_eq_zero_lem_1902 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.aux_sym_6907 (v.aux_sym_2528 (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.aux_sym_6907 (v.aux_sym_2528 (C i)) n.pt.1| ≤ φ := by
    have aux_sym_3364 := finset_sum_eq_lem_33 (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at aux_sym_3364
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.aux_le_lem_2525 hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (AuxStruct315.aux_sym_5520 (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, aux_sym_3364]
          refine mul_le_of_le_one_right hφ ?_
          linarith [aux_sym_7861.aux_sym_630 (y.step ((-K + 1 : ℤ) * δ)), aux_sym_7861.aux_sym_10201 (y.step ((K + 1 : ℤ) * δ)),
            v.aux_sym_1852]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := AuxNs423.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end aux_sym_9762

end aux_sym_4249
