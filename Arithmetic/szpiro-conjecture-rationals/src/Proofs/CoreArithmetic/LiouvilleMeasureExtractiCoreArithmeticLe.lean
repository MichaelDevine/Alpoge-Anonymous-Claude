module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCountCardLeMvpoly
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

theorem core_arithmetic_le_of_log_lem_36 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have hc : Tendsto (fun m : ℕ => Real.log (n + 1) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg (by simp; positivity)) m.cast_nonneg)
      ?_ (by simpa using hl.add hc)
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast
    linarith
  refine ge_of_tendsto (x := atTop) (f := fun m : ℕ => b + C * (Real.log ((m * n : ℕ) + 1) / m))
    (by simpa using (h1.const_mul C).const_add b) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_left ((h m hm).trans_eq ?_) hm'
  field_simp

namespace CoreArithmeticNs1488
variable (φ : CoreArithmeticNs1488 V)

theorem core_arithmetic_ne_zero_lem_78 (T : (∀ v, X v) → ℚ) : φ.val (tensorPower 0 T) = 0 := by
  have one {Y : V → Type} (U : (∀ v, Y v) → ℚ) : tensorPower 0 U ≠ 0 := fun h => by
    simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have res {Y Z : V → Type} [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] (U : (∀ v, Y v) → ℚ) (W : (∀ v, Z v) → ℚ) :
      φ.val (tensorPower 0 U) ≤ φ.val (tensorPower 0 W) :=
    φ.mono (core_arithmetic_prop_lem_974 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensorPower]) (by simp)) (one U)
  have h := φ.pow 0 (one T)
  rw [Nat.cast_zero, zero_mul] at h
  exact le_antisymm ((res _ _).trans_eq h) (h.ge.trans (res _ _))

theorem core_arithmetic_le_lem_6524 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0) : φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (core_arithmetic_eq_lem_10498 c T n τ) h).trans_eq ?_
  rcases n with _ | n
  · simp [core_arithmetic_ne_zero_lem_78]
  · refine φ.pow _ ?_
    rintro rfl
    obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    exact sum_ne_zero_lem_68 hz (by simp [tensorPower])

def CoreArithmeticNs2646 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
    φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem CoreArithmeticNs2646.log_card_sum_le_lem_54 (h : φ.CoreArithmeticNs2646 T wt s C)
    (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  set U : (∀ v, X v → Fin (n + 1)) → (∀ v, Fin n → X v) → ℚ := fun τ =>
    if w ≤ IsSumEqPred24 wt fun v a => τ v a then poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n fun v a => τ v a else 0 with hU
  have hsum (z : ∀ v, Fin n → X v) : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then tensorPower n T z else 0 := by
    rw [sum_eq_lem_1542 (c := fun _ a => a) U fun τ z hz => ?_]
    · have hz : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = fun a => (IsCoreArithmeticIffPred2 (fun _ a => a) z v a : ℕ) := fun _ => rfl
      simp only [hU, sum_eq_lem_1074 (c := fun _ a => a) wt hz, ite_apply, core_arithmetic_eq_lem_2220 _ T hz, Pi.zero_apply]
    · simp only [hU, ite_apply, core_arithmetic_eq_zero_lem_242 _ T hz, Pi.zero_apply, ite_self]
  obtain ⟨A, e, hA⟩ := hR.core_arithmetic_prop_lem_2 (U := ∑ τ, U τ) (fun z hz => by rw [hsum, ite_eq_left hz])
    fun z hz => by rw [hsum, ite_eq_right hz.not_ge]
  have h1 := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => ?_) (hA.matrix_linear_ne_zero_lem_18 h0)
  · rw [log_card_sum_eq_lem_6] at h1
    have h2 := φ.core_arithmetic_le_of_poly_lem_2 hA h0
    linarith
  · simp only [hU] at hτ ⊢
    split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ

theorem CoreArithmeticNs2646.le (h : φ.CoreArithmeticNs2646 T wt s C)
    (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) : φ.val R + w ≤ n * s := by
  refine core_arithmetic_le_of_log_lem_36 (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) (n := n) fun m _ => ?_
  have hm : PolynomialRingsNs1934 (tensorPower m R) (fun _ => m * w) (tensorPower (m * n) T) fun z => ∑ v, ∑ k, wt v (z v k) := by
    have hp : PolynomialRingsNs1934 (tensorPower m R) (fun _ => m * w) (tensorPower m (tensorPower n T)) fun z => ∑ j, ∑ v, ∑ i, wt v (z v j i) := by
      simpa using hR.tensorPower m
    refine hp.rename (fun v => (matrixMatrixDef_8 (X v) m n).symm) (fun z => by rw [← core_arithmetic_eq_lem_11818]; simp) fun z => ?_
    rw [sum_comm]
    exact (sum_congr rfl fun v _ => by rw [← sum_eq_lem_22]; simp).le
  have := h.log_card_sum_le_lem_54 hm (core_arithmetic_ne_zero_lem_650 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem abs_exists_lem_468 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, h, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  rw [div_le_iff₀' (by exact_mod_cast hn), mul_add, sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 hz), mul_sum]
  refine add_le_add (φ.core_arithmetic_le_lem_6524 h) (sum_le_sum fun v _ => ?_)
  calc ∑ i, wt v (z v i) ≤ ∑ _i : Fin n, ∑ a, |wt v a| := sum_le_sum fun i _ =>
        (le_abs_self _).trans (single_le_sum (f := fun a => |wt v a|) (fun _ _ => abs_nonneg _) (mem_univ _))
    _ = _ := by simp

theorem abs_eq_lem_896 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : φ.CoreArithmeticNs2646 T wt (φ.IsAbsExistsPred88 T wt) 0 := by
  intro n τ h
  rw [zero_mul, add_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 h
    simpa [sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 hz)] using φ.core_arithmetic_le_lem_6524 h
  · exact (div_le_iff₀' (by exact_mod_cast hn)).1 (le_csSup (φ.abs_exists_lem_468 T wt) ⟨n, τ, hn, h, rfl⟩)

theorem core_arithmetic_le_of_sum_lem_10 (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.IsAbsExistsPred88 T wt := (φ.abs_eq_lem_896 T wt).le hR h0

theorem core_arithmetic_le_of_sum_lem_36 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = tensorPower n T fun v => f v (x v)) (h_step_hyp_14068 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_10 ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 f p hR h_step_hyp_14068 hw) h0

theorem core_arithmetic_le_lem_1420 (h0 : T ≠ 0) (h : ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
    φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ ≤ n * s) : φ.IsAbsExistsPred88 T wt ≤ s := by
  refine csSup_le ?_ ?_
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_650 h0 1)
    refine ⟨_, 1, fun v => card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v), one_pos, fun hp => hz ?_, rfl⟩
    rw [← core_arithmetic_eq_lem_2220 (fun _ a => a) T fun _ => rfl, hp]
  · rintro _ ⟨n, τ, hn, hp, rfl⟩
    exact (div_le_iff₀' (by exact_mod_cast hn)).2 (h n τ hp)

theorem _root_.PlacedTensorLiouville.LiouvilleMeasureExtraction.PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ)
    {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {abs_lt_lem_228 : (∀ v, Y v) → ℝ} (h : PolynomialRingsNs1934 (tensorPower n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U abs_lt_lem_228) :
    PolynomialRingsNs1934 (poly_tot_deg_mem_of_mvpoly_lem c T n τ) (fun _ => IsSumEqPred24 β τ) U abs_lt_lem_228 :=
  h.tensorLiouvilleDef_10 (fun _ a => a) (fun v a => card_le_of_mvpoly_poly_lem_20 (c v) a = τ v) (fun _ => core_arithmetic_eq_lem_2220 c T)
    (fun _ => core_arithmetic_eq_zero_lem_242 c T) fun _ hx => (sum_eq_lem_1074 β hx).le

theorem CoreArithmeticNs2646.core_arithmetic_le_lem_1420 {φ : CoreArithmeticNs1488 V} (h : φ.CoreArithmeticNs2646 T wt s C) (h0 : T ≠ 0) : φ.IsAbsExistsPred88 T wt ≤ s :=
  φ.core_arithmetic_le_lem_1420 h0 fun _ _ hp => h.le ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) wt) hp

end CoreArithmeticNs1488
end PlacedTensorLiouville.LiouvilleMeasureExtraction
