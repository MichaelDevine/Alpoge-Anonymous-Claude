module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCountCardLeMvpolyPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiPolyCoeffSumPart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem core_arithmetic_le_of_log_lem_36 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace CoreArithmeticNs1488
variable (φ : CoreArithmeticNs1488 V)

theorem core_arithmetic_ne_zero_lem_78 (T : (∀ v, X v) → ℚ) : φ.val (tensorPower 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : CoreArithmeticNs1646 (tensorPower 0 U) (tensorPower 0 W) :=
    core_arithmetic_prop_lem_974 (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensorPower]) (by simp)
  have h0 : tensorPower 0 (tensorPower 0 T) ≠ 0 := fun h => by simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have h1 : tensorPower 0 T ≠ 0 := fun h => by simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (tensorPower 0 T)) h1) (this ▸ φ.mono (z (tensorPower 0 T) T) h0)

theorem core_arithmetic_le_lem_6524 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : poly_tot_deg_mem_of_mvpoly_lem c T n τ ≠ 0) : φ.val (poly_tot_deg_mem_of_mvpoly_lem c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (core_arithmetic_eq_lem_10498 c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [core_arithmetic_ne_zero_lem_78]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => sum_ne_zero_lem_68 hz ?_
  simp [hT, tensorPower, hn.ne']

def CoreArithmeticNs2646 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
    φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem CoreArithmeticNs2646.log_card_sum_le_lem_54 (h : φ.CoreArithmeticNs2646 T wt s C)
    (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ IsSumEqPred24 wt fun v l => (τ v l : ℕ) then poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [core_arithmetic_eq_zero_lem_242 _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then tensorPower n T z else 0 := by
    have ht : ∀ v, card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v) = fun l => (IsCoreArithmeticIffPred2 (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sum_eq_lem_1542 _ hU, ← sum_eq_lem_1074 wt ht]
    simp only [U]; split_ifs <;> simp [core_arithmetic_eq_lem_2220 _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.core_arithmetic_prop_lem_2 (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.matrix_linear_ne_zero_lem_18 h0)
  rw [log_card_sum_eq_lem_6] at hb
  linarith [φ.core_arithmetic_le_of_poly_lem_2 hA h0]

theorem CoreArithmeticNs2646.le (h : φ.CoreArithmeticNs2646 T wt s C)
    (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine core_arithmetic_le_of_log_lem_36 (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.tensorPower m).rename (fun v => (matrixMatrixDef_8 (X v) m n).symm) (U := tensorPower (m * n) T)
    (abs_lt_lem_228 := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← core_arithmetic_eq_lem_11818]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (sum_eq_lem_22 (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.log_card_sum_le_lem_54 hm (core_arithmetic_ne_zero_lem_650 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem abs_exists_lem_468 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.core_arithmetic_le_lem_6524 hp]

theorem abs_eq_lem_896 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.CoreArithmeticNs2646 T wt (φ.IsAbsExistsPred88 T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [sum_eq_lem_1074 wt (core_arithmetic_eq_lem_23474 hz)] using φ.core_arithmetic_le_lem_6524 hp
  have : _ ≤ φ.IsAbsExistsPred88 T wt := le_csSup (φ.abs_exists_lem_468 T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem core_arithmetic_le_of_sum_lem_10 (hR : PolynomialRingsNs1934 R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.IsAbsExistsPred88 T wt :=
  (φ.abs_eq_lem_896 T wt).le hR h0

theorem core_arithmetic_le_of_sum_lem_36 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = tensorPower n T fun v => f v (x v))
    (h_step_hyp_14068 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.IsAbsExistsPred88 T wt :=
  φ.core_arithmetic_le_of_sum_lem_10 ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 _ _).tensorLiouvilleDef_10 f p hR h_step_hyp_14068 hw) h0

theorem core_arithmetic_le_lem_1420 (h0 : T ≠ 0) (h : ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
    φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ ≤ n * s) : φ.IsAbsExistsPred88 T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [core_arithmetic_eq_lem_2220 (τ := fun v => card_le_of_mvpoly_poly_lem_20 (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, tensorPower,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.PlacedTensorLiouville.LiouvilleMeasureExtraction.PolynomialRingsNs1934.poly_tot_deg_mem_of_mvpoly_lem {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {abs_lt_lem_228 : (∀ v, Y v) → ℝ}
    (h : PolynomialRingsNs1934 (tensorPower n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U abs_lt_lem_228) :
    PolynomialRingsNs1934 (poly_tot_deg_mem_of_mvpoly_lem c T n τ) (fun _ => IsSumEqPred24 β τ) U abs_lt_lem_228 :=
  h.tensorLiouvilleDef_10 (fun _ a => a) (fun v a => card_le_of_mvpoly_poly_lem_20 (c v) a = τ v) (fun _ hx => core_arithmetic_eq_lem_2220 c T hx)
    (fun _ hx => core_arithmetic_eq_zero_lem_242 c T hx) fun _ hx => (sum_eq_lem_1074 β hx).le

theorem CoreArithmeticNs2646.core_arithmetic_le_lem_1420 {φ : CoreArithmeticNs1488 V} (h : φ.CoreArithmeticNs2646 T wt s C) (h0 : T ≠ 0) :
    φ.IsAbsExistsPred88 T wt ≤ s :=
  φ.core_arithmetic_le_lem_1420 h0 fun n _ hp => h.le ((PolynomialRingsNs1934.core_arithmetic_eq_lem_114 (tensorPower n T) _).poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) wt) hp

end CoreArithmeticNs1488
end PlacedTensorLiouville.LiouvilleMeasureExtraction
