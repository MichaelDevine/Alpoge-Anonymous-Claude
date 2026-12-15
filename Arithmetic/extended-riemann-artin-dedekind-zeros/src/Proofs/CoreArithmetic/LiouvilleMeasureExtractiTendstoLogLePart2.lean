module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic3832Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace CoreArithmeticNs2668

theorem tendsto_log_le_lem_4 {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast core_arithmetic_le_lem_1142)] at hn
  nlinarith [h n]

theorem abs_sum_eq_lem_4 {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def CoreArithmeticNs840 {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_eq_lem_1154 (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ z =
      open Classical in if ∀ v, CoreArithmeticNs840 (z v) (τ v) then tensorPower n T z else 0 := by
  unfold poly_tot_deg_mem_of_mvpoly_lem CoreArithmeticNs840; congr

theorem CoreArithmeticNs840.sum_mem_lem_2 {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : CoreArithmeticNs840 a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (abs_sum_eq_lem_4 w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_ne_zero_lem_434 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, CoreArithmeticNs840 (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [core_arithmetic_eq_lem_1154] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem sum_eq_lem_1142 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = IsSumEqPred24 wt τ :=
  sum_congr rfl fun v _ => ((core_arithmetic_ne_zero_lem_434 h).1 v).sum_mem_lem_2 (wt v)

def core_arithmetic_prop_lem_2 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then tensorPower n T z else 0

open Classical in
private theorem core_arithmetic_eq_lem_25110 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = tensorLiouvilleDef_120 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [prod_eq_lem_392, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem core_arithmetic_prop_lem_1096 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : TensorRestricts S T :=
  ⟨_, core_arithmetic_eq_lem_25110 h1 h0⟩

end CoreArithmeticNs2668
open CoreArithmeticNs2668

namespace CoreArithmeticNs1488
variable (φ : CoreArithmeticNs1488 V)

theorem core_arithmetic_le_lem_5426 {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ ≠ 0 →
      φ.val (poly_tot_deg_mem_of_mvpoly_lem (fun _ a => a) T n τ) + IsSumEqPred24 wt τ ≤ n * b) :
    φ.IsAbsExistsPred88 T wt ≤ b := by
  refine tendsto_log_le_lem_4 (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.matrix_linear_exists_lem_8 (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem core_arithmetic_le_lem_1722 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.IsAbsExistsPred88 S (fun v a => wt v (g v a)) ≤ φ.IsAbsExistsPred88 T wt := by
  classical
  refine φ.core_arithmetic_le_of_sum_lem_6 (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert core_arithmetic_eq_lem_25110 h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem core_arithmetic_le_of_sum_lem_24 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = tensorPower n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.IsAbsExistsPred88 T wt := by
  have h2 := φ.core_arithmetic_le_lem_1722 hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.core_arithmetic_le_of_sum_lem_52 hR (wt := 0) (IsArtinGaloisLtPred98 := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.sum_eq_lem_990 hT, ← φ.core_arithmetic_eq_lem_9288 hR] at *
  linarith

theorem sum_le_lem_1448 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : core_arithmetic_prop_lem_2 T wt n c ≠ 0) : φ.val (core_arithmetic_prop_lem_2 T wt n c) + ∑ v, c v ≤ n * φ.IsAbsExistsPred88 T wt := by
  classical
  refine φ.core_arithmetic_le_of_sum_lem_24 hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [core_arithmetic_prop_lem_2, hz]) (fun z hz => by_contra fun hc => hz (by simp [core_arithmetic_prop_lem_2, hc]))
    fun z hz => ?_
  unfold core_arithmetic_prop_lem_2 at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end CoreArithmeticNs1488
end PlacedTensorLiouville.LiouvilleMeasureExtraction
