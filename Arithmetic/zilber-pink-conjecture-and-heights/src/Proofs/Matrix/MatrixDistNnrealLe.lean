import Proofs.General.AuxLemmas118
import Proofs.Measure.MeasureDetPrimeNe2
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistEqZero4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4321
section Weights
variable {n : ℕ} (j : Fin n)
theorem aux_le_lem_8165 (l : ℕ) : aux_sym_5807 (fun i => nnrealDef_161 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [aux_sym_5807, Finset.sum_eq_single j (fun i _ h => by simp [nnrealDef_161, h]) (by simp)]
  simp [nnrealDef_161]
theorem sum_lt_lem_26 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem aux_le_lem_852 (l : ℕ) : aux_sym_5807 (fun i => nnrealDef_161 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [aux_sym_5807, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [nnrealDef_161, if_true]; split_ifs <;> rfl, sum_lt_lem_26 j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem aux_sym_10025 : aux_sym_437 (fun i => nnrealDef_161 j (false, i)) fun i => nnrealDef_161 j (true, i) := fun l => by
  simp only [aux_le_lem_8165, aux_le_lem_852]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem aux_eq_lem_7075 (κ : ℝ) :
    AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (false, i)) - AuxNs1028.aux_sym_127 n κ (fun i => nnrealDef_161 j (true, i)) = κ := by
  rw [AuxNs1028.aux_sym_127, AuxNs1028.aux_sym_127, Finset.sum_eq_single j (fun i _ h => by simp [nnrealDef_161, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [nnrealDef_161, if_true]; split_ifs <;> simp, sum_lt_lem_26 j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [nnrealDef_161]
    ring
  · simp [nnrealDef_161, Nat.eq_zero_of_not_pos h]
theorem sum_le_lem_244 {A : AuxStruct6} (S : AuxNs218 A n) :
    S.κ ≤ aux_sym_1573 S (nnrealDef_161 j) 0 ^ 2 ∧ aux_sym_1573 S (nnrealDef_161 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (nnrealDef_161 j q : ℝ)) ^ 2 := by
  have aux_sym_5270 := S.fld_2906
  have aux_sym_6713 : ∀ x y, 0 ≤ aux_decl_156 Bool n S.κ x y := fun x y => by unfold aux_decl_156; split_ifs <;> positivity
  have g1 : ∀ x y, aux_decl_156 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold aux_decl_156
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ aux_sym_5270
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (nnrealDef_161 j x : ℝ) * aux_decl_156 Bool n S.κ x y * nnrealDef_161 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (aux_sym_6713 x y)) (NNReal.coe_nonneg _)
  simp only [aux_sym_1573, aux_decl_973, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (nnrealDef_161 j x : ℝ) * aux_decl_156 Bool n S.κ x y * nnrealDef_161 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [nnrealDef_161, aux_decl_156, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left aux_sym_5270 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (nnrealDef_161 j x).coe_nonneg (nnrealDef_161 j y).coe_nonneg)
    linarith
end Weights

def aux_sym_3472 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def aux_sym_182 {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem aux_lem_26369 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    aux_sym_7624 (fun v => v + shift N v) (aux_sym_3472 w 0) (aux_sym_3472 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [aux_sym_198, aux_sym_3472, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem matrix_lem_27 {A : AuxStruct6} {𝒜 : Type} (P : A.aux_sym_7730) (w : 𝒜 → A.AuxStruct4) (s : A.AuxStruct4) :
    (Matrix.of fun α l => P.2 (aux_sym_3472 w s α l)) =
      matrixDef_287 (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (aux_sym_3472 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [aux_sym_3472, matrixDef_287]
theorem sum_lt_lem_17 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_eq_lem_825 (K : ℕ) : ∑ v : Fin (K + 2), (aux_sym_182 v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold aux_sym_182; split_ifs <;> simp, sum_lt_lem_17]
  ring
theorem dist_sum_le_lem_9 (aux_sym_8482 : distNnrealDef_2) {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, aux_sym_2804 (z v) = r) (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_lt_lem_17]
    field_simp
    ring
  · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v) (z v)
    have hu := hu v
    unfold aux_sym_182 at aux_sym_9805 hu
    split_ifs at aux_sym_9805 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at aux_sym_9805 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) aux_sym_6612.le
    · have := aux_sym_8482 (y v) (z v) r e (hz v) (hd v) aux_sym_6612 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_6612.le
theorem aux_le_lem_10386 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (aux_sym_5270 : 0 ≤ k) (e0 : 0 ≤ e) (aux_sym_1964 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (aux_sym_4746 : 0 ≤ G) (aux_sym_10825 : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg aux_sym_5270 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos aux_sym_1964)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) aux_sym_5270
end AuxNs4321

end aux_sym_5167.aux_sym_10058.AuxNs4887
