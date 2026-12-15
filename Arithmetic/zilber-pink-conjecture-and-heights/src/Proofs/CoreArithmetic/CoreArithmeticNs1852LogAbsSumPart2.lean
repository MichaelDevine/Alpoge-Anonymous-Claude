module

public import Proofs.CoreArithmetic.CoreArithmeticNs1852CoreArithmetic2260Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpLe598
import Proofs.CoreArithmetic.CoreArithmeticNs1852ExpLe514Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
open CoreArithmeticNs552

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlaneR2} {hm : TensorLiouvilleTellNs κ → Λ}
  {L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def IsLogAbsSumExistsPred (u J : ℕ) (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (CoreArithmeticNs2748 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      IsSumProdMemPred2 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        CoreArithmeticNs2092 (H ^ k) (R P) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem core_arithmetic_prop_of_log_inj_lem [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h)
    (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : IsLogAbsSumExistsPred u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → CoreArithmeticNs2632 (κ * h) k}
    (hτ : τ ∈ abs_le_lem_984 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (ConvexMeasureIncNs (κ * h) → Fin (u * k + 1)) → (TensorLiouvilleTellNs (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      core_arithmetic_prop_of_matrix_lem L (τ 0) = ∑ P, R P ∧
      ∀ P, CoreArithmeticNs2092 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ matrix_linear_exists_lem_612) (R P)) (tensorPower n (tensorPower β (coreArithmeticDef_2260 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : ConvexMeasureIncNs (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => sum_prod_eq_of_mvpoly_poly_lem fun s => R s (P s),
    (congrArg sum_prod_eq_of_mvpoly_poly_lem (funext fun s => (hR s).1)).trans (core_arithmetic_eq_of_sum_lem_38 _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (core_arithmetic_prop_of_log_inj_lem_4 hpos matrix_linear_eq_lem_10524 _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).core_arithmetic_eq_lem_3610 (core_arithmetic_eq_lem_826 _ n β).1
    have hX := sum_le_lem_454 (g := κ * h) hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := log_le_lem_8 (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have h_exp_le_hyp_114 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_exp_le_hyp_114 hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(sum_prod_eq_of_mvpoly_poly_lem (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_sum_prod_le_lem_8 _ x
      _ ≤ ∏ _s : ConvexMeasureIncNs (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem core_arithmetic_prop_of_log_inj_lem_8 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h) (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : IsLogAbsSumExistsPred u J L H) {e b : ℝ}
    (hL : MatrixLinearNs30 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    TensorLiouvilleNs44 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (tensorPower n (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u))))) (tensorPower n (tensorPower β (coreArithmeticDef_2260 pos u))) := by
  obtain ⟨r, hr⟩ :=
    core_arithmetic_eq_lem_11200 (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ :=
    sum_exists_lem_8 L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : abs_le_lem_984 (κ * h) k 1 _ _ =>
    core_arithmetic_prop_of_log_inj_lem hpos hh matrix_linear_eq_lem_10524 hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hH hβ hk hE τ.2
  refine ⟨_ × (ConvexMeasureIncNs (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (matrix_linear_exists_lem_612 e)) j (matrix_linear_exists_lem_612 e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (matrix_linear_exists_lem_612 e)) j (matrix_linear_exists_lem_612 e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (CoreArithmeticNs1646.sub' (fun _ (w : Fin n → TensorLiouvilleTellNs κ → Fin (2 ^ u)) e => r e (fun j => w j (matrix_linear_exists_lem_612 e)) 0)
      fun _ => rfl).core_arithmetic_eq_lem_5864 ((hR i.1).2 i.2).1
  · have h1 := IsConvexMeasureExistsPred82 fun e => r e fun j => x (hm (matrix_linear_exists_lem_612 e)) j (matrix_linear_exists_lem_612 e)
    rw [one_mul, ← sum_coe_sort (s := abs_le_lem_984 (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (tensorPower n (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_eq_lem_390, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem core_arithmetic_prop_of_log_inj_lem_6 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (matrix_linear_eq_lem_10524 : ∀ h, 0 < h → IsInjSumExistsPred8 pos hm h) (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J)
    (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (h_le_hyp_1782 : 1 ≤ H) (hH : IsLogAbsSumExistsPred u J L H) (hL : MatrixLinearNs30 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    CoreArithmeticNs2010 IsCoreArithmeticExistsPred340 (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u)))) (tensorPower β (coreArithmeticDef_2260 pos u)) := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 (core_arithmetic_ne_zero_lem_584.tensorPower β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := log_le_lem_340 (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := exp_le_lem_502 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, h_le_hyp_5018, h_step_hyp_51080, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have val_fld_1626 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have h_le_hyp_11278 : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have h_le_hyp_14902 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_5018 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have val_fld_5610 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have val_fld_1540 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at val_fld_5610 val_fld_1540
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have h_le_hyp_11280 : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have schemes_curves_mem_lem_272 : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have core_arithmetic_eq_lem_1694 : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have prop_fld_1940 : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at schemes_curves_mem_lem_272 core_arithmetic_eq_lem_1694 prop_fld_1940
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast h_step_hyp_51080.trans h_le_hyp_11278
  refine (core_arithmetic_prop_of_log_inj_lem_8 hpos hh (matrix_linear_eq_lem_10524 h hh) hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hH hL hβ schemes_curves_mem_lem_272 (by omega) hE θ).mono ?_ ?_ ?_
  · refine exp_le_lem_514 (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast schemes_curves_mem_lem_272) val_fld_5610 (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (matrix_linear_prop_of_poly_inj_lem (by omega) (by omega) prop_fld_1940).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg h_le_hyp_1782)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans h_le_hyp_11278))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
