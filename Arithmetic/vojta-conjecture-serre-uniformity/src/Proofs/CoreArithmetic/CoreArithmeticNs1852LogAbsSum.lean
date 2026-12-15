module

public import Proofs.CoreArithmetic.CoreArithmeticNs1852CoreArithmetic2260
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpLe274
import Proofs.CoreArithmetic.CoreArithmeticNs1852ExpLe514

@[expose] public section

open Finset

namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
open CoreArithmeticNs552

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlaneR2} {hm : TensorLiouvilleTellNs κ → Λ}
  {L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def IsLogAbsSumExistsPred (u J : ℕ) (L : Fin 3 → (CoreArithmeticNs2748 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (CoreArithmeticNs2748 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      IsSumProdMemPred2 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ CoreArithmeticNs2092 (H ^ k) (R P) (log_card_sum_eq_lem_8 coreArithmeticDef_1762 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem core_arithmetic_prop_of_log_inj_lem [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h)
    (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : IsLogAbsSumExistsPred u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → CoreArithmeticNs2632 (κ * h) k}
    (hτ : τ ∈ abs_le_lem_984 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (ConvexMeasureIncNs (κ * h) → Fin (u * k + 1)) → (TensorLiouvilleTellNs (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, core_arithmetic_prop_of_matrix_lem L (τ 0) = ∑ P, R P ∧
      ∀ P, CoreArithmeticNs2092 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ matrix_linear_exists_lem_612) (R P)) (tensorPower n (tensorPower β (coreArithmeticDef_2260 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : ConvexMeasureIncNs (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => sum_prod_eq_of_mvpoly_poly_lem fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [core_arithmetic_prop_of_matrix_lem, hsum, core_arithmetic_eq_of_sum_lem_38]
  · refine CoreArithmeticNs2092.core_arithmetic_eq_lem_3610 (core_arithmetic_prop_of_log_inj_lem_4 hpos matrix_linear_eq_lem_10524 _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (core_arithmetic_eq_lem_826 _ n β).1
    have h_eq_hyp_698 := sum_le_lem_454 hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := log_le_lem_8 (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using h_eq_hyp_698)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have h_exp_le_hyp_114 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := abs_sum_prod_le_lem_8 _ x
      _ ≤ ∏ _s : ConvexMeasureIncNs (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem core_arithmetic_prop_of_log_inj_lem_8 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (matrix_linear_eq_lem_10524 : IsInjSumExistsPred8 pos hm h)
    (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : IsLogAbsSumExistsPred u J L H) {e b : ℝ}
    (hL : MatrixLinearNs30 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    TensorLiouvilleNs44 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (tensorPower n (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u))))) (tensorPower n (tensorPower β (coreArithmeticDef_2260 pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, IsConvexMeasureExistsPred82⟩ := sum_exists_lem_8 L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_11200 (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : abs_le_lem_984 (κ * h) k 1 A A => core_arithmetic_prop_of_log_inj_lem hpos hh matrix_linear_eq_lem_10524 hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hH hβ hk hE τ.2
  let x : (Λ → Fin n → TensorLiouvilleTellNs κ → Fin (2 ^ u)) → TensorLiouvilleTellNs (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (matrix_linear_exists_lem_612 e)) i (matrix_linear_exists_lem_612 e)
  refine ⟨abs_le_lem_984 (κ * h) k 1 A A × (ConvexMeasureIncNs (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (abs_le_lem_984 (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine CoreArithmeticNs1646.core_arithmetic_eq_lem_5864 ?_ (hR t.1 t.2).1
    exact CoreArithmeticNs1646.sub' (fun _ w e => r e (fun i => w i (matrix_linear_exists_lem_612 e)) 0) fun _ => rfl
  · have h1 : tensorPower n (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u)))) z = tensorPower 1 (polynomial_rings_exists_of_prime_lem (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ abs_le_lem_984 (κ * h) k 1 A A,
        (sum_eq_lem_390 (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => core_arithmetic_prop_of_matrix_lem L (τ i)) (x z) : ℝ) =
        ∑ t : abs_le_lem_984 (κ * h) k 1 A A × (ConvexMeasureIncNs (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [sum_eq_lem_390, hsum τ]
    have h3 := IsConvexMeasureExistsPred82 (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem core_arithmetic_prop_of_log_inj_lem_6 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (matrix_linear_eq_lem_10524 : ∀ h, 0 < h → IsInjSumExistsPred8 pos hm h) (hu : 300 ≤ u) (h_lt_hyp_1466 : 0 < J) (matrix_eq_zero_lem_168 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (h_le_hyp_1782 : 1 ≤ H) (hH : IsLogAbsSumExistsPred u J L H) (hL : MatrixLinearNs30 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    CoreArithmeticNs2010 IsCoreArithmeticExistsPred340 (push hm (polynomial_rings_exists_of_prime_lem κ (Fin (2 ^ u)))) (tensorPower β (coreArithmeticDef_2260 pos u)) := by
  refine CoreArithmeticNs2010.core_arithmetic_prop_of_exp_lem_8 (core_arithmetic_ne_zero_lem_584.tensorPower β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg h_le_hyp_1782
  obtain ⟨n₁, hn₁⟩ := log_le_lem_340 (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := exp_le_lem_502 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, h_le_hyp_5018, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have val_fld_1626 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans val_fld_1626)).trans hn
  have h_le_hyp_2696 : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, h_card_hyp_78, h_ne_zero_hyp_296⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have h_le_hyp_6706 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, matrix_linear_eq_lem_14132⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have core_arithmetic_eq_lem_1694 : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have h_le_hyp_2898 : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have h_le_hyp_9938 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (core_arithmetic_prop_of_log_inj_lem_8 hpos hh (matrix_linear_eq_lem_10524 h hh) hu h_lt_hyp_1466 matrix_eq_zero_lem_168 hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine exp_le_lem_514 (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (matrix_linear_prop_of_poly_inj_lem (by omega) (by omega) core_arithmetic_eq_lem_1694).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le h_le_hyp_1782), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs1852
