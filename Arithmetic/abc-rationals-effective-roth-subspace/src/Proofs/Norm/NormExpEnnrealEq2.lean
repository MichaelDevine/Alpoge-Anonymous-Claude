import Proofs.Finset.EnnrealNnrealFinsetLt3
import Foundations.MvPolynomial.MvpolyPolyEnnrealEq

open scoped ENNReal
open Finset

namespace aux_sym_5167.AuxNs2379

theorem ennreal_eq_of_nnreal_lem_3 {r : ℝ≥0∞} (hr : r < 1) :
    (1 - r)⁻¹ = ENNReal.ofReal (1 - r.toReal)⁻¹ := by
  simpa using aux_sym_6310.AuxStruct92.aux_eq_lem_280 hr one_pos

theorem ennreal_eq_of_nnreal_lem_2 {r : ℝ≥0∞} (hr : r < 1) :
    ENNReal.ofReal (r.toReal / (1 - r.toReal)) = r * (1 - r)⁻¹ := by
  rw [ennreal_eq_of_nnreal_lem_3 hr, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ne_top_of_lt hr)]

theorem ennreal_nnreal_eq_lem_10 {r : ℝ≥0∞} (hr : r < 1) :
    ∑' k : ℕ, (k : ℝ≥0∞) * r ^ k = r * (1 - r)⁻¹ * (1 - r)⁻¹ := by
  have aux_sym_1417 : r ≠ ⊤ := ne_top_of_lt hr
  have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have h1 : r.toReal < 1 := aux_sym_6310.AuxStruct92.lt_of_ennreal_nnreal_lem_2 hr
  have hn : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hs : Summable (fun k : ℕ => (k : ℝ) * r.toReal ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h_step_12338 : ∀ k : ℕ, (k : ℝ≥0∞) * r ^ k = ENNReal.ofReal ((k : ℝ) * r.toReal ^ k) := by
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h0,
      ENNReal.ofReal_toReal aux_sym_1417]
  simp_rw [h_step_12338]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs,
    tsum_coe_mul_geometric_of_norm_lt_one hn, ennreal_eq_of_nnreal_lem_3 hr,
    ← ENNReal.ofReal_toReal aux_sym_1417, ENNReal.toReal_ofReal h0,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]

theorem ennreal_nnreal_eq_lem_17 {n : ℕ} (r : Fin n → ℝ≥0∞) (hr : ∀ v, r v < 1) (j : Fin n) :
    ∑' a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v = r j * (1 - r j)⁻¹ * ∏ v, (1 - r v)⁻¹ := by
  have h : ∀ a : Fin n → ℕ, (a j : ℝ≥0∞) * ∏ v, r v ^ a v =
      ∏ v, (if v = j then (a v : ℝ≥0∞) else 1) * r v ^ a v := by
    intro a
    rw [prod_mul_distrib, prod_ite_eq' univ j]
    simp
  simp_rw [h]
  rw [sum_prod_eq_of_ennreal_lem_3 n (fun v k => (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k)]
  have h2 : ∀ v, ∑' k : ℕ, (if v = j then (k : ℝ≥0∞) else 1) * r v ^ k =
      (if v = j then r j * (1 - r j)⁻¹ else 1) * (1 - r v)⁻¹ := by
    intro v
    by_cases aux_sym_6589 : v = j
    · subst aux_sym_6589
      simp [ennreal_nnreal_eq_lem_10 (hr v)]
    · simp [aux_sym_6589, ENNReal.tsum_geometric]
  simp_rw [h2]
  rw [prod_mul_distrib, prod_ite_eq' univ j]
  simp

theorem aux_le_lem_5146 {x : ℝ} (hx : 0 < x) :
    1 / x - 1 ≤ Real.exp (-x) / (1 - Real.exp (-x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.add_one_le_exp (-x)
  rw [div_sub_one hx.ne', div_le_div_iff₀ hx (by linarith)]
  linarith

theorem sum_le_lem_200 {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range m, p ^ (j + 1) ≤ 2 * p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ p ^ m)]

private noncomputable def auxDef_5678 (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ≥0∞ :=
  aux_sym_177 p m T ^ (((j : ℕ) + 1) * p ^ ((j : ℕ) + 1))

private noncomputable def auxDef_13501 (p m : ℕ) (T : ℝ) (j : Fin m) : ℝ :=
  (p : ℝ) ^ ((j : ℕ) + 1) * ((auxDef_5678 p m T j).toReal / (1 - (auxDef_5678 p m T j).toReal))

private theorem aux_lt_lem_739 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    auxDef_5678 p m T j < 1 :=
  pow_lt_one₀ zero_le (aux_lt_lem_462 hp hT)
    (Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)).ne'

private theorem prod_eq_lem_121 (p m : ℕ) (T : ℝ) :
    aux_sym_134 p m T = ∏ j, (1 - auxDef_5678 p m T j)⁻¹ :=
  sum_prod_eq_of_ennreal_lem_4 _ fun j => ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1)

private theorem ennreal_nnreal_lem_2 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∑' α : Fin m → ℕ, (aux_decl_293 p α : ℝ≥0∞) * aux_sym_177 p m T ^ AuxNs336 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) *
        (auxDef_5678 p m T j * (1 - auxDef_5678 p m T j)⁻¹) *
        ∏ v, (1 - auxDef_5678 p m T v)⁻¹ := by
  have h_step_39268 : ∀ α : Fin m → ℕ, aux_sym_177 p m T ^ AuxNs336 p α = ∏ j, auxDef_5678 p m T j ^ α j := by
    intro α
    simp only [AuxNs336, auxDef_5678, ← pow_mul, prod_pow_eq_pow_sum]
  have h_step_17066 : ∀ α : Fin m → ℕ, (aux_decl_293 p α : ℝ≥0∞) * aux_sym_177 p m T ^ AuxNs336 p α =
      ∑ j : Fin m, (p : ℝ≥0∞) ^ ((j : ℕ) + 1) * ((α j : ℝ≥0∞) * ∏ v, auxDef_5678 p m T v ^ α v) := by
    intro α
    rw [h_step_39268, aux_decl_293, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h_step_17066]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.tsum_mul_left, ennreal_nnreal_eq_lem_17 _ (aux_lt_lem_739 hp hT) j]
  ring

private theorem aux_le_lem_8526 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    0 ≤ auxDef_13501 p m T j :=
  mul_nonneg (by positivity) (div_nonneg ENNReal.toReal_nonneg
    (sub_nonneg.2 (aux_sym_6310.AuxStruct92.lt_of_ennreal_nnreal_lem_2 (aux_lt_lem_739 hp hT j)).le))

private theorem exp_lem_34 (p m : ℕ) (T : ℝ) (j : Fin m) :
    (auxDef_5678 p m T j).toReal =
      Real.exp (-((((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m))) := by
  simp only [auxDef_5678, aux_sym_177, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem aux_le_lem_5237 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) (j : Fin m) :
    T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1) ≤ auxDef_13501 p m T j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hx0 : 0 < (((j : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((j : ℕ) + 1) / (T * p ^ m) := by positivity
  have h := mul_le_mul_of_nonneg_left (aux_le_lem_5146 hx0)
    (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ ((j : ℕ) + 1))
  rw [auxDef_13501, exp_lem_34]
  refine le_of_eq_of_le ?_ h
  field_simp

private theorem sum_le_lem_38 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    p ^ m * (T * (harmonic m : ℝ) - 2) ≤ ∑ j, auxDef_13501 p m T j := by
  have h_step_8076 := sum_le_sum fun (j : Fin m) (_ : j ∈ univ) => aux_le_lem_5237 hp hT j
  have hrange : ∑ j : Fin m, (T * p ^ m / (((j : ℕ) : ℝ) + 1) - (p : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ i ∈ range m, (T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) :=
    Fin.sum_univ_eq_sum_range (fun i => T * p ^ m / ((i : ℝ) + 1) - (p : ℝ) ^ (i + 1)) m
  have h_step_16243 : ∑ i ∈ range m, T * (p : ℝ) ^ m / ((i : ℝ) + 1) = T * p ^ m * harmonic m := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  have h_step_54523 := sum_le_lem_200 (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
  rw [hrange, sum_sub_distrib, h_step_16243] at h_step_8076
  linarith

theorem aux_lem_29758 : ennrealNnrealSumDef_4 := by
  intro p m T hp hT
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, ?_, ∑ j, auxDef_13501 p m T j, sum_nonneg fun j _ => aux_le_lem_8526 hp hT j,
    sum_le_lem_38 hp hT, ?_⟩
  · rw [prod_eq_lem_121]
    exact prod_ne_zero_iff.2 fun j _ => by simp
  · rw [prod_eq_lem_121]
    exact ENNReal.prod_ne_top fun j _ =>
      ENNReal.inv_ne_top.2 (tsub_pos_of_lt (aux_lt_lem_739 hp hT j)).ne'
  · rw [ennreal_nnreal_lem_2 hp hT, prod_eq_lem_121,
      ENNReal.ofReal_sum_of_nonneg fun j _ => aux_le_lem_8526 hp hT j, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [auxDef_13501, ENNReal.ofReal_mul (by positivity),
      ennreal_eq_of_nnreal_lem_2 (aux_lt_lem_739 hp hT j), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_natCast]

end aux_sym_5167.AuxNs2379
