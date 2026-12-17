module

public import Proofs.Integration.IntegralZmodPrime3
import Proofs.Metric.AlgHomZmodPrimeEq4
public import Proofs.Matrix.MatrixNnreal
public import Proofs.Measure.MeasureMatrixDetEqZero8
import Proofs.Measure.MeasureMatrixDet36
public import Proofs.Measure.MeasureSubgroupZmodEq3
public import Proofs.Metric.DistSqrtNnrealLe2
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureMatrixDet34
import Proofs.Measure.MeasureMatrixNnreal2
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

private theorem aux_le_lem_10409 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_54353 : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_step_50073 : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem aux_le_lem_1520 {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (h_step_20869 : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 h_step_20869 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem aux_lem_14300 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem aux_le_lem_3652 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem dist_nnreal_le_of_zmod_lem_7 (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, AuxNs5949 n (b α)) (h_step_876 : 1 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293) (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (h_step_12595 : Real.log (1 + |(u : ℝ)|) ≤ T)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : aux_sym_10033.AuxStruct29 w.A.M k) (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : aux_sym_1797 → ℤ} {τ₀ τ' h_step_30182 : ℝ} (h_step_47763 : Loc V₀)
    (h_step_2013 : aux_sym_297 (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.aux_sym_181 = 0) (hxA : w.aux_sym_49 x R B e)
    (hx : ω.AuxNs6603 h_step_30182 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      AuxNs1163 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.auxDef_6224 P x) (w.aux_decl_413 P n b E') ≤ e)
    (hε : h_step_30182 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728) x ≤ 3 * (e₁ + e) + 2 * aux_sym_1872 * T / k + 10 := by
  classical
  have aux_sym_6142 : 0 < k := by omega
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.aux_sym_3481 (hfin ⟨0, aux_sym_6142⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_12408 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, aux_sym_6142⟩)
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  set aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with h_step_5611
  set aux_sym_3464 : ℕ := Finset.univ.sup D.R with h_step_11261
  have h_step_43233 : ∀ v, D.R v ≤ aux_sym_3464 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have h_step_26099 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set aux_sym_3395 : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_48021
  have h_step_50983 : ∀ v, aux_sym_3395 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_48021, dif_pos hex]
    rw [h_step_26099 hex.choose_spec]
  have h_step_34955 : D.aux_sym_228.aux_sym_347 ((u : ℚ), 1) = aux_decl_476 nd aux_sym_3395 aux_sym_3464 ((u : ℚ) : OnePoint ℚ) := by
    unfold aux_decl_476
    rw [aux_eq_lem_453 D (Finset.univ.image nd) aux_sym_3395 aux_sym_3464 nd (by simp) (fun v => by simp [aux_sym_10033.AuxStruct29.aux_sym_378, hg, aux_sym_3825, hnd, aux_sym_10033.aux_sym_283])
      (fun v => (h_step_50983 v).symm) h_step_43233]
    rfl
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := by
    intro v
    simp [h_step_5611, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := by
    intro v v' h_step_51869
    simp only [h_step_5611, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact h_step_51869 (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with h_step_38948
  have hH : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ Hn := by
    intro v
    unfold aux_sym_109
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [h_step_5611, h_step_38948] <;> omega
  have hoff : ∀ v, aux_sym_9587 v 0 0 * u + aux_sym_9587 v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [h_step_5611, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have h_step_19663 : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [aux_sym_4479, h_step_5611, hnd, aux_sym_10033.aux_sym_283]
  have h_step_26555 : ∀ v, w.A.AuxNs1526 (aux_sym_3395 (nd v)) := fun v => by rw [h_step_50983]; exact hfin v
  have h_step_14816 : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_3395 (nd v)) aux_sym_3464 := fun v => by rw [h_step_50983]; exact (D.int v).mono (h_step_43233 v)
  obtain ⟨hFf, h_step_34781, h_step_6425, aux_sym_3986, h_step_10247, h_step_18972, h_step_33927⟩ := dist_log_of_matrix_lem w.aux_sym_8186 aux_sym_9587 aux_sym_6395 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_step_19663 aux_sym_3395 h_step_26555 h_step_14816 ((u : ℚ) : OnePoint ℚ) (by simp [aux_sym_10033.aux_sym_283])
  have h_step_10328 := log_sum_le_of_matrix_lem_5 w.aux_sym_8186 aux_sym_9587 aux_sym_6395 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_step_19663 aux_sym_3395 h_step_26555 h_step_14816 ((u : ℚ) : OnePoint ℚ) (by simp [aux_sym_10033.aux_sym_283])
  set F := aux_decl_476 nd aux_sym_3395 aux_sym_3464 ((u : ℚ) : OnePoint ℚ) with h_step_29193
  rw [h_step_34955]
  have h_step_12507 : (aux_sym_3464 : ℝ) ≤ R := by
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ D.R
    have e : (aux_sym_3464 : ℝ) = D.R v := by rw [h_step_11261, aux_sym_6589]
    rw [e]
    exact hR v
  have h_step_47044 : Real.log Hn ≤ T := by
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [h_step_38948, aux_sym_6589]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact aux_sym_5417 v
  have h_step_12313 : (1 : ℝ) ≤ Hn := by
    rw [h_step_38948]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set aux_sym_4990 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_step_52683
  have h_step_46660 : aux_sym_4990 ^ 10 ≤ ω.Λ := hΛ
  have h_step_20010 : (0 : ℝ) ≤ aux_sym_3464 := Nat.cast_nonneg _
  obtain ⟨h_step_12027, aux_sym_8385, hBS, h_step_4423, h_step_7402⟩ : 300 ≤ aux_sym_4990 ∧ (k : ℝ) + T + R + B + 1 ≤ aux_sym_4990 ∧ (k : ℝ) * B ≤ aux_sym_4990 ∧
      (k : ℝ) * aux_sym_3464 ≤ aux_sym_4990 ∧ 2 * R + 1 ≤ aux_sym_4990 := aux_lem_14300 (by exact_mod_cast hk) h_step_12408 hB0 hT h_step_12507
  have h_step_49122 : 0 < aux_sym_4990 := lt_of_lt_of_le (by norm_num) h_step_12027
  have h_step_49687 : ∑ v, w.d.D (aux_sym_3395 (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (aux_sym_3395 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_50983]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * aux_sym_3464) ≤ aux_sym_4990 := by
    rcases Nat.eq_zero_or_pos aux_sym_3464 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_step_49122.le
    · have h_step_35570 : (1 : ℝ) ≤ aux_sym_3464 := by exact_mod_cast hpos
      have h_step_41758 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_step_12313
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_step_41758) h_step_53081).ne' (lt_of_lt_of_le one_pos h_step_35570).ne',
        Real.log_mul (mul_pos two_pos         h_step_41758).ne' h_step_53081.ne', Real.log_mul two_ne_zero h_step_41758.ne']
      have aux_sym_1247 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have aux_sym_3262 := Real.log_le_sub_one_of_pos h_step_53081
      have aux_sym_8942 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_step_35570)
      linarith only [aux_sym_1247, aux_sym_3262, aux_sym_8942, h_step_47044, h_step_12507, aux_sym_8385, hB0]
  have h_step_43670 : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h_step_30578 : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) h_step_30578).trans h_step_12595
  have hsq : ((k : ℝ) * aux_sym_3464) ^ 2 ≤ aux_sym_4990 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_step_53081.le h_step_20010) h_step_4423 2
  have hDF : w.d.D F ≤ 2002 * aux_sym_4990 ^ 3 := by
    have h1 : ((k : ℝ) * aux_sym_3464) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ aux_sym_4990 ^ 2 * aux_sym_4990 :=
      (mul_le_mul_of_nonneg_left h_step_43670 (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [aux_sym_8385, aux_sym_6640, h_step_12408, hB0]) aux_sym_4786 (sq_nonneg _))
    have h2 : ((k : ℝ) * aux_sym_3464) ^ 2 * Real.log (2 * Hn * k * aux_sym_3464) ≤ aux_sym_4990 ^ 2 * aux_sym_4990 :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq h_step_49122.le)
    have h3 : aux_sym_4990 ≤ aux_sym_4990 ^ 3 := le_self_pow₀ (by linarith only [h_step_12027]) (by norm_num)
    have e : aux_sym_4990 ^ 2 * aux_sym_4990 = aux_sym_4990 ^ 3 := by ring
    linarith only [h_step_10328, h_step_49687, hBS, h1, h2, h3, e]
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have h_step_10805 : |F.aux_sym_181| ≤ k * aux_sym_3464 := (h_step_34781.aux_sym_9458 hm).2
  have hIR := IsRat.aux_sym_2728 w.aux_sym_8186 hFf h_step_34781
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_27920 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_11321 : IsRat w.d (κ • F.aux_sym_2728) (2 * aux_sym_3464) (2002 * aux_sym_4990 ^ 3) := by
    have h : IsRat w.d (κ • F.aux_sym_2728) (κ * (k * aux_sym_3464 + |F.aux_sym_181|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [aux_sym_6440.aux_sym_1080, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.aux_sym_2338 κ 0 F.aux_sym_2728
      rw [aux_sym_6440.aux_eq_lem_6083] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [h_step_27920, inv_mul_le_iff₀ h_step_53081]
      linarith only [h_step_10805]
    · rw [h_step_27920]
      have h_step_46632 : 0 ≤ w.d.D F := w.d.aux_sym_3481 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ aux_sym_6640) h_step_46632
      linarith only [this, hDF]
  have h_step_37451 : w.aux_sym_49 (κ • F.aux_sym_2728) (2 * aux_sym_3464) (2002 * aux_sym_4990 ^ 3) 0 := ⟨_, h_step_11321, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * aux_sym_4990) with hK
  have h_step_30515 : 0 < K := by positivity
  have aux_sym_1068 : ω.AuxNs6603 (1 / 8) fun P => aux_sym_3986 P < K := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) (AuxNs26.lt_of_log_sum_lem (ω := ω) aux_sym_3986 h_step_10247 h_step_30515 (h_step_18972 ω.S)) ?_
      (fun P _ h => h)
    exact aux_le_lem_10409 h_step_12027 h_step_46660 (aux_le_lem_1520 (by linarith only [h_step_12027]) h_step_53081.le h_step_20010 h_step_4423 (h_step_49687.trans hBS) hL)
  have h_step_20061 := AuxNs26.mem_of_finset_lem_74 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => aux_sym_9320 v)
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) hx h_step_20061) aux_sym_10702) aux_sym_1068
  have h_step_23599 : ω.AuxNs6603 (h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P (κ • F.aux_sym_2728)) ≤ e₁ + e + 2 * aux_sym_1872 * T / k + 1 := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) aux_sym_3246 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_32744⟩, h_step_48520⟩, h_step_44034⟩
    have h7 := ω.aux_sym_9979 P hP
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    have h_step_47734 := zmod_lem_30 hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) h_step_2013
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := dist_nnreal_le_of_zmod_lem_3 w P h7 hT (hn P hP) j hcard b hb h_step_876 aux_sym_6184
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (aux_sym_9839 P hP)⟩) hint hk aux_sym_3898
      E hE.1 c h_step_48520.1 (fun v => D.z v) (fun v => h_step_32744 v (Finset.mem_univ v) E hE) u x (hxP _ h_step_47734)
    have h_step_36340 : Function.Injective fun v => (c v : aux_sym_7243 P) := by
      intro a a' h
      apply h_step_48520.1
      apply (algebraMap (ZMod P) (aux_sym_7243 P)).injective
      simpa [map_intCast] using h
    set aux_sym_3183 : Fin k → OnePoint (aux_sym_7243 P) := fun v => ((c v : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with h_step_320
    have h_step_50561 : Function.Injective aux_sym_3183 := fun a a' h => h_step_36340 (OnePoint.coe_injective h)
    set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, aux_sym_3183 v = s then w.A.auxDef_6224 P (D.z h.choose) else 0 with h_step_34876
    have hz' : ∀ v, z' (aux_sym_3183 v) = w.A.auxDef_6224 P (aux_sym_3395 (nd v)) := by
      intro v
      have hex : ∃ v', aux_sym_3183 v' = aux_sym_3183 v := ⟨v, rfl⟩
      simp only [h_step_34876, dif_pos hex]
      rw [h_step_50561 hex.choose_spec, h_step_50983]
    have h_step_51400 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 := by
      intro v v' h_step_51869 hdvd
      have e : aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 = c v - c v' := by
        simp only [h_step_5611, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_step_51869
      apply h_step_48520.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have h_step_21932 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ aux_sym_9587 v 0 0 * ((u, 1) : ℤ × ℤ).1 + aux_sym_9587 v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : aux_sym_9587 v 0 0 * ((u, 1) : ℤ × ℤ).1 + aux_sym_9587 v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [h_step_5611, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_step_48520.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have h_step_25176 : ∀ v, aux_sym_4479 (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_3183 v)) = 0 := by
      intro v
      simp [aux_sym_4479, h_step_5611, h_step_320, aux_sym_10033.aux_sym_283]
    have h_step_16118 := h_step_33927 P h_step_51400 h_step_21932 aux_sym_3183 h_step_25176 z' hz' ((u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) (by simp [aux_sym_10033.aux_sym_283])
    have hint' : ∀ s ∈ Finset.univ.image aux_sym_3183, aux_sym_10033.AuxNs2652 (z' s) aux_sym_3464 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact aux_sym_279.aux_lem_9393 P (h_step_14816 v)
    have hfz : aux_decl_476 aux_sym_3183 z' aux_sym_3464 ((u : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
        aux_sym_5944 (P : ℕ) c (fun v => w.A.auxDef_6224 P (D.z v)) u := by
      unfold aux_decl_476
      rw [← aux_eq_lem_4451 (P : ℕ) _ z' _ hint']
      unfold aux_sym_5944
      rfl
    rw [hfz] at h_step_16118
    have aux_sym_1538 : dist (w.A.auxDef_6224 P F) (aux_sym_5944 (P : ℕ) c (fun v => w.A.auxDef_6224 P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 P ≤ 1 / 2 := by
        have h1 := mul_le_mul h_step_4423 h_step_44034.le (h_step_10247 P) h_step_49122.le
        have e : aux_sym_4990 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 P = 4 * ((k : ℝ) * aux_sym_3464 * aux_sym_3986 P) := by ring
        linarith only [h1, e, e2]
      exact aux_le_lem_3652 h_step_16118 h4 dist_nonneg
    have h_step_36147 : dist (w.A.auxDef_6224 P F) (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add aux_sym_1538 hpr)
    have h_step_32948 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := by simpa using aux_eq_lem_7075 (ρ := Unit) (w.A.res P).mass
    have h_step_3072 : ((k : ℝ≥0) • x).aux_sym_2728 = (k : ℝ≥0) • x := by
      unfold aux_sym_6440.aux_sym_2728
      rw [aux_sym_6440.aux_sym_1080, hx₀, mul_zero, neg_zero, aux_sym_6440.aux_eq_lem_6083]
    have hc1 : dist (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) (w.A.auxDef_6224 P F).aux_sym_2728 ≤ 1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e) := by
      rw [← h_step_3072, Lift.aux_eq_lem_12875]
      exact (aux_sym_6440.dist_le_lem_184 h_step_32948 _ _).trans (by rw [dist_comm]; exact h_step_36147)
    have hxk : w.A.auxDef_6224 P x = κ • w.A.auxDef_6224 P ((k : ℝ≥0) • x) := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast aux_sym_6142.ne'), one_smul]
    rw [aux_sym_279.eq_of_nnreal_lem_449, Lift.aux_eq_lem_12875, hxk, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_27920]
    have h_step_35470 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_6640
    calc (k : ℝ)⁻¹ * dist (w.A.auxDef_6224 P ((k : ℝ≥0) • x)) (w.A.auxDef_6224 P F).aux_sym_2728
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * aux_sym_1872 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * aux_sym_1872 * T / k + 1 := by linarith only [h_step_35470]
  have h_step_18737 : 0 ≤ h_step_30182 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) aux_sym_10702
  have h_step_53579 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_step_18737, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_53579, hε0, h_step_53081]
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists (ω := ω) (aux_sym_9320 ⟨0, aux_sym_6142⟩) hlt
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_step_22294 : (B + 2002 * aux_sym_4990 ^ 3 + 2000 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine aux_le_lem_10409 h_step_12027 h_step_46660 ?_
    have h_step_28690 : B ≤ aux_sym_4990 := by linarith only [aux_sym_8385, aux_sym_6640, hT, h_step_12408]
    have h1 : aux_sym_4990 ≤ aux_sym_4990 ^ 4 := le_self_pow₀ (by linarith only [h_step_12027]) (by norm_num)
    have h2 : aux_sym_4990 ^ 2 ≤ aux_sym_4990 ^ 4 := pow_le_pow_right₀ (by linarith only [h_step_12027]) (by norm_num)
    have h3 : aux_sym_4990 ^ 3 ≤ aux_sym_4990 ^ 4 := pow_le_pow_right₀ (by linarith only [h_step_12027]) (by norm_num)
    have e : 2000 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4)) = 16000 * aux_sym_4990 ^ 2 := by field_simp; ring
    have h4 : 0 ≤ aux_sym_4990 ^ 4 := by positivity
    rw [e]
    linarith only [h_step_28690, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * aux_sym_4990 ^ 3 + 2000 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_step_22294, h_step_53579, hε]
  have hfin := w.dist_sqrt_le_lem_4 (S := aux_sym_4990) (K := K) (δ := 1 / 4) hxA h_step_37451 (by norm_num)
    (by linarith only [aux_sym_8385, aux_sym_6640, hT, hB0]) (by linarith only [h_step_7402, h_step_12507]) h_step_30515 ω h_step_23599 hε'
  have h_step_50534 : Real.sqrt (8 * aux_sym_4990 * K) = 1 := by
    have e : 8 * aux_sym_4990 * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [h_step_50534] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end aux_sym_9833
