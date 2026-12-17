module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Matrix.MatrixNnreal
import Proofs.Matrix.MatrixDetLogNeZero2
import Proofs.Metric.ZmodPrimeDist32
import Proofs.Measure.MeasureIntegralPrimeEq5
import Proofs.Measure.MeasureZmodNnrealEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs4942
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

private theorem eq_of_matrix_lem_605 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    aux_sym_9362 K t i l = (t i l : K) := by
  simp [aux_sym_9362]

private def matrixDef_38 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def matrixFinsetSumDef_6 (w : AuxNs1686) {k : ℕ} (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) : aux_sym_279.AuxNs3693 w.A k where
  toAuxStruct29 := D
  aux_sym_9587 v := matrixDef_38 (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [eq_of_matrix_lem_605]
    fin_cases i <;> fin_cases l <;> simp [matrixDef_38, aux_sym_3825]
  one v := by simp [matrixDef_38, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [matrixDef_38]

private theorem le_of_log_lem_27 (w : AuxNs1686) {ω : AuxNs26} {k : ℕ} (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * logSumDef_7 w.d (matrixFinsetSumDef_6 w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_step_6140 : 500 ≤ X := by rw [hX]; nlinarith only [aux_sym_6142, hS]
  have h_step_1948 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_step_1003 : T ≤ X := by
    have := h_step_1948 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, aux_sym_6142, hT]
  have h_step_723 : (k : ℝ) ≤ X := by
    have := h_step_1948 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_step_47087 : (0 : ℝ) ≤ (D.aux_sym_5734 : ℝ) := Nat.cast_nonneg _
  have h_step_10213 : (D.aux_sym_5734 : ℝ) ≤ X := by
    have h1 : (D.aux_sym_5734 : ℝ) ≤ k * R := by
      unfold aux_sym_10033.AuxStruct29.aux_sym_5734
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (h_step_1948 R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have h_step_22823 : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.aux_sym_3481 (hfin v)
  have h_step_49945 : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (h_step_1948 B hB0 (by linarith only [hR1, hT]))
  have h_step_6656 : (1 : ℝ) ≤ ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (matrixFinsetSumDef_6 w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have h_step_789 : ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (aux_sym_5417 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_step_39491 : Real.log ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [h_step_6656]) h_step_789
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_step_1003 2
    linarith only [h1, h2, h3, h_step_723]
  have h_step_48459 : Real.log (2 * ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) * (D.aux_sym_5734 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_step_47087 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [h_step_6656])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_step_39491, h_step_10213, h_step_6140]
  have hE : logSumDef_7 w.d (matrixFinsetSumDef_6 w c D hg hfin) = 2 * (D.aux_sym_5734 : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) * (D.aux_sym_5734 : ℝ))) := rfl
  have h_step_54353 : 0 ≤ X := by linarith only [h_step_6140]
  have hA : (D.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) * (D.aux_sym_5734 : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_48459 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_47087 h_step_10213 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.aux_sym_5734 : ℝ) ^ 2 *
      Real.log (2 * ((matrixFinsetSumDef_6 w c D hg hfin).H : ℝ) * (D.aux_sym_5734 : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, h_step_49945]
  have hB1 : logSumDef_7 w.d (matrixFinsetSumDef_6 w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.aux_sym_5734 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.aux_sym_5734 : ℝ) ≤ 2 * X by linarith only [h_step_10213])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have h_step_22240 : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [h_step_6140]
    have h_step_24191 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, h_step_24191, h5]
  have h_step_32056 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [h_step_6140]) (by norm_num)
  rw [div_le_iff₀ ω.fld_258]
  linarith only [hB1, h_step_22240, h_step_32056, hΛ]

theorem card_option_le_of_zmod_lem (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, AuxNs5949 n (b α))
    (aux_sym_4053 : 100 ≤ aux_sym_1872) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872) (he₁ : e₁ ≤ aux_sym_1872)
    (aux_sym_1093 : aux_sym_1872 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (hV : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V)
    (hτ : 0 ≤ τ) (aux_sym_8195 : τ ≤ h_step_25573) (aux_sym_959 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_25573 ≤ 1 / 2)
    (hc : Function.Injective c) (aux_sym_5417 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = aux_sym_3825 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.AuxNs1526 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
      dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    (k : ℝ) ^ 2 * nnrealSumDef_18 n b - 2 * k * integralNnrealFinsetDef_2 n (b none) (b (some (.inr j))) -
        (cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * aux_sym_1872 * T + 10 * aux_sym_1872 ^ 2 * T + 1) ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
  classical
  have aux_sym_6142 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_53572 := ω.fld_258
  have hB0 : 0 ≤ B := le_trans (w.d.aux_sym_3481 (hfin ⟨0, by omega⟩)) (hD _)
  set E := matrixFinsetSumDef_6 w c D hg hfin with h_step_41183
  have h_step_36500 : 2 * logSumDef_7 w.d E / ω.Λ ≤ 1 / 4 :=
    le_of_log_lem_27 w c D hg hfin hT hk (by nlinarith only [aux_sym_1093]) hB0 hR hD aux_sym_5417 hΛ
  have h_step_52763 : ω.AuxNs6603 (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 τ E V →
        dist (w.A.auxDef_6224 P (D.z v)) (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.mem_of_finset_lem_74 _ _ _ fun v _ => aux_sym_9320 v
  have h_step_29987 : ε + ∑ _v : Fin k, ε + 2 * logSumDef_7 w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, h_step_36500, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_step_36500, h0]
  obtain ⟨P, h_step_32314, ⟨hinj, h_step_32744⟩, h_step_3973⟩ :=
    AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω (AuxNs26.AuxNs6603.aux_decl_400 ω aux_sym_10702 h_step_52763)
      (finset_ne_zero_lem_10 w.aux_sym_8186 ω E).2) h_step_29987
  have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P h_step_32314
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨h_step_41180, h_step_29080⟩ := aux_sym_1020 P h_step_32314
  have h_step_25182 : 0 ≤ e₁ :=
    le_trans dist_nonneg (h_step_32744 ⟨0, by omega⟩ (Finset.mem_univ _) h_step_41180 h_step_29080)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_38925
  have h_step_21209 : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have h_step_49264 : N'.card = k := by
    rw [h_step_38925, Finset.card_image_of_injective _ h_step_21209]
    simp
  have h_step_9734 := of_zmod_log_lem_2 (w.sys P h_step_7542) j b N' w.aux_sym_545 (by linarith only [hT]) (hn P h_step_32314) hcard hb aux_sym_6184
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (aux_sym_9839 P h_step_32314)⟩) hint
    (by simp [h_step_38925]) (by rw [h_step_49264]; exact hk) (by rw [h_step_49264]; exact aux_sym_3898) hlo hlh hhi h_step_41180 h_step_29080.1
  obtain ⟨hcong, hnorm, h_step_25907, -⟩ := h_step_9734
  set x := zmodNnrealDef_33 (w.sys P h_step_7542) n b h_step_41180 none (some (.inr j)) with h_step_5469
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (aux_sym_7243 P) := aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)
  let nd : Fin k → OnePoint (aux_sym_7243 P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp h_step_21209
  have aux_sym_10077 : ∀ v, aux_sym_4479 (E.aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, aux_sym_4249.aux_sym_1256.aux_sym_138, aux_sym_4479, aux_sym_10033.aux_sym_283, h_step_41183, matrixFinsetSumDef_6, matrixDef_38]
  let z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.auxDef_6224 P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.auxDef_6224 P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [h_step_38925, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_step_35349 := h_step_3973 nd hnd aux_sym_10077 z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at h_step_35349
  let zc : OnePoint (aux_sym_7243 P) → (w.core P).W'.M.F := fun t => auxDef_1360 x (Function.invFun ρ t)
  let z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun t => (w.core P).aux_decl_62 (zc t)
  have h_step_5616 : ∀ v, z' (nd v) = (w.core P).aux_decl_62 (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).aux_decl_62 (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_step_55146 : ∀ v, z' (nd v) =
      w.aux_decl_413 P n b (zmodDef_11 h_step_41180 none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [h_step_5616, AuxNs1686.eq_of_zmod_nnreal_lem_21 w P h_step_7542]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have h_step_19939 : 0 ≤ aux_sym_1872 := by linarith only [aux_sym_4053]
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  have hx0 : aux_sym_2804 (x 0) ≤ aux_sym_1872 * T := by
    have hF : (fun o α => zmodDef_11 h_step_41180 none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_step_41180 α o := by
      funext o α
      simp [zmodDef_11]
    have h1 := Cone.log_card_le_of_nnreal_lem_3 (w.sys P h_step_7542) hb (ϱ := aux_sym_1872.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_step_19939).2 (aux_sym_6184 α 0 μ)) h_step_29080.1
    have h_step_54125 : x 0 = Cone.aux_decl_413 (w.sys P h_step_7542) n b fun o α => h_step_41180 α o := by
      rw [h_step_5469, zmodNnrealDef_33, hF]
    rw [h_step_54125]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_step_19939]
    refine mul_le_mul_of_nonneg_left ?_ h_step_19939
    have h_step_660 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P h_step_32314) h_step_660 aux_sym_4786
      _ = T := Real.sqrt_mul_self aux_sym_4786
  have hxs : ∀ s, aux_sym_2804 (x s) ≤ aux_sym_1872 * T := by
    intro s
    have e : aux_sym_2804 (x s) = aux_sym_2804 (x 0) :=
      (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have aux_sym_7119 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) ≤ k * (aux_sym_1872 * T) := by
    have h1 := dist_sum_le_lem_6 (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [aux_eq_zero_lem_1539] at h1
    calc aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) = dist (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, aux_sym_1872 * T := Finset.sum_le_sum fun v _ => by
          rw [h_step_5616]
          show aux_sym_2804 _ ≤ _
          rw [((w.core P).aux_eq_lem_14581 (x (c v)) 0).2]
          exact hxs _
      _ = k * (aux_sym_1872 * T) := by simp
  have hdist : dist (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := dist_sum_le_lem_6 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, h_step_55146 v]
          exact h_step_32744 v (Finset.mem_univ _) h_step_41180 h_step_29080
      _ = k * e₁ := by simp
  have aux_sym_2412 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) = aux_sym_2804 (aux_sym_4249.aux_sym_1256.aux_sym_312 (P : ℕ) N' (auxDef_1360 x) OnePoint.infty) := by
    have hhom : aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0 = (w.core P).aux_decl_62 (aux_sym_10283 (P : ℕ) (N'.map ρ) zc s0) :=
      aux_eq_lem_12801 (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).aux_sym_6360 Unit)
    rw [hhom, ((w.core P).aux_eq_lem_14581 _ 0).2]
    rfl
  have h_step_2530 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (aux_sym_9839 P h_step_32314)⟩
  have h_step_44574 := (eq_of_prime_nnreal_lem_6 (p := (P : ℕ)) w.aux_sym_545 b hb h_step_2530).1
  have h_step_39906 := eq_of_prime_nnreal_lem_4 (p := (P : ℕ)) w.aux_sym_545 (b none) (b (some (.inr j))) (hb _) (hb _)
    (h_step_2530 none) (h_step_2530 _)
  have h_step_1806 : 0 ≤ cardDef_67 aux_sym_1872 T h_step_25573 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold cardDef_67 aux_sym_2300
    positivity
  have hL : (k : ℝ) ^ 2 * nnrealSumDef_18 n b - 2 * k * integralNnrealFinsetDef_2 n (b none) (b (some (.inr j))) ≤
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := h_step_25907 OnePoint.infty
    rw [h_step_49264, h_step_44574, h_step_39906, ← aux_sym_2412] at h
    exact h
  have h_step_9945 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 + 1 := h_step_35349
  have aux_sym_706 : 0 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) := aux_sym_6881 _
  have ha0 : 0 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) := aux_sym_6881 _
  have aux_sym_8343 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) = dist (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) = dist (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have aux_sym_8524 : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) h_step_25182
  have hsq : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [aux_sym_8343]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) * (aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z s0))]
  have h_step_46166 : aux_sym_2804 (aux_sym_10283 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (aux_sym_1872 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right aux_sym_7119 aux_sym_8524
  have hpos : 0 ≤ (k : ℝ) ^ 2 * aux_sym_1872 * T * (98 * e₁ + 300) := by positivity
  have h_step_3163 : 0 ≤ aux_sym_1872 ^ 2 * T := by positivity
  linarith only [hL, hsq, h_step_46166, h_step_9945, h_step_1806, hpos, h_step_3163]

end aux_sym_9833.AuxNs4942
