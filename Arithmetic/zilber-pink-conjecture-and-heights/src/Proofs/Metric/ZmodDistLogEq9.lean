module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.ZMod.ZmodPrimeNnreal47
public import Proofs.Matrix.MatrixNnreal
import Proofs.Measure.MeasureZmodPrime180
import Proofs.Measure.MeasureDistLog12
import Proofs.Metric.DistNnrealFinset23
import Proofs.Measure.MeasureIntegralPrimeEq5
import Proofs.Measure.MeasureZmodNnrealEq11
import Proofs.Measure.MeasureIntegrableIntegralEq77
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Metric.DistSqrtNnrealLe2
import Proofs.ZMod.ZmodPrimeNnreal46
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs4942
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

private theorem aux_eq_lem_9932 (w : AuxNs1686) (P : Nat.Primes) (aux_sym_8534 : aux_sym_788) :
    w.A.auxDef_6224 P (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) = aux_sym_8534.aux_sym_191 (w.A.res P) := by
  unfold aux_sym_788.aux_sym_191 finsetDef_215
  rw [aux_eq_lem_8263, aux_sym_279.aux_eq_lem_9831 _ _ (of_finset_lem_193 _)]

private theorem aux_eq_lem_1822 (w : AuxNs1686) (P : Nat.Primes) (aux_sym_8534 : aux_sym_788) :
    (w.core P).aux_decl_62 (aux_sym_8534.aux_sym_191 (w.core P).W') = aux_sym_8534.aux_sym_191 (w.A.res P) := by
  unfold aux_sym_788.aux_sym_191 finsetDef_215
  rw [Core.aux_sym_5140]
  congr 1
  exact (w.core P).F _ (of_finset_lem_193 _)

variable (w : AuxNs1686) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 lo hi h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ) (c : Fin k → ℤ) (D : aux_sym_10033.AuxStruct29 w.A.M k)

private theorem aux_lem_12733 {A : aux_sym_279} {y : A.M.F} {r : ℕ} (hy : AuxNs2652 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : AuxNs3783 y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have aux_sym_2075 : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [aux_sym_2075]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have aux_sym_9696 : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast aux_sym_9696) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem of_zmod_lem_68 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → aux_sym_1797 → ZMod m} (hE : AuxNs2909 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    AuxNs2909 fun o α => zmodDef_11 E i j' s α o := by
  have h := aux_sym_4249.AuxNs1028.AuxNs4032.aux_lem_15142 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [zmodDef_11, one_mul] using h

private theorem aux_eq_lem_8369 {K : Type} [Field K] (W : AuxStruct53 K) (aux_sym_8534 : aux_sym_788) :
    aux_sym_2804 (aux_sym_8534.aux_sym_191 W) = aux_sym_2804 (aux_sym_8534.top W) := by
  have hnt : aux_sym_8534.aux_sym_191 W ⊞₂ aux_sym_8534.top W = 0 := AuxNs2796.aux_eq_zero_lem_9 (W := W) aux_sym_8534
  have hsq : aux_sym_2804 (aux_sym_8534.aux_sym_191 W) ^ 2 + aux_sym_2804 (aux_sym_8534.top W) ^ 2 + 2 * aux_sym_6129 (aux_sym_8534.aux_sym_191 W) (aux_sym_8534.top W) = 0 := by
    rw [← aux_eq_lem_15214, hnt, aux_eq_zero_lem_2150]; ring
  have hip := aux_le_lem_2748 (aux_sym_8534.aux_sym_191 W) (aux_sym_8534.top W)
  have aux_sym_1561 : -(aux_sym_2804 (aux_sym_8534.aux_sym_191 W) * aux_sym_2804 (aux_sym_8534.top W)) ≤ aux_sym_6129 (aux_sym_8534.aux_sym_191 W) (aux_sym_8534.top W) := by
    linarith [neg_abs_le (aux_sym_6129 (aux_sym_8534.aux_sym_191 W) (aux_sym_8534.top W))]
  have h1 : (aux_sym_2804 (aux_sym_8534.aux_sym_191 W) - aux_sym_2804 (aux_sym_8534.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : aux_sym_2804 (aux_sym_8534.aux_sym_191 W) - aux_sym_2804 (aux_sym_8534.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem eq_of_nnreal_option_lem {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    nnrealSumDef_11 n b = nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) + (integralNnrealFinsetDef_3 n (b none) +
      nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold nnrealSumDef_11
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem aux_le_lem_10533 {X S aux_sym_5258 T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (aux_sym_9572 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (h_step_53716 : aux_sym_5258 ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * aux_sym_5258 ≤ T * Λ := by
  have h_step_54353 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * aux_sym_5258 ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left h_step_53716 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left h_step_24673 aux_sym_9572
  linarith only [h1, h2, h4, hΛ, h5]

private theorem log_le_lem_254 {X S B T aux_sym_1382 aux_sym_2073 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : aux_sym_1382 ≤ B) (h_step_12033 : aux_sym_2073 ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    aux_sym_1382 + aux_sym_2073 + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have h_step_54353 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have aux_sym_5417 : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact aux_sym_5417.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this h_step_54353
      _ = X ^ 7 := by ring
  have h_step_22240 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, h_step_22240, hDz, h_step_12033, hB, hT]

theorem le_of_zmod_dist_lem_4 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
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
    ∀ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.A.toAuxStruct53) ^ 2 ≤ 3 * T → ∀ v,
      -(nnrealSumDef_11 n (fun b' : σ₁ => b (some (.inr b'))) + (integralNnrealFinsetDef_3 n (b none) +
        nnrealSumDef_11 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        aux_sym_6129 (D.z v) (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
  intro aux_sym_8534 htop v
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith only [hT]
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_13647 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [aux_sym_9068]) hε0.le
      linarith only [h5, hε]
  have h_step_876 : 1 ≤ aux_sym_1872 := by linarith only [aux_sym_4053]
  have hR1 : 1 ≤ R := by linarith only [aux_sym_1093, show 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity]
  have hnN : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) = aux_sym_2804 (aux_sym_8534.top w.A.toAuxStruct53) := aux_eq_lem_8369 _ aux_sym_8534
  have h_step_38307 : 0 ≤ aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := aux_sym_6881 _
  have h_step_55427 : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_step_9889 : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) ≤ T := by
    have h_step_20833 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_step_38307 (by linarith only [hT]) two_ne_zero).1 (h_step_55427.trans h_step_20833)
  have h_step_26659 : 1 ≤ aux_sym_1872 * T := by nlinarith only [h_step_876, aux_sym_9572]
  have h_step_20483 : aux_sym_1872 * T ≤ R := by
    have : aux_sym_1872 * T ≤ (aux_sym_1872 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_step_26659]) h_step_26659
    linarith only [this, aux_sym_1093, show (aux_sym_1872 * T) ^ 2 = aux_sym_1872 ^ 2 * T ^ 2 by ring]
  have h_step_27280 : aux_sym_2804 (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, h_step_40813, hP₀⟩ := AuxNs26.AuxNs6603.exists ω (aux_sym_9320 v) (lt_of_le_of_lt h_step_13647 (by norm_num))
    obtain ⟨E₀, h_step_35869⟩ := aux_sym_1020 P₀ h_step_40813
    have h7 := ω.aux_sym_9979 P₀ h_step_40813
    have hd := hP₀ E₀ h_step_35869
    have hU := of_zmod_lem_68 h_step_35869.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.log_card_le_of_nnreal_lem_3 P₀ h7 hb (ϱ := aux_sym_1872.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (aux_sym_6184 α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have h_step_17229 : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have aux_sym_8200 : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ h_step_40813) h_step_17229 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt aux_sym_8200
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have h_step_11045 : ((aux_sym_1872.toNNReal : ℝ≥0) : ℝ) = aux_sym_1872 := Real.coe_toNNReal _ (by linarith only [h_step_876])
    rw [h_step_11045] at hnl
    have h_step_39589 : aux_sym_2804 (w.aux_decl_413 P₀ n b (zmodDef_11 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ aux_sym_1872 * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_step_876]))
    have h_step_35581 : aux_sym_2804 (w.A.auxDef_6224 P₀ (D.z v)) ≤ e₁ + aux_sym_1872 * T := by
      generalize w.aux_decl_413 P₀ n b (zmodDef_11 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd h_step_39589
      have h1 := dist_triangle (w.A.auxDef_6224 P₀ (D.z v)) L 0
      have e1 : aux_sym_2804 (w.A.auxDef_6224 P₀ (D.z v)) = dist (w.A.auxDef_6224 P₀ (D.z v)) 0 := rfl
      have e2 : aux_sym_2804 L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, h_step_39589, e2]
    rw [aux_sym_279.aux_eq_lem_7953] at h_step_35581
    linarith only [h_step_35581, he₁, h_step_876, aux_sym_9572, h_step_20483, show aux_sym_1872 ≤ aux_sym_1872 * T from le_mul_of_one_le_right (by linarith only [h_step_876]) aux_sym_9572]
  set X : ℝ := R + B + T + 100 with h_step_47152
  have hB0 : 0 ≤ B := le_trans (w.d.aux_sym_3481 (hfin v)) (hD v)
  have h_step_33784 : 100 ≤ X := by linarith only [h_step_47152, hR1, hB0, hT]
  have h_step_54353 : 0 < X := by linarith only [h_step_33784]
  set e' : ℝ := 1 / (16 * X) with h_step_39918
  have he'0 : 0 < e' := by positivity
  have h_step_4642 : e' ≤ 1 := by
    rw [h_step_39918, div_le_one (by positivity)]; linarith only [h_step_33784]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have h_step_16289 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have h_step_54269 : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, h_step_33784]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h_step_16289, h_step_33784])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with h_step_52427
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) h_step_16289
  set S : ℝ := 200 * X ^ 3 with h_step_38171
  have h_step_31342 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_step_33784])
    nlinarith only [this, h_step_54353]
  have h_step_35244 := aux_lem_17305 w aux_sym_8534 aux_sym_9572 he'0 h_step_4642 h_step_9889
  obtain ⟨y, aux_sym_10730, h_step_28654, h_step_12033, hdy, -⟩ := w.dist_le_lem_214 h_step_35244 aux_sym_6035
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_step_39918]; field_simp; ring
    have h_step_1003 : T ≤ X := by linarith only [h_step_47152, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_step_1003 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_step_33784])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_step_33784])
    rw [h1, h_step_38171]
    nlinarith only [h2, h3, h4, h_step_54353]
  have h_step_29832 : AuxNs3783 y δ S := aux_lem_3703 h_step_28654 hyS
  have h_step_51707 : AuxNs3783 (D.z v) δ S := by
    rw [h_step_52427]
    refine aux_lem_12733 (D.int v) hm1 ?_
    linarith only [hR v, h_step_47152, hB0, hT, h_step_31342, h_step_38171]
  have h_step_21803 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_step_33784])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_step_33784])
    linarith only [h3, h4, h_step_38171]
  obtain ⟨-, h_step_27019, -⟩ := w.dist_log_le_lem_32 aux_sym_6035 h_step_21803 (hfin v) aux_sym_10730 h_step_51707 h_step_29832
  set aux_sym_5258 : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with h_step_9517
  have hK0 : 0 < T / (4 * S) := by positivity
  have aux_sym_1068 := ω.lt_of_log_sum_lem (fun P => w.A.aux_sym_139 P (D.z v) y) (fun P => aux_sym_279.aux_le_lem_7000 P _ _) hK0 (h_step_27019 ω.S)
  have h_step_53716 : aux_sym_5258 ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have h_step_1003 : T ≤ X := by linarith only [h_step_47152, hR1, hB0]
    have hBX : B ≤ X := by linarith only [h_step_47152, hR1, hT]
    have := log_le_lem_254 (m := (m : ℝ)) h_step_33784 h_step_38171 hBX h_step_1003 (hD v) h_step_12033 (by exact_mod_cast hm1) h_step_54269
    exact this
  have h_step_42742 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_step_54353.le ?_ 80) hΛ
    nlinarith only [h_step_54353, aux_sym_9068]
  have h_step_21241 := aux_le_lem_10533 h_step_33784 h_step_38171 aux_sym_9572 h_step_42742 h_step_53716
  have h_step_29987 : aux_sym_5258 / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have h_step_24673 : 0 < ω.Λ := ω.fld_258
    have h_step_416 : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ h_step_416]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [h_step_21241, show aux_sym_5258 * (8 * S) = 8 * S * aux_sym_5258 by ring]
  obtain ⟨P, h_step_32314, h_step_26430, h_step_22448⟩ := AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω (aux_sym_9320 v) aux_sym_1068) (by linarith only [h_step_29987, h_step_13647])
  obtain ⟨E, hE⟩ := aux_sym_1020 P h_step_32314
  have h7 := ω.aux_sym_9979 P h_step_32314
  have hd := h_step_26430 E hE
  have h_step_25182 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := of_zmod_lem_68 hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.sum_le_lem_65 (w.sys P h7) hb hU aux_sym_8534
  have h_step_42243 : ∑ α, Cone.aux_sym_127 P n (b α) = nnrealSumDef_11 n b := by
    have := (eq_of_prime_nnreal_lem_6 w.aux_sym_545 b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (aux_sym_9839 P h_step_32314)⟩)).2
    exact this
  have h_step_6276 : aux_sym_6129 (w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (aux_sym_8534.aux_sym_191 (w.A.res P)) ≥ -nnrealSumDef_11 n b := by
    rw [w.eq_of_zmod_nnreal_lem_21 P h7, ← aux_eq_lem_1822 w P aux_sym_8534, ((w.core P).aux_eq_lem_14581 _ _).1, ← h_step_42243]
    exact hneg
  generalize w.aux_decl_413 P n b (zmodDef_11 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd h_step_6276
  have h_step_37744 : aux_sym_2804 (aux_sym_8534.aux_sym_191 (w.A.res P)) = aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
    rw [← aux_eq_lem_9932, aux_sym_279.aux_eq_lem_7953]
  have hnz : aux_sym_2804 (w.A.auxDef_6224 P (D.z v)) = aux_sym_2804 (D.z v) := aux_sym_279.aux_eq_lem_7953 _ _
  have h2 := aux_le_lem_3977 (aux_sym_8534.aux_sym_191 (w.A.res P)) (w.A.auxDef_6224 P (D.z v)) L
  have h3 := (AuxNs273.dist_le_lem_179 w.d aux_sym_6035 (hfin v) aux_sym_10730 h_step_51707 h_step_29832 P).2
  have h4 := aux_le_lem_3977 (w.A.auxDef_6224 P (D.z v)) (w.A.auxDef_6224 P y) (aux_sym_8534.aux_sym_191 (w.A.res P))
  have h5 := aux_le_lem_3977 (D.z v) (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) y
  have hdr : dist (w.A.auxDef_6224 P y) (aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ dist y (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
    rw [← aux_eq_lem_9932]; exact w.dist_le_lem_162 P _ _
  have hdist : dist y (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_step_39918]
  have h_step_37400 : aux_sym_2804 (D.z v) ≤ 2 * X := by linarith only [h_step_27280, h_step_47152, hB0, hT]
  have hA : aux_sym_2804 (D.z v) * dist y (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) ≤ 3 / 8 := by
    have := mul_le_mul h_step_37400 hdist dist_nonneg (by linarith only [h_step_54353])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) ≤ e₁ * T := mul_le_mul_of_nonneg_left h_step_9889 h_step_25182
  have hC : 4 * S * w.A.aux_sym_139 P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using h_step_22448)
    linarith only [this, show w.A.aux_sym_139 P (D.z v) y * (4 * S) = 4 * S * w.A.aux_sym_139 P (D.z v) y by ring]
  have hD1 : dist (w.A.auxDef_6224 P (D.z v)) L ≤ e₁ := hd
  have hB' : aux_sym_2804 (aux_sym_8534.aux_sym_191 (w.A.res P)) * dist (w.A.auxDef_6224 P (D.z v)) L ≤ e₁ * aux_sym_2804 (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) := by
    rw [h_step_37744, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 h_step_38307
  have hA' : aux_sym_2804 (w.A.auxDef_6224 P (D.z v)) * dist (w.A.auxDef_6224 P y) (aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (aux_sym_6881 _)).trans hA
  have h_step_49142 : aux_sym_2804 (D.z v) * dist (aux_sym_8534.aux_sym_191 w.A.toAuxStruct53) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [aux_sym_876 (aux_sym_8534.aux_sym_191 (w.A.res P)) (w.A.auxDef_6224 P (D.z v)), aux_sym_876 (aux_sym_8534.aux_sym_191 (w.A.res P)) L] at h2
  rw [← eq_of_nnreal_option_lem]
  have h2' := (abs_le.1 h2).1
  have h_step_6129 := (abs_le.1 h4).1
  have h_step_5302 := (abs_le.1 h5).1
  have h_step_39840 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_step_25182, aux_sym_9572]
  linarith only [h_step_6276, h2', h3, h_step_6129, h_step_5302, hA', h_step_49142, hB, hB', hC, h_step_39840]

end aux_sym_9833.AuxNs4942
