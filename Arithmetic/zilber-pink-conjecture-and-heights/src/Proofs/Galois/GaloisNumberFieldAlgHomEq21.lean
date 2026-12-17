module
public import Proofs.Integration.IntegralGaloisNumberField4
import Proofs.Measure.MeasureGaloisNumberField292
import Proofs.Galois.GaloisNumberFieldDist18
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Measure.MeasureGaloisNumberFieldLe340
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Measure.MeasureZmodPrime180
import Proofs.Measure.MeasureIntegralPrimeEq5
import Proofs.Measure.MeasureZmodNnrealEq11
import Proofs.Measure.MeasureIntegrableIntegralEq77
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureDistLog12
import Proofs.ZMod.ZmodPrimeNnreal46
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasurableMeasureIntegralIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

private theorem aux_eq_lem_7856 (W : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (aux_sym_8534 : aux_sym_788) :
    (W.core P).aux_decl_62 (aux_sym_8534.aux_sym_191 (W.core P).W') = aux_sym_8534.aux_sym_191 (W.A.res P) := by
  unfold aux_sym_788.aux_sym_191 finsetDef_215
  rw [Core.aux_sym_5140]
  congr 1
  exact (W.core P).F _ (of_finset_lem_193 _)

private theorem sum_le_of_zmod_nnreal_lem_13 (W : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, AuxNs5949 n (a i))
    {E : ν → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o i => E i o) (aux_sym_8534 : aux_sym_788) :
    -(∑ i, Cone.aux_sym_127 P n (a i)) ≤ aux_sym_6129 (W.aux_decl_413 P n a E) (aux_sym_8534.aux_sym_191 (W.A.res P)) := by
  rw [W.eq_of_zmod_nnreal_lem_21 P h7, ← aux_eq_lem_7856 W P aux_sym_8534, ((W.core P).aux_eq_lem_14581 _ _).1]
  exact Cone.sum_le_lem_65 (W.sys P h7) ha hE aux_sym_8534

private theorem of_zmod_lem_138 {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → aux_sym_1797 → ZMod m} (hE : AuxNs2909 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    AuxNs2909 fun o α => zmodDef_11 E i j' s α o := by
  have h := aux_sym_4249.AuxNs1028.AuxNs4032.aux_lem_15142 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [zmodDef_11, one_mul] using h

private theorem aux_eq_lem_13110 {K : Type} [Field K] (W : AuxStruct53 K) (aux_sym_8534 : aux_sym_788) :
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

private theorem of_galois_number_field_lem_19 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L}
    {y : w.W.M.F} {r : ℕ} (hy : AuxNs2652 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    AuxNs3783 y (1 / (m : ℝ)) S := by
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

private theorem log_le_lem_144 {X S B T c aux_sym_1382 aux_sym_2073 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : aux_sym_1382 ≤ B) (h_step_12033 : aux_sym_2073 ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    aux_sym_1382 + aux_sym_2073 + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have h_step_54353 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have aux_sym_5417 : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have h_step_46413 : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have h_step_31342 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [h_step_31342]
    nlinarith only [h1, hm1]
  have h_step_31711 : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right h_step_31711 hS0.le
    exact mul_le_mul this aux_sym_5417 h_step_46413 (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have aux_sym_4786 : 0 ≤ T := hc0.trans hc
  have h3 : aux_sym_2073 ≤ X * (X + 1) := h_step_12033.trans (mul_le_mul h_step_31711 (by linarith only [hT]) (by linarith only [aux_sym_4786]) h_step_54353)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have aux_sym_8407 : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have aux_sym_6691 : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left aux_sym_8407 h_step_54353
      nlinarith only [this]
    nlinarith only [a1, aux_sym_8407, aux_sym_6691, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg h_step_54353 8]

private theorem aux_le_lem_9995 {X S aux_sym_5258 T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (aux_sym_9572 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (h_step_53716 : aux_sym_5258 ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * aux_sym_5258 / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have h_step_54353 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have aux_sym_4786 : 0 < T := by linarith only [aux_sym_9572]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * aux_sym_5258 ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * aux_sym_5258 ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left h_step_53716 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos h_step_54353 11]
  have h5 : c * aux_sym_5258 * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, aux_sym_4786]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {aux_sym_5829 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L}
  {cN : Fin k → ℤ} {D : aux_sym_10033.AuxStruct29 w.W.M k}

theorem aux_le_lem_5428 (hI : AlgHomZmodDistStruct w ω n T aux_sym_1872 h_step_47293 τ h_step_25573 ε e₁ R B j aux_sym_5829 b k V cN D) :
    ∀ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -nnrealSumDef_11 n b - 10 * (e₁ + 3) * T ≤ aux_sym_6129 (D.z v) (aux_sym_8534.aux_sym_191 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro aux_sym_8534 htop v
  have hT := hI.hT
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith only [hT]
  have aux_sym_9068 : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have h_step_13647 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [aux_sym_9068]) hε0.le
      linarith only [h5, hI.hε]
  have h_step_876 : 1 ≤ aux_sym_1872 := by linarith only [hI.aux_sym_4053]
  have hR1 : 1 ≤ R := by linarith only [hI.aux_sym_1093, show 0 ≤ aux_sym_1872 ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_33471 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have h_step_35103 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, h_step_33471]
  have h_step_50758 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_eq_lem, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have h_step_19654 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, h_step_50758]; push_cast; linarith only [hI.hcard]
  have hnN : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) = aux_sym_2804 (aux_sym_8534.top w.W) := aux_eq_lem_13110 _ aux_sym_8534
  have h_step_38307 : 0 ≤ aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) := aux_sym_6881 _
  have h_step_55427 : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_step_9889 : aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) ≤ T := by
    have h_step_20833 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_step_38307 (by linarith only [hT]) two_ne_zero).1 (h_step_55427.trans h_step_20833)
  have h_step_26659 : 1 ≤ aux_sym_1872 * T := by nlinarith only [h_step_876, aux_sym_9572]
  have h_step_20483 : aux_sym_1872 * T ≤ R := by
    have : aux_sym_1872 * T ≤ (aux_sym_1872 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_step_26659]) h_step_26659
    linarith only [this, hI.aux_sym_1093, show (aux_sym_1872 * T) ^ 2 = aux_sym_1872 ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with h_step_47152
  have hB0 : 0 ≤ B := le_trans (w.aux_sym_5700 (hI.hfin v)) (hI.hD v)
  have h_step_33784 : 100 ≤ X := by linarith only [h_step_47152, hR1, hB0, hT]
  have h_step_54353 : 0 < X := by linarith only [h_step_33784]
  have h_step_1003 : T ≤ X := by linarith only [h_step_47152, hR1, hB0]
  have hBX : B ≤ X := by linarith only [h_step_47152, hR1, hT]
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
  have hS0 : 0 < S := by positivity
  have h_step_31342 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_step_33784])
    nlinarith only [this, h_step_54353]
  have h_step_35244 := aux_lem_17305 w aux_sym_8534 aux_sym_9572 he'0 h_step_4642 h_step_9889
  obtain ⟨y, aux_sym_10730, h_step_28654, h_step_12033, hdy, -⟩ := w.dist_le_lem_214 h_step_35244 aux_sym_6035
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_step_39918]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_step_1003 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_step_33784])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_step_33784])
    rw [h1, h_step_38171]
    nlinarith only [h2, h3, h4, h_step_54353]
  have h_step_29832 : AuxNs3783 y δ S := aux_lem_3703 h_step_28654 hyS
  have h_step_51707 : AuxNs3783 (D.z v) δ S := by
    rw [h_step_52427]
    refine of_galois_number_field_lem_19 (D.int v) hm1 ?_
    linarith only [hI.hR v, h_step_47152, hB0, hT, h_step_31342, h_step_38171]
  have h_step_21803 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_step_33784])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_step_33784])
    linarith only [h3, h4, h_step_38171]
  obtain ⟨-, h_step_27019, -⟩ := w.dist_log_le_lem_32 aux_sym_6035 h_step_21803 (hI.hfin v) aux_sym_10730 h_step_51707 h_step_29832
  have hK0 : 0 < T / (4 * S) := by positivity
  have aux_sym_1068 := w.card_lt_of_finset_sum_lem_2 hI.hω (fun q => w.auxDef_958 q (D.z v) y S)
    (fun q => (MeasureGaloisNs130.dist_le_lem_271 w q (hI.hfin v) aux_sym_10730 hS0).1) h_step_27019 hK0
  have h_step_53716 : w.aux_decl_136 (D.z v) + w.aux_decl_136 y + w.aux_sym_9065 * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have h_step_35407 : 0 ≤ w.aux_sym_9065 := le_trans (by linarith only [hD1]) w.card_le_lem_138
    exact log_le_lem_144 (m := (m : ℝ)) h_step_33784 h_step_38171 hBX h_step_1003 hI.aux_sym_10160 h_step_35407 (hI.hD v)
      (h_step_12033.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) h_step_54269
  have h_step_42742 : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_step_54353.le ?_ 90) hI.hΛ
    nlinarith only [h_step_54353, aux_sym_9068]
  have h_step_29987 := aux_le_lem_9995 h_step_33784 h_step_38171 aux_sym_9572 h_step_35103 (by linarith only [hD1]) h_step_42742 h_step_53716
  obtain ⟨P, h_step_32314, h_step_26430, h_step_22448⟩ :=
    AuxNs26.AuxNs6603.exists ω (AuxNs26.AuxNs6603.aux_decl_400 ω (hI.aux_sym_9320 v) aux_sym_1068) (by linarith only [h_step_29987, h_step_13647])
  have h_step_26850 : P ∈ w.aux_sym_5458 := hI.hω (Finset.mem_coe.2 h_step_32314)
  obtain ⟨E, hE⟩ := hI.aux_sym_1020 P h_step_32314
  have h7 := ω.aux_sym_9979 P h_step_32314
  have hd := h_step_26430 E hE
  have h_step_25182 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have aux_sym_8036 : ((none, aux_sym_5829) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), aux_sym_5829) := by simp
  have hU : AuxNs2909 fun o i =>
      zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert of_zmod_lem_138 hE.1 aux_sym_8036 ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨aux_sym_9593, hLc⟩ : ∃ aux_sym_9593 : (w.A.res P).M.F, aux_sym_9593 = w.aux_sym_345.aux_decl_413 P n b
      (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have h_step_40507 : dist (w.aux_sym_27 P (D.z v)) aux_sym_9593 ≤ e₁ := by rw [hLc]; exact hd
  have h_step_42243 : ∑ i, Cone.aux_sym_127 P n (b i) = nnrealSumDef_11 n b :=
    (eq_of_prime_nnreal_lem_6 w.aux_sym_545 b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.aux_sym_9839 P h_step_32314)⟩)).2
  have h_step_6276 : -nnrealSumDef_11 n b ≤ aux_sym_6129 aux_sym_9593 (aux_sym_8534.aux_sym_191 (w.A.res P)) := by
    rw [hLc, ← h_step_42243]; exact sum_le_of_zmod_nnreal_lem_13 w.aux_sym_345 P h7 hI.hb hU aux_sym_8534
  have aux_sym_6924 : aux_sym_2804 aux_sym_9593 ≤ aux_sym_1872 * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have h_step_17229 : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have aux_sym_8200 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul h_step_19654 (hI.hn P h_step_32314) h_step_17229 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt aux_sym_8200
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.aux_sym_345.log_card_le_of_nnreal_lem_3 P h7 hI.hb (ϱ := aux_sym_1872.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.aux_sym_6184 i 0 μ)) hU
    have h_step_11045 : ((aux_sym_1872.toNNReal : ℝ≥0) : ℝ) = aux_sym_1872 := Real.coe_toNNReal _ (by linarith only [h_step_876])
    rw [h_step_11045] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_step_876]))
  have h_step_22983 : aux_sym_2804 (w.aux_sym_27 P (D.z v)) = aux_sym_2804 (D.z v) := (w.aux_eq_lem_16468 h_step_26850 (D.z v)).2
  have h_step_37400 : aux_sym_2804 (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.aux_sym_27 P (D.z v)) aux_sym_9593 0
    have e1 : aux_sym_2804 (w.aux_sym_27 P (D.z v)) = dist (w.aux_sym_27 P (D.z v)) 0 := rfl
    have e2 : aux_sym_2804 aux_sym_9593 = dist aux_sym_9593 0 := rfl
    have aux_sym_6184 : aux_sym_1872 ≤ aux_sym_1872 * T := le_mul_of_one_le_right (by linarith only [h_step_876]) aux_sym_9572
    linarith only [h1, e1, e2, h_step_40507, aux_sym_6924, h_step_22983, hI.he₁, h_step_20483, aux_sym_6184, h_step_47152, hB0, hT]
  have h_step_34766 : w.aux_sym_27 P (aux_sym_8534.aux_sym_191 w.W) = aux_sym_8534.aux_sym_191 (w.A.res P) := by
    unfold aux_sym_788.aux_sym_191
    rw [w.aux_eq_lem_7466 h_step_26850, w.eq_of_finset_lem_344 h_step_26850]
  have h_step_37744 : aux_sym_2804 (aux_sym_8534.aux_sym_191 (w.A.res P)) = aux_sym_2804 (aux_sym_8534.aux_sym_191 w.W) := by
    rw [← h_step_34766]; exact (w.aux_eq_lem_16468 h_step_26850 _).2
  have aux_sym_7917 := MeasureGaloisNs130.dist_le_lem_271 w (w.auxDef_7721 P h_step_26850) (hI.hfin v) aux_sym_10730 hS0
  have h_step_52102 : dist (D.z v) y ^ 2 ≤ dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_27 P y) ^ 2 +
      8 * S * w.auxDef_958 (w.auxDef_7721 P h_step_26850) (D.z v) y S := by
    rw [w.aux_sym_4429 h_step_26850, w.aux_sym_4429 h_step_26850]; exact aux_sym_7917.2.2
  have hcol : w.auxDef_958 (w.auxDef_7721 P h_step_26850) (D.z v) y S < T / (4 * S) := h_step_22448 h_step_26850
  have hC : 4 * S * w.auxDef_958 (w.auxDef_7721 P h_step_26850) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have aux_sym_2347 := dist_lem (D.z v) y
  have aux_sym_7377 := dist_lem (w.aux_sym_27 P (D.z v)) (w.aux_sym_27 P y)
  rw [h_step_22983, (w.aux_eq_lem_16468 h_step_26850 y).2] at aux_sym_7377
  have h_step_42714 : aux_sym_6129 (w.aux_sym_27 P (D.z v)) (w.aux_sym_27 P y) ≤ aux_sym_6129 (D.z v) y + T := by
    linarith only [h_step_52102, aux_sym_2347, aux_sym_7377, hC]
  have hdist : dist y (aux_sym_8534.aux_sym_191 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_step_39918]
  have hdr : dist (w.aux_sym_27 P y) (aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ dist y (aux_sym_8534.aux_sym_191 w.W) := by
    rw [← h_step_34766]; exact w.dist_le_lem_156 P _ _
  have hA : aux_sym_2804 (D.z v) * dist y (aux_sym_8534.aux_sym_191 w.W) ≤ 3 / 8 := by
    have := mul_le_mul h_step_37400 hdist dist_nonneg (by linarith only [h_step_54353])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : aux_sym_2804 (w.aux_sym_27 P (D.z v)) * dist (w.aux_sym_27 P y) (aux_sym_8534.aux_sym_191 (w.A.res P)) ≤ 3 / 8 := by
    rw [h_step_22983]; exact (mul_le_mul_of_nonneg_left hdr (aux_sym_6881 _)).trans hA
  have h_step_49142 : aux_sym_2804 (D.z v) * dist (aux_sym_8534.aux_sym_191 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : aux_sym_2804 (aux_sym_8534.aux_sym_191 (w.A.res P)) * dist (w.aux_sym_27 P (D.z v)) aux_sym_9593 ≤ e₁ * T := by
    rw [h_step_37744, mul_comm]; exact mul_le_mul h_step_40507 h_step_9889 h_step_38307 h_step_25182
  have h2 := aux_le_lem_3977 (aux_sym_8534.aux_sym_191 (w.A.res P)) (w.aux_sym_27 P (D.z v)) aux_sym_9593
  rw [aux_sym_876 (aux_sym_8534.aux_sym_191 (w.A.res P)) (w.aux_sym_27 P (D.z v)), aux_sym_876 (aux_sym_8534.aux_sym_191 (w.A.res P)) aux_sym_9593] at h2
  have h4 := aux_le_lem_3977 (w.aux_sym_27 P (D.z v)) (w.aux_sym_27 P y) (aux_sym_8534.aux_sym_191 (w.A.res P))
  have h5 := aux_le_lem_3977 (D.z v) (aux_sym_8534.aux_sym_191 w.W) y
  have h2' := (abs_le.1 h2).1
  have h_step_6129 := (abs_le.1 h4).1
  have h_step_5302 := (abs_le.1 h5).1
  have h_step_39840 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_step_25182, aux_sym_9572]
  linarith only [h_step_6276, h2', h_step_6129, h_step_5302, h_step_42714, hA', h_step_49142, hB', h_step_39840]

end aux_sym_9833.Field.AuxNs305
