module
public import Proofs.Measure.MeasurableMeasureIntegralLe43
public import Proofs.Measure.MeasureIntegrableZmod
public import Proofs.Measure.MeasurableMeasureIntegral80
public import Proofs.Measure.MeasureZmodPrime120
public import Proofs.Measure.MeasurableMeasureZmodEq6
public import Proofs.Measure.MeasurableMeasureIntegrable144

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs124.MeasurableMeasureNs60
open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

theorem le_of_zmod_dist_lem_6 (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, AuxNs3134 e ∧ z v = ℓ v ⊞₂ e) (η : aux_sym_3096 p W.M) (hfin : η.AuxNs1207)
    (h_step_13645 : ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) x ≤ d) :
    AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => ℓ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) η -
        aux_sym_2804 (aux_sym_312 p N z s) * d ≤ aux_sym_6129 (aux_sym_312 p N z s) x := by
  have h1 : AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => ℓ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) η ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) η := by
    unfold AuxNs4528.AuxNs6552
    rw [Finset.sum_map, Finset.sum_map]
    simp only [AuxNs5099.eq_of_zmod_lem_284]
    refine sub_le_sub_right (Finset.sum_le_sum fun v aux_sym_6589 => ?_) _
    obtain ⟨e, he, h_step_35465⟩ := hz v aux_sym_6589
    rw [h_step_35465]
    have hb := AuxNs4528.aux_le_lem_10053 η (aux_sym_138 (K := aux_sym_7932 p) p v) (ℓ v) e
    linarith [h_step_13645 e he]
  have h2 := (of_zmod_lem_193 N z).le η hfin
  have h3 := AuxNs4528.aux_le_lem_412 η (aux_sym_8794 N z) (aux_sym_138 (K := aux_sym_7932 p) p s)
  rw [eq_of_zmod_lem_134] at h3
  have h4 := (le_abs_self _).trans (aux_sym_4249.aux_sym_10020.aux_le_lem_3977 (aux_sym_312 p N z s) (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (aux_sym_6881 (aux_sym_312 p N z s))
  have aux_sym_10106 := aux_sym_876 (η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) (aux_sym_312 p N z s)
  linarith

open aux_sym_10207.AuxNs124.MeasurableMeasureNs68

variable {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem integral_finset_le_of_zmod_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (aux_sym_10603 : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, AuxNs3134 e ∧
      z v = zmodNnrealDef_14 S n (nnrealDef_91 n σ lo hi a (aux_sym_10603 v)) (nnrealDef_228 σ c (aux_sym_10603 v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p N z s) ≤ p) :
    ∑ v ∈ N, integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 v) -
        ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p - 2 ≤
      aux_sym_6129 (aux_sym_312 p N z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_step_4282 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have aux_sym_6142 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have h_step_23843 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have h_step_38016 : (0 : ℝ) < N'.card := by linarith
  have h_step_8465 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (aux_sym_2804 (aux_sym_312 p N z s) + 1)) with h_step_52427
  have h_step_14260 := aux_sym_6881 (aux_sym_312 p N z s)
  have hδ : 0 < δ := by positivity
  have h_step_18726 : AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, AuxNs5949 n (nnrealDef_91 n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ ha
    · exact AuxNs2527.MeasurableMeasureNs73.of_nnreal_lem_123 n lo
    · exact AuxNs2527.MeasurableMeasureNs73.of_nnreal_lem_123 n hi
  have h_step_15598 : ∀ j, AuxNs5949 n (nnrealDef_228 σ c j) := by
    intro j
    fin_cases j
    · exact aux_sym_9833.AuxNs2231.of_nnreal_lem_350 σ hc
    · exact h_step_18726
    · exact h_step_18726
  have hρ : ∀ j m, Measurable (nnrealDef_191 σ lo hi a c j m) ∧
      ∀ μ ∈ aux_decl_165 p, (nnrealDef_191 σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨measurable_lem_55 ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold aux_decl_165 at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (aux_sym_4153 m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, c m μ < a m μ →
      nnrealDef_228 σ c j m μ + nnrealDef_191 σ lo hi a c j m μ ≤ nnrealDef_91 n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ auxDef_5939 n (fun _ => lo) m μ
      simp [auxDef_5939, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ auxDef_5939 n (fun _ => hi) m μ
      simp [auxDef_5939, hmn]
  have h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, nnrealDef_191 σ lo hi a c j m μ ≤ t ∧
      t ≤ nnrealDef_91 n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, nnrealDef_228 σ c j m μ ≤ nnrealDef_91 n σ lo hi a j m μ ∧
        nnrealDef_91 n σ lo hi a j (m + 1) μ ≤ nnrealDef_228 σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ auxDef_5939 n (fun _ => lo) (n - 1) μ
      simp [auxDef_5939, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ auxDef_5939 n (fun _ => hi) (n - 1) μ
      simp [auxDef_5939, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, h_step_23817, -, h_step_13645, -, -, aux_sym_8921⟩ := integral_zmod_le_of_measurable_lem_2 S hW h_step_8465 ha hc hac hE hδ
    (nnrealDef_91 n σ lo hi a) (nnrealDef_228 σ c) (nnrealDef_191 σ lo hi a c) haJ h_step_15598 hρ h_step_43467 h_step_49295
  have hD := aux_sym_8921 N Finset.disjoint_sdiff aux_sym_10603 (fun v => aux_sym_4010 E₁ E₂ v) (fun v => aux_sym_8286 E₁ E₂ v)
    (fun v _ => aux_sym_9833.of_zmod_lem_21 E₁ E₂ v)
  have hC := le_of_zmod_dist_lem_6 N z (fun v => zmodNnrealDef_14 S n (nnrealDef_91 n σ lo hi a (aux_sym_10603 v)) (nnrealDef_228 σ c (aux_sym_10603 v)) E₁ E₂ v) hz
    η hfin h_step_13645 s (zmodNnrealDef_14 S n a c E₁ E₂ s) (h_step_23817 s)
  have hC' : AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) (fun v => zmodPrimeNnrealDef_6 S n (nnrealDef_91 n σ lo hi a
        (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (aux_sym_4010 E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
      zmodPrimeNnrealDef_6 S n (nnrealDef_228 σ c (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
        (aux_sym_8286 E₁ E₂ (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) η -
      aux_sym_2804 (aux_sym_312 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (a - c) (a - c)) + δ) ≤
      aux_sym_6129 (aux_sym_312 p N z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := hC
  have aux_sym_446 : ∑ v ∈ N, (integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (aux_decl_156 p n (nnrealDef_91 n σ lo hi a (aux_sym_10603 v) + nnrealDef_228 σ c (aux_sym_10603 v)) c +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_228 σ c (aux_sym_10603 v) m + nnrealDef_191 σ lo hi a c (aux_sym_10603 v) m))
          (aux_sym_9833.aux_sym_23 p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_191 σ lo hi a c (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => finset_sum_le_lem_15 ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp (aux_sym_10603 v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at aux_sym_446
  have hG := aux_le_lem_10314 (p := p) ha hc aux_sym_4153 hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ h_step_38016]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [h_step_52427, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ aux_sym_2804 (aux_sym_312 p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have aux_sym_7858 : aux_sym_2804 (aux_sym_312 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * aux_decl_156 p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have aux_sym_4074 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have h_step_49251 : √(2 * aux_decl_156 p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right aux_sym_4074 hsn)
    have h4 : aux_sym_2804 (aux_sym_312 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (a - c) (a - c))) ≤
        3 / 2 * (aux_sym_2804 (aux_sym_312 p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ h_step_38016]
      have h5 := mul_le_mul_of_nonneg_left h_step_49251 h_step_14260
      have aux_sym_10106 : aux_sym_2804 (aux_sym_312 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (a - c) (a - c))) * N'.card =
          aux_sym_2804 (aux_sym_312 p N z s) * √(2 * aux_decl_156 p n (a - c) (a - c)) := by
        field_simp
      rw [aux_sym_10106]
      linarith
    have h7 : 3 / 2 * (aux_sym_2804 (aux_sym_312 p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ h_step_38016]
      linarith
    have h_step_21241 : aux_sym_2804 (aux_sym_312 p N z s) * δ ≤ 1 / 4 := by
      rw [h_step_52427, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ aux_sym_2804 (aux_sym_312 p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end aux_sym_10207.AuxNs124.MeasurableMeasureNs60

namespace aux_sym_10207.AuxNs124
open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

def primeNnrealDef_5 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := aux_decl_156 p n a a + aux_decl_156 p n c c

def integralPrimeNnrealDef_4 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p

def zmodNnrealFinsetDef_16 (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, AuxNs3134 e ∧ z v = zmodNnrealDef_14 S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem card_le_of_zmod_nnreal_lem_6 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : zmodNnrealFinsetDef_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p N z s) ≤ p) :
    N.card * σ * primeNnrealDef_5 p n a c - integralPrimeNnrealDef_4 p n a c - 2 ≤ aux_sym_6129 (aux_sym_312 p N z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodNnrealDef_14 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodNnrealDef_14 aux_sym_5829
      rw [aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_4274]
    rw [hl]
    simp [primeNnrealDef_5, integralPrimeNnrealDef_4, aux_decl_156]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := MeasurableMeasureNs60.integral_finset_le_of_zmod_lem S hW ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v aux_sym_6589 => hz v aux_sym_6589) s h_step_7629
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 = σ * primeNnrealDef_5 p n a c := rfl
    rw [hg] at h
    unfold integralPrimeNnrealDef_4
    linarith

open Classical in
theorem zmod_card_le_of_nnreal_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : zmodNnrealFinsetDef_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, AuxNs3134 e ∧
      z v₀ = zmodNnrealDef_14 S n (auxDef_5939 n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * primeNnrealDef_5 p n a c - integralPrimeNnrealDef_4 p n a c + lo * aux_sym_127 p n a - 2 ≤
      aux_sym_6129 (aux_sym_312 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodNnrealDef_14 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodNnrealDef_14 aux_sym_5829
      rw [aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_4274]
    rw [hl]
    simp [primeNnrealDef_5, integralPrimeNnrealDef_4, aux_decl_156, aux_sym_9833.Cone.aux_sym_127]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨aux_sym_10603, h_step_9721⟩ : ∃ aux_sym_10603 : OnePoint (ZMod p) → Fin 3, ∀ v, aux_sym_10603 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, AuxNs3134 e ∧
        z v = zmodNnrealDef_14 S n (MeasurableMeasureNs68.nnrealDef_91 n σ lo hi a (aux_sym_10603 v)) (MeasurableMeasureNs68.nnrealDef_228 σ c (aux_sym_10603 v)) E₁ E₂ v ⊞₂ e := by
      intro v aux_sym_6589
      rcases Finset.mem_insert.1 aux_sym_6589 with rfl | h_step_54789
      · rw [h_step_9721, if_pos rfl]
        exact hz₀
      · have aux_sym_8036 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_step_54789)
        rw [h_step_9721, if_neg aux_sym_8036]
        exact hz v h_step_54789
    have h := MeasurableMeasureNs60.integral_finset_le_of_zmod_lem S hW ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) aux_sym_10603 hp' z hz' s h_step_7629
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 v) = ∑ _v ∈ N, MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_step_54789 => by rw [h_step_9721, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_step_54789))]
    have h0 : MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 = σ * primeNnrealDef_5 p n a c := rfl
    have h1 : MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 (v₀ : OnePoint (ZMod p))) = lo * aux_sym_9833.Cone.aux_sym_127 p n a := by
      rw [h_step_9721, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold integralPrimeNnrealDef_4
    linarith

open Classical in
theorem card_le_of_zmod_nnreal_lem_4 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : zmodNnrealFinsetDef_16 S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, AuxNs3134 e ∧
      z OnePoint.infty = zmodNnrealDef_14 S n (auxDef_5939 n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * primeNnrealDef_5 p n a c + hi * aux_sym_127 p n c - 2 ≤
      aux_sym_6129 (aux_sym_312 p (insert OnePoint.infty N) z s) (zmodNnrealDef_14 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodNnrealDef_14 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodNnrealDef_14 aux_sym_5829
      rw [aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_9833.Cone.AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_4274]
    rw [hl]
    simp [primeNnrealDef_5, integralPrimeNnrealDef_4, aux_decl_156, aux_sym_9833.Cone.aux_sym_127]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem h_step_45899
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨aux_sym_10603, h_step_9721⟩ : ∃ aux_sym_10603 : OnePoint (ZMod p) → Fin 3, ∀ v, aux_sym_10603 v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, AuxNs3134 e ∧
        z v = zmodNnrealDef_14 S n (MeasurableMeasureNs68.nnrealDef_91 n σ lo hi a (aux_sym_10603 v)) (MeasurableMeasureNs68.nnrealDef_228 σ c (aux_sym_10603 v)) E₁ E₂ v ⊞₂ e := by
      intro v aux_sym_6589
      rcases Finset.mem_insert.1 aux_sym_6589 with rfl | h_step_54789
      · rw [h_step_9721, if_pos rfl]
        exact hzi
      · have aux_sym_8036 : v ≠ OnePoint.infty := fun h => h_step_45899 (h ▸ h_step_54789)
        rw [h_step_9721, if_neg aux_sym_8036]
        exact hz v h_step_54789
    have h := MeasurableMeasureNs60.integral_finset_le_of_zmod_lem S hW ha hc hac aux_sym_4153 hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) aux_sym_10603 hp' z hz' s h_step_7629
    rw [Finset.sum_insert h_step_45899] at h
    have hs : ∑ v ∈ N, MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 v) = ∑ _v ∈ N, MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_step_54789 => by rw [h_step_9721, if_neg (fun h : v = OnePoint.infty => h_step_45899 (h ▸ h_step_54789))]
    have h0 : MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c 0 = σ * primeNnrealDef_5 p n a c := rfl
    have h1 : MeasurableMeasureNs68.integralPrimeNnrealDef_2 p n σ lo hi a c (aux_sym_10603 OnePoint.infty) =
        hi * aux_sym_9833.Cone.aux_sym_127 p n c + ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((a m μ : ℝ) - c m μ) * μ ∂measureEnnrealDef p := by
      rw [h_step_9721, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end aux_sym_10207.AuxNs124
