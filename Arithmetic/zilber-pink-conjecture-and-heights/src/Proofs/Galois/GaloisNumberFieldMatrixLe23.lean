module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Matrix.MatrixIdealRingHomDefs
import Proofs.Galois.GaloisNumberFieldAlgHomEq22
import Proofs.Measure.MeasureGaloisNumberField380
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Measure.MeasureGaloisNumberFieldLe405
import Proofs.Galois.GaloisNumberFieldFinrankLt3
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureMatrixDet34
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureMatrixNnreal2
public import Proofs.Galois.GaloisNumberFieldLogLe11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
set_option maxHeartbeats 800000 in
theorem dist_nnreal_le_of_alg_hom_lem_3 (w : AuxNs1686 L) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (aux_sym_5829 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, AuxNs5949 n (b i)) (h_step_876 : 1 ≤ aux_sym_1872)
    (aux_sym_6184 : ∀ i m μ, (b i m μ : ℝ) ≤ aux_sym_1872) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < h_step_47293)
    (aux_sym_9839 : ∀ P ∈ ω.S, h_step_47293 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j), aux_sym_5829) m μ ≤ b (none, aux_sym_5829) m μ ∧
      b (none, aux_sym_5829) (m + 1) μ ≤ b (some (.inr j), aux_sym_5829) m μ) {k : ℕ} (hk : 3 ≤ k)
    (aux_sym_3898 : ∀ m μ, (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≠ 0 → μ ≤ aux_sym_1872 ∧
      2 * μ / k ≤ (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ∧
      (b (none, aux_sym_5829) m μ : ℝ) - b (some (.inr j), aux_sym_5829) m μ ≤ μ)
    (heq : ∀ τ', τ' ≠ aux_sym_5829 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → 𝓞 L) (hV : ∀ α, Loc (V α)) (hω : w.AuxStruct101 ω) (aux_sym_10160 : w.aux_sym_9065 ≤ T)
    (aux_sym_1020 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V)
    (cN : Fin k → ℤ) (hc : Function.Injective cN) (aux_sym_5417 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective (fun v => (cN v : ZMod P)))
    (D : aux_sym_10033.AuxStruct29 w.W.M k) (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.AuxNs1526 (D.z v)) (hD : ∀ v, w.aux_decl_136 (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n τ E V → dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
        (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {h_step_30182 : ℝ} {x : w.W.M.F} (hx₀ : x.aux_sym_181 = 0) (hxA : w.aux_sym_49 x R B e)
    (hx : ω.AuxNs6603 h_step_30182 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n τ E' V →
      dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n (b ∘ Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829)) E') ≤ e)
    (hε : h_step_30182 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (1, 0)).aux_sym_2728) x ≤ 3 * (e₁ + e) + 2 * aux_sym_1872 * T / k + 10 := by
  classical
  have h_step_17220 : PLift ((((k : ℝ) + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) := ⟨hΛ⟩
  clear hΛ
  have aux_sym_6142 : 0 < k := by omega
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.aux_sym_5700 (hfin ⟨0, aux_sym_6142⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_12408 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, aux_sym_6142⟩)
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  have h_step_54586 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    rw [Fintype.card_option]; push_cast; linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (σ₀ ⊕ σ₁))]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have h_step_35103 : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hcard, h_step_54586, hD1]
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := hD1.trans w.card_le_lem_138
  have h_step_24792 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hG : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
      rw [w.finrank_card_eq_lem]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod]
    push_cast
    rw [hG]
    linarith only [hcard]
  set aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => auxDef_653 (((cN v : ℤ)) : 𝓞 L) with h_step_5611
  set aux_sym_3464 : ℕ := Finset.univ.sup D.R with h_step_11261
  have h_step_43233 : ∀ v, D.R v ≤ aux_sym_3464 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => (((cN v : ℤ) : L) : OnePoint L) with hnd
  have h_step_26099 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set aux_sym_3395 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_48021
  have h_step_50983 : ∀ v, aux_sym_3395 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_48021, dif_pos hex]
    rw [h_step_26099 hex.choose_spec]
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := by
    intro v
    simp [h_step_5611, auxDef_653, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := by
    intro v v' h_step_51869
    simp only [h_step_5611]
    rw [aux_lem_3934]
    intro h
    apply h_step_51869
    apply hc
    have h' : ((cN v - cN v' : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by simpa using h
    have := Int.cast_injective h'
    omega
  set Hn : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_step_38948
  have h_step_12313 : 1 ≤ Hn := by omega
  have h_step_23659 : ∀ v, |((cN v : ℤ) : ℝ)| + 1 ≤ Hn := by
    intro v
    have hle : (cN v).natAbs ≤ Finset.univ.sup (fun v => (cN v).natAbs) :=
      Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)
    rw [h_step_38948]
    push_cast
    rw [← Int.cast_abs, ← Nat.cast_natAbs (α := ℝ)]
    have : ((cN v).natAbs : ℝ) ≤ (Finset.univ.sup (fun v => (cN v).natAbs) : ℕ) := by exact_mod_cast hle
    linarith
  have hH : ∀ v i i', NumberField.house ((aux_sym_9587 v i i' : 𝓞 L) : L) ≤ Hn := fun v i i' =>
    (number_field_le_lem_18 (cN v) i i').trans (h_step_23659 v)
  have h_step_526 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_12313
  have hp₁ : NumberField.house (((1 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact h_step_526
  have hp₂ : NumberField.house (((0 : 𝓞 L)) : L) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have hoff : ∀ v, aux_sym_9587 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + aux_sym_9587 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2 ≠ 0 := by
    intro v
    simp [h_step_5611, auxDef_653]
  have h_step_19663 : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [matrixRingHomDef_4, h_step_5611, auxDef_653, hnd, aux_sym_10033.aux_sym_283]
  have h_step_26555 : ∀ v, w.AuxNs1526 (aux_sym_3395 (nd v)) := fun v => by rw [h_step_50983]; exact hfin v
  have h_step_14816 : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_3395 (nd v)) aux_sym_3464 := fun v => by rw [h_step_50983]; exact (D.int v).mono (h_step_43233 v)
  obtain ⟨hFf, h_step_34781, h_step_6425, aux_sym_3986, h_step_10247, h_step_18972, h_step_33927⟩ := dist_log_of_matrix_lem w aux_sym_9587 aux_sym_6395 hap h_step_12313 hH (p := (1, 0))
    isCoprime_one_left hp₁ hp₂ hoff nd h_step_19663 aux_sym_3395 h_step_26555 h_step_14816 OnePoint.infty (by simp [aux_sym_10033.aux_sym_283])
  have h_step_10328 := log_sum_le_of_matrix_lem_5 w aux_sym_9587 aux_sym_6395 hap h_step_12313 hH (p := ((1 : ℤ), (0 : ℤ))) isCoprime_one_left
    (by simpa using hoff) nd h_step_19663 aux_sym_3395 h_step_26555 h_step_14816 OnePoint.infty (by simp [aux_sym_10033.aux_sym_283])
  set F := aux_decl_476 nd aux_sym_3395 aux_sym_3464 OnePoint.infty with h_step_29193
  have h_step_34955 : D.aux_sym_228.aux_sym_347 (1, 0) = F := by
    rw [h_step_29193]
    unfold aux_decl_476
    rw [aux_eq_lem_453 D (Finset.univ.image nd) aux_sym_3395 aux_sym_3464 nd (by simp)
      (fun v => by rw [eq_of_matrix_lem_374 D (algebraMap (𝓞 L) L) (aux_sym_9587 := aux_sym_9587) (fun v => hg v) v]; exact h_step_19663 v)
      (fun v => (h_step_50983 v).symm) h_step_43233]
    rfl
  rw [h_step_34955]
  have h_step_12507 : (aux_sym_3464 : ℝ) ≤ R := by
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ D.R
    have e : (aux_sym_3464 : ℝ) = D.R v := by rw [h_step_11261, aux_sym_6589]
    rw [e]
    exact hR v
  have h_step_47044 : Real.log Hn ≤ T := by
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ (fun v => (cN v).natAbs)
    have e : (Hn : ℝ) = 1 + |(cN v : ℝ)| := by
      rw [h_step_38948, aux_sym_6589]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact aux_sym_5417 v
  set aux_sym_4990 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_step_52683
  have h_step_46660 : PLift (aux_sym_4990 ^ 10 ≤ ω.Λ) := h_step_17220
  have h_step_20010 : (0 : ℝ) ≤ aux_sym_3464 := Nat.cast_nonneg _
  obtain ⟨h_step_12027, aux_sym_8385, hBS, h_step_4423, h_step_7402⟩ : 300 ≤ aux_sym_4990 ∧ (k : ℝ) + T + R + B + 1 ≤ aux_sym_4990 ∧ (k : ℝ) * B ≤ aux_sym_4990 ∧
      (k : ℝ) * aux_sym_3464 ≤ aux_sym_4990 ∧ 2 * R + 1 ≤ aux_sym_4990 := aux_le_lem_10413 (by exact_mod_cast hk) h_step_12408 hB0 hT h_step_12507
  clear_value aux_sym_4990
  clear h_step_52683
  have h_step_49122 : 0 < aux_sym_4990 := lt_of_lt_of_le (by norm_num) h_step_12027
  have hS1 : (1 : ℝ) ≤ aux_sym_4990 := by linarith only [h_step_12027]
  have hTS : T ≤ aux_sym_4990 := by linarith only [aux_sym_8385, aux_sym_6640, h_step_12408, hB0]
  have h_step_33617 : w.aux_sym_9065 ≤ aux_sym_4990 := aux_sym_10160.trans hTS
  have h_step_8621 : (Fintype.card w.D : ℝ) ≤ aux_sym_4990 := h_step_35103.trans hTS
  have h_step_49687 : ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) ≤ k * B := by
    calc ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_50983]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_41758 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_step_526
  obtain ⟨hL, hL2⟩ := log_le_lem_553 h_step_41758 h_step_53081 h_step_49122 h_step_47044 h_step_12507 aux_sym_8385 hB0 h_step_4423 aux_sym_6640 h_step_12408
  have h_step_43670 : ht ((1, 0) : ℤ × ℤ) = 0 := by simp [ht]
  have hsq : ((k : ℝ) * aux_sym_3464) ^ 2 ≤ aux_sym_4990 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_step_53081.le h_step_20010) h_step_4423 2
  have aux_sym_6639 : aux_sym_4990 ≤ aux_sym_4990 ^ 4 := le_self_pow₀ hS1 (by norm_num)
  have hDF : w.aux_decl_136 F ≤ 4 * aux_sym_4990 ^ 4 := by
    have h1 : w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 * (Real.log (2 * Hn * ((k : ℝ) * aux_sym_3464 + 1)) + ht ((1, 0) : ℤ × ℤ)) ≤
        aux_sym_4990 * aux_sym_4990 ^ 2 * (2 * aux_sym_4990) := by
      rw [h_step_43670, add_zero]
      have h_step_46413 : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * aux_sym_3464 + 1)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith only [h_step_526])
          (by linarith only [mul_nonneg h_step_53081.le h_step_20010]))
      have ha : w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 ≤ aux_sym_4990 * aux_sym_4990 ^ 2 :=
        mul_le_mul h_step_33617 hsq (sq_nonneg _) h_step_49122.le
      exact mul_le_mul ha hL2 h_step_46413 (by positivity)
    have e : aux_sym_4990 * aux_sym_4990 ^ 2 * (2 * aux_sym_4990) = 2 * aux_sym_4990 ^ 4 := by ring
    have h4 : 0 ≤ aux_sym_4990 ^ 4 := by positivity
    have hF' := h_step_10328
    linarith only [hF', h_step_49687, hBS, h1, e, aux_sym_6639, h4]
  have h_step_11741 : aux_sym_127 (w.W.M.Sub Unit) = 1 := by
    rw [aux_sym_3844.aux_sym_10508]
    exact w.W.mass
  have h_step_10805 : |F.aux_sym_181| ≤ k * aux_sym_3464 := (h_step_34781.aux_sym_9458 h_step_11741).2
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_27920 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_11321 : w.IsRat (κ • F.aux_sym_2728) (2 * aux_sym_3464) (4 * aux_sym_4990 ^ 4) := by
    have h := (Ext.IsRat.aux_sym_2728 hFf h_step_34781).smul κ
    refine h.mono ?_ ?_
    · rw [h_step_27920, inv_mul_le_iff₀ h_step_53081]
      linarith only [h_step_10805]
    · rw [h_step_27920]
      have h_step_46632 : 0 ≤ w.aux_decl_136 F := w.aux_sym_5700 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ aux_sym_6640) h_step_46632
      linarith only [this, hDF]
  have h_step_37451 : w.aux_sym_49 (κ • F.aux_sym_2728) (2 * aux_sym_3464) (4 * aux_sym_4990 ^ 4) 0 := ⟨_, h_step_11321, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * aux_sym_4990) with hK
  have h_step_30515 : 0 < K := by positivity
  have h_step_40862 := w.card_lt_of_finset_sum_lem_2 hω aux_sym_3986 h_step_10247 h_step_18972 h_step_30515
  have aux_sym_1068 : ω.AuxNs6603 (1 / 8) fun P => ∀ hP : P ∈ w.aux_sym_5458, aux_sym_3986 (w.auxDef_7721 P hP) < K := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) h_step_40862 ?_ (fun P _ h => h)
    refine aux_le_lem_9454 h_step_12027 h_step_46660.down ?_
    have hs0 : 0 ≤ ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) := Finset.sum_nonneg fun v _ => w.aux_sym_5700 (h_step_26555 v)
    have h_step_17229 : 0 ≤ w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 * Real.log (2 * Hn * k * aux_sym_3464) := by
      rcases Nat.eq_zero_or_pos aux_sym_3464 with h0 | hpos
      · rw [h0]; simp
      · have h_step_35570 : (1 : ℝ) ≤ aux_sym_3464 := by exact_mod_cast hpos
        refine mul_nonneg (mul_nonneg (by       linarith only [h_step_18879]) (sq_nonneg _)) (Real.log_nonneg ?_)
        exact one_le_mul_of_one_le_of_one_le    (one_le_mul_of_one_le_of_one_le
          (by linarith only [h_step_526]) aux_sym_6640) h_step_35570
    have hX : 2 * (k : ℝ) * aux_sym_3464 * (∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) + w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 *
        Real.log (2 * Hn * k * aux_sym_3464)) ≤ 2 * aux_sym_4990 * (aux_sym_4990 + aux_sym_4990 ^ 4) :=
      aux_le_lem_497 h_step_33617 hsq h_step_49122 h_step_18879 hL h_step_49687 hBS h_step_4423 hs0 h_step_17229
    have h_step_19110 : aux_sym_4990 ^ 3 ≤ aux_sym_4990 ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_step_54353 : 0 ≤ 2 * (k : ℝ) * aux_sym_3464 * (∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) + w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 *
        Real.log (2 * Hn * k * aux_sym_3464)) := by
      have := h_step_18972 ∅
      rw [Finset.sum_empty] at this
      exact this
    calc (Fintype.card w.D : ℝ) * (2 * (k : ℝ) * aux_sym_3464 * (∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) + w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 *
          Real.log (2 * Hn * k * aux_sym_3464))) ≤ aux_sym_4990 * (2 * aux_sym_4990 * (aux_sym_4990 + aux_sym_4990 ^ 4)) :=
          mul_le_mul h_step_8621 hX h_step_54353 h_step_49122.le
      _ = 2 * aux_sym_4990 ^ 3 + 2 * aux_sym_4990 ^ 6 := by ring
      _ ≤ 20000 * aux_sym_4990 ^ 6 := by linarith only [h_step_19110, pow_nonneg h_step_49122.le 6]
  have h_step_20061 := AuxNs26.mem_of_finset_lem_74 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V →
      dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
        (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => aux_sym_9320 v)
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) hx h_step_20061) aux_sym_10702) aux_sym_1068
  have h_step_23599 : ω.AuxNs6603 (h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.aux_sym_27 P x) (w.aux_sym_27 P (κ • F.aux_sym_2728)) ≤ e₁ + e + 2 * aux_sym_1872 * T / k + 1 := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) aux_sym_3246 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_32744⟩, h_step_48520⟩, h_step_44034⟩
    have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
    have h7 := ω.aux_sym_9979 P hP
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    have h_step_10331 : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun i m μ h =>
      ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (aux_sym_9839 P hP)⟩
    have h_step_32567 : ∀ v, dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
        (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
      fun v => h_step_32744 v (Finset.mem_univ v) E hE
    have h_step_45598 : dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n (b ∘ Equiv.swap (none, aux_sym_5829) (some (.inr j), aux_sym_5829)) E) ≤ e :=
      hxP E hE
    have h_step_50981 : AuxNs2909 fun o i => E i o := by convert hE.1
    have hpr := GaloisNumberFieldNs17.dist_nnreal_le_of_alg_hom_lem w P h_step_32314 h7 hT (hn P hP) j aux_sym_5829 h_step_24792 b hb h_step_876 aux_sym_6184
      h_step_10331 hint hk aux_sym_3898 E h_step_50981 cN h_step_48520 D.z h_step_32567 x h_step_45598
    have h_step_24616 : ∀ a : ℤ, w.ι P h_step_32314 (a : 𝓞 L) = (a : aux_sym_7243 P) := fun a => map_intCast _ a
    have h_step_36340 : Function.Injective fun v => ((cN v : ℤ) : aux_sym_7243 P) := by
      intro a a' h
      apply h_step_48520
      apply (algebraMap (ZMod P) (aux_sym_7243 P)).injective
      simpa [map_intCast] using h
    set aux_sym_3183 : Fin k → OnePoint (aux_sym_7243 P) := fun v => (((cN v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with h_step_320
    have h_step_50561 : Function.Injective aux_sym_3183 := fun a a' h => h_step_36340 (OnePoint.coe_injective h)
    set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, (((cN v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = s then w.aux_sym_27 P (D.z h.choose) else 0
      with h_step_34876
    have h_step_34760 : ∀ v, z' (aux_sym_3183 v) = w.aux_sym_27 P (D.z v) := by
      intro v
      have hex : ∃ v', (((cN v' : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = aux_sym_3183 v := ⟨v, rfl⟩
      simp only [h_step_34876, dif_pos hex]
      rw [h_step_50561 hex.choose_spec]
    have hz' : ∀ v, z' (aux_sym_3183 v) = w.auxDef_6224 (w.auxDef_7721 P h_step_32314) (aux_sym_3395 (nd v)) := by
      intro v
      rw [h_step_34760, h_step_50983, w.aux_sym_4429 h_step_32314]
    have h_step_8187 : Pairwise fun v v' => (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0) ≠ 0 := by
      intro v v' h_step_51869
      show w.ι P h_step_32314 (aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0) ≠ 0
      simp only [h_step_5611]
      rw [aux_lem_3934, h_step_24616]
      intro h
      apply h_step_51869
      apply h_step_36340
      have h2 : ((cN v : ℤ) : aux_sym_7243 P) - ((cN v' : ℤ) : aux_sym_7243 P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h2
    have h_step_21208 : ∀ v, (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 +
        aux_sym_9587 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0 := by
      intro v
      show w.ι P h_step_32314 (aux_sym_9587 v 0 0 * ((1, 0) : 𝓞 L × 𝓞 L).1 + aux_sym_9587 v 0 1 * ((1, 0) : 𝓞 L × 𝓞 L).2) ≠ 0
      simp [h_step_5611, auxDef_653]
    have h_step_25176 : ∀ v, matrixRingHomDef_4 (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_3183 v)) = 0 := by
      intro v
      have e0 : aux_sym_9587 v 0 0 = 1 := by simp [h_step_5611, auxDef_653]
      have e1 : aux_sym_9587 v 0 1 = -((cN v : ℤ) : 𝓞 L) := by simp [h_step_5611, auxDef_653]
      show w.ι P h_step_32314 (aux_sym_9587 v 0 0) * ((cN v : ℤ) : aux_sym_7243 P) + w.ι P h_step_32314 (aux_sym_9587 v 0 1) * 1 = 0
      rw [e0, e1, map_one, map_neg, h_step_24616]
      ring
    have h_step_16118 : dist (w.auxDef_6224 (w.auxDef_7721 P h_step_32314) F) (aux_decl_476 aux_sym_3183 z' aux_sym_3464 OnePoint.infty) ^ 2 ≤
        4 * k * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) :=
      h_step_33927 (w.auxDef_7721 P h_step_32314) h_step_8187 h_step_21208 aux_sym_3183 h_step_25176 z' hz' OnePoint.infty
        (by show (aux_sym_10033.aux_sym_283 (OnePoint.infty : OnePoint (aux_sym_7243 P))).1 * w.ι P h_step_32314 0 =
          (aux_sym_10033.aux_sym_283 (OnePoint.infty : OnePoint (aux_sym_7243 P))).2 * w.ι P h_step_32314 1; simp [aux_sym_10033.aux_sym_283])
    have hint' : ∀ s ∈ Finset.univ.image aux_sym_3183, aux_sym_10033.AuxNs2652 (z' s) aux_sym_3464 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [h_step_34760]
      exact w.aux_lem_27502 h_step_32314 ((D.int v).mono (h_step_43233 v))
    have hfz : aux_decl_476 aux_sym_3183 z' aux_sym_3464 OnePoint.infty = aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) z' OnePoint.infty := by
      unfold aux_decl_476
      rw [← aux_eq_lem_4451 (P : ℕ) _ z' _ hint']
    have aux_sym_1538 : dist (w.aux_sym_27 P F) (aux_sym_10283 (P : ℕ) (Finset.univ.image aux_sym_3183) z' OnePoint.infty) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_step_4423 (h_step_44034 h_step_32314).le (h_step_10247 (w.auxDef_7721 P h_step_32314)) h_step_49122.le
        have e : aux_sym_4990 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) = 4 * ((k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314)) := by ring
        linarith only [h1, e, e2]
      have h_step_47959 := aux_le_lem_8608 h_step_16118 h4 dist_nonneg
      rw [w.aux_sym_4429 h_step_32314, ← hfz]
      exact h_step_47959
    have h_step_36147 : dist (w.aux_sym_27 P F) (w.aux_sym_27 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add aux_sym_1538 hpr)
    have h_step_32948 : aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := by simpa using aux_eq_lem_7075 (ρ := Unit) (w.A.res P).mass
    have h_step_3072 : ((k : ℝ≥0) • x).aux_sym_2728 = (k : ℝ≥0) • x := by
      unfold aux_sym_6440.aux_sym_2728
      rw [aux_sym_6440.aux_sym_1080, hx₀, mul_zero, neg_zero, aux_sym_6440.aux_eq_lem_6083]
    have hc1 : dist (w.aux_sym_27 P ((k : ℝ≥0) • x)) (w.aux_sym_27 P F).aux_sym_2728 ≤ 1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e) := by
      rw [← h_step_3072, w.aux_eq_lem_16332]
      exact (aux_sym_6440.dist_le_lem_184 h_step_32948 _ _).trans (by rw [dist_comm]; exact h_step_36147)
    have hxk : w.aux_sym_27 P x = κ • w.aux_sym_27 P ((k : ℝ≥0) • x) := by
      rw [w.aux_sym_925, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast aux_sym_6142.ne'), one_smul]
    rw [w.aux_sym_925, w.aux_eq_lem_16332, hxk, aux_sym_10020.dist_eq_of_nnreal_lem, h_step_27920]
    have h_step_35470 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_6640
    calc (k : ℝ)⁻¹ * dist (w.aux_sym_27 P ((k : ℝ≥0) • x)) (w.aux_sym_27 P F).aux_sym_2728
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * aux_sym_1872 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * aux_sym_1872 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * aux_sym_1872 * T / k + 1 := by linarith only [h_step_35470]
  have h_step_18737 : 0 ≤ h_step_30182 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) aux_sym_10702
  have h_step_20276 : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
  have h_step_53579 : (k : ℝ) * ε + ε ≤ 1 / 2 := by linarith only [hε, h_step_18737, h_step_20276]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_53579, hε0, h_step_53081]
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists (ω := ω) (aux_sym_9320 ⟨0, aux_sym_6142⟩) hlt
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hSK : aux_sym_4990 * K = 1 / 8 := by rw [hK]; field_simp
  have h_step_12026 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_22294 : (Fintype.card w.D : ℝ) * (B + 4 * aux_sym_4990 ^ 4 + w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 :=
    aux_le_lem_7834 hK h_step_12027 h_step_46660.down h_step_33617 aux_sym_8385 aux_sym_6640 h_step_12408 aux_sym_4786 hS1 aux_sym_6639 h_step_12026 h_step_8621 h_step_49122
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 4 * aux_sym_4990 ^ 4 + w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_step_22294, hε, h_step_20276]
  have h_step_18966 := w.dist_sqrt_le_lem_4 (S := aux_sym_4990) (K := K) (δ := 1 / 4) hxA h_step_37451 (by norm_num)
    (by linarith only [h_step_7402, h_step_12408]) (by linarith only [h_step_7402, h_step_12507, h_step_12408]) h_step_30515 ω hω h_step_23599 hε'
  have h_step_50534 : Real.sqrt (8 * aux_sym_4990 * K) = 1 := by
    have e : 8 * aux_sym_4990 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_step_50534] at h_step_18966
  rw [dist_comm]
  linarith only [h_step_18966, he₁, he0]

end aux_sym_9833.Field.AuxNs305
