module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Matrix.MatrixIdealRingHomDefs
import Proofs.Galois.GaloisNumberFieldAlgHomLe73
import Proofs.Measure.MeasureGaloisNumberField303
public import Proofs.Measure.MeasureGaloisNumberField380
import Proofs.Galois.GaloisNumberFieldRingHomLe5
import Proofs.Galois.GaloisNumberFieldFinrankLt3
import Proofs.Measure.MeasureGaloisNumberFieldEq146
import Proofs.Measure.MeasureGaloisNumberFieldLe405
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Measure.MeasureIntegrableGaloisEq2
import Proofs.Galois.GaloisNumberFieldAlgHomLe63
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureZmodPrime164
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Prime.PrimeLogNnrealEq2
import Proofs.Measure.MeasureMatrixNnreal2
import Proofs.Measure.MeasureMatrixDet34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_nnreal_le_of_number_field_lem_2 (w : AuxNs1686 L) {ω : AuxNs26} {n : ℕ} {T aux_sym_1872 h_step_47293 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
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
    (u : 𝓞 L) (hu : ∀ v, aux_sym_5829 • u ≠ ((cN v : ℤ) : 𝓞 L)) (h_step_12595 : Real.log (1 + NumberField.house (u : L)) ≤ T)
    (aux_sym_10702 : ω.AuxNs6603 ε fun P => Function.Injective (fun v => (cN v : ZMod P)) ∧
      ∀ v, w.aux_sym_3555 P 1 (aux_sym_5829 • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)))
    (D : aux_sym_10033.AuxStruct29 w.W.M k) (hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.AuxNs1526 (D.z v)) (hD : ∀ v, w.aux_decl_136 (D.z v) ≤ B)
    (aux_sym_9320 : ∀ v, ω.AuxNs6603 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n τ E V → dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b
        (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : aux_sym_1797 → 𝓞 L} {τ₀ τ' h_step_30182 : ℝ} (h_step_47763 : Loc V₀)
    (h_step_2013 : aux_sym_297 (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.W.M.F} (hx₀ : x.aux_sym_181 = 0) (hxA : w.aux_sym_49 x R B e)
    (hx : ω.AuxNs6603 h_step_30182 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      w.algHomZmodDef_5 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) →
      dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n b E') ≤ e)
    (hε : h_step_30182 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (h_step_13612 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 (((aux_sym_5829 • u : 𝓞 L) : L), 1)).aux_sym_2728) x ≤ 3 * (e₁ + e) + 2 * aux_sym_1872 * T / k + 10 := by
  classical
  have aux_sym_6142 : 0 < k := by omega
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.aux_sym_5700 (hfin ⟨0, aux_sym_6142⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_12408 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, aux_sym_6142⟩)
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  set a : 𝓞 L := aux_sym_5829 • u with ha
  set aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L) := fun v => auxDef_653 ((cN v : ℤ) : 𝓞 L) with h_step_5611
  have h_step_1308 : ∀ v, aux_sym_9587 v 0 0 = 1 ∧ aux_sym_9587 v 0 1 = -((cN v : ℤ) : 𝓞 L) ∧ aux_sym_9587 v 1 0 = 0 ∧ aux_sym_9587 v 1 1 = 1 :=
    fun v => AuxNs2826.aux_eq_zero_lem_676 (cN v)
  set aux_sym_3464 : ℕ := Finset.univ.sup D.R with h_step_11261
  have h_step_43233 : ∀ v, D.R v ≤ aux_sym_3464 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint L := fun v => ((((cN v : ℤ) : 𝓞 L) : L) : OnePoint L) with hnd
  have h_step_29086 : Function.Injective fun v => (((cN v : ℤ) : 𝓞 L) : L) := by
    intro v v' h
    apply hc
    have h' : ((cN v : ℤ) : L) = ((cN v' : ℤ) : L) := by simpa using h
    exact_mod_cast h'
  have h_step_26099 : Function.Injective nd := fun v v' h => h_step_29086 (OnePoint.coe_injective h)
  set aux_sym_3395 : OnePoint L → w.W.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_48021
  have h_step_50983 : ∀ v, aux_sym_3395 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_48021, dif_pos hex]
    rw [h_step_26099 hex.choose_spec]
  have h_step_34955 : D.aux_sym_228.aux_sym_347 (((a : 𝓞 L) : L), 1) = aux_decl_476 nd aux_sym_3395 aux_sym_3464 (((a : 𝓞 L) : L) : OnePoint L) := by
    unfold aux_decl_476
    rw [aux_eq_lem_453 D (Finset.univ.image nd) aux_sym_3395 aux_sym_3464 nd (by simp) (fun v => by
      simp [aux_sym_10033.AuxStruct29.aux_sym_378, hg, toF, auxDef_653, hnd, aux_sym_10033.aux_sym_283]) (fun v => (h_step_50983 v).symm) h_step_43233]
    rfl
  have aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1 := by
    intro v
    rw [Matrix.det_fin_two, (h_step_1308 v).1, (h_step_1308 v).2.1, (h_step_1308 v).2.2.1, (h_step_1308 v).2.2.2]
    ring
  have hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0 := by
    intro v v' h_step_51869 h
    rw [(h_step_1308 v).1, (h_step_1308 v').2.1, (h_step_1308 v).2.1, (h_step_1308 v').1] at h
    apply h_step_51869
    apply h_step_29086
    have h2 : ((cN v : ℤ) : 𝓞 L) = ((cN v' : ℤ) : 𝓞 L) := by linear_combination h
    simp only [h2]
  set Hc : ℕ := Finset.univ.sup (fun v => (cN v).natAbs) + 1 with h_step_3871
  set aux_sym_8618 : ℕ := ⌈NumberField.house ((a : 𝓞 L) : L)⌉₊ + 1 with h_step_43642
  set Hn : ℕ := Hc * aux_sym_8618 with h_step_23947
  have h_step_25792 : 1 ≤ Hc := by omega
  have h_step_28497 : 1 ≤ aux_sym_8618 := by omega
  have h_step_12313 : 1 ≤ Hn := one_le_mul h_step_25792 h_step_28497
  have h_step_10471 : (Hc : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_right Hc h_step_28497
  have h_step_39280 : (aux_sym_8618 : ℝ) ≤ Hn := by exact_mod_cast Nat.le_mul_of_pos_left aux_sym_8618 h_step_25792
  have hH : ∀ v i l, NumberField.house ((aux_sym_9587 v i l : 𝓞 L) : L) ≤ Hn := by
    intro v i l
    obtain ⟨x, hx, hxc⟩ := AuxNs2826.aux_le_lem_8025 (L := L) (cN v) i l
    change NumberField.house ((auxDef_653 ((cN v : ℤ) : 𝓞 L) i l : 𝓞 L) : L) ≤ Hn
    rw [hx, AuxNs2826.number_field_eq_lem_5]
    have h1 : x.natAbs ≤ Hc := hxc.trans (by
      rw [h_step_3871]
      exact Nat.add_le_add_right (Finset.le_sup (f := fun v => (cN v).natAbs) (Finset.mem_univ v)) 1)
    exact le_trans (by exact_mod_cast h1) h_step_10471
  have h_step_6969 : 0 ≤ NumberField.house ((a : 𝓞 L) : L) := NumberField.house_nonneg _
  have hp₁ : NumberField.house ((a : 𝓞 L) : L) ≤ Hn := by
    refine le_trans ?_ h_step_39280
    rw [h_step_43642]
    push_cast
    linarith [Nat.le_ceil (NumberField.house ((a : 𝓞 L) : L))]
  have hp₂ : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast h_step_12313
  have hoff : ∀ v, aux_sym_9587 v 0 0 * a + aux_sym_9587 v 0 1 * 1 ≠ 0 := by
    intro v h
    rw [(h_step_1308 v).1, (h_step_1308 v).2.1] at h
    exact hu v (by linear_combination h)
  have h_step_19663 : ∀ v, matrixRingHomDef_4 (algebraMap (𝓞 L) L) (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [matrixRingHomDef_4, (h_step_1308 v).1, (h_step_1308 v).2.1, hnd, aux_sym_10033.aux_sym_283]
  have h_step_26555 : ∀ v, w.AuxNs1526 (aux_sym_3395 (nd v)) := fun v => by rw [h_step_50983]; exact hfin v
  have h_step_14816 : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_3395 (nd v)) aux_sym_3464 := fun v => by rw [h_step_50983]; exact (D.int v).mono (h_step_43233 v)
  obtain ⟨hFf, h_step_34781, h_step_6425, aux_sym_3986, h_step_10247, h_step_18972, h_step_33927⟩ := dist_log_of_matrix_lem w aux_sym_9587 aux_sym_6395 hap h_step_12313 hH (p := (a, 1))
    isCoprime_one_right hp₁ hp₂ hoff nd h_step_19663 aux_sym_3395 h_step_26555 h_step_14816 (((a : 𝓞 L) : L) : OnePoint L) (by simp [aux_sym_10033.aux_sym_283])
  have h_step_10328 := number_field_log_le_of_matrix_lem w aux_sym_9587 aux_sym_6395 hap h_step_12313 hH a (fun v => by simpa using hoff v) nd h_step_19663 aux_sym_3395 h_step_26555
    h_step_14816 (((a : 𝓞 L) : L) : OnePoint L) (by simp [aux_sym_10033.aux_sym_283])
  set F := aux_decl_476 nd aux_sym_3395 aux_sym_3464 (((a : 𝓞 L) : L) : OnePoint L) with h_step_29193
  rw [h_step_34955]
  have h_step_12507 : (aux_sym_3464 : ℝ) ≤ R := by
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ D.R
    have e : (aux_sym_3464 : ℝ) = D.R v := by rw [h_step_11261, aux_sym_6589]
    rw [e]
    exact hR v
  have h_step_36800 : Real.log Hc ≤ T := AuxNs2826.log_finset_le_lem_2 aux_sym_6142 cN aux_sym_5417
  have h_step_21538 : NumberField.house ((a : 𝓞 L) : L) = NumberField.house (u : L) := AuxNs615.number_field_eq_of_alg_hom_lem_4 aux_sym_5829 u
  have h_step_8638 : Real.log aux_sym_8618 ≤ T + 1 := AuxNs2826.log_le_lem_768 h_step_6969 (by rw [h_step_21538]; exact h_step_12595)
  have h_step_30118 : (0 : ℝ) < Hc := by exact_mod_cast h_step_25792
  have h_step_6702 : (0 : ℝ) < aux_sym_8618 := by exact_mod_cast h_step_28497
  have h_step_47044 : Real.log Hn ≤ 2 * T + 1 := by
    have e : (Hn : ℝ) = Hc * aux_sym_8618 := by rw [h_step_23947]; push_cast; ring
    rw [e, Real.log_mul h_step_30118.ne' h_step_6702.ne']
    linarith only [h_step_36800, h_step_8638]
  have h_step_526 : (1 : ℝ) ≤ Hn := by exact_mod_cast h_step_12313
  have h_step_41758 : (0 : ℝ) < Hn := by linarith only [h_step_526]
  obtain ⟨aux_sym_4990, h_step_52683⟩ : ∃ aux_sym_4990 : ℝ, aux_sym_4990 = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  have h_step_46660 : aux_sym_4990 ^ 10 ≤ ω.Λ := by rw [h_step_52683]; exact hΛ
  have h_step_15137 : (aux_sym_3464 : ℝ) = 0 ∨ 1 ≤ (aux_sym_3464 : ℝ) := by
    rcases Nat.eq_zero_or_pos aux_sym_3464 with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have h_step_45595 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
  have h_step_12026 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  obtain ⟨h_step_12027, h_step_39877, h_step_42501, h_step_28690, h_step_33617, hRS, h_step_8621, hL, h_step_26248, hL2, h_step_42570⟩ :=
    AuxNs2826.aux_decl_373 (by exact_mod_cast hk) h_step_15137 h_step_12507 hB0 hT aux_sym_10160 h_step_12026 h_step_45595 hcard h_step_526 h_step_47044 h_step_6969 hp₁ h_step_52683
  have h_step_49122 : 0 < aux_sym_4990 := by linarith only [h_step_12027]
  have h_step_49687 : ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) ≤ k * B := by
    calc ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_50983]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_20010 : (0 : ℝ) ≤ aux_sym_3464 := Nat.cast_nonneg _
  have h_step_16945 : (0 : ℝ) ≤ k * aux_sym_3464 := mul_nonneg h_step_53081.le h_step_20010
  have aux_sym_2784 : aux_sym_4990 ≤ aux_sym_4990 ^ 4 := le_self_pow₀ (by linarith only [h_step_12027]) (by norm_num)
  have hDF : w.aux_decl_136 F ≤ 2 * aux_sym_4990 ^ 4 := by
    have h := AuxNs2826.aux_le_lem_8443 h_step_33617 h_step_16945 h_step_39877 h_step_42570 hL2
    linarith only [h_step_10328, h_step_49687, h, h_step_42501, aux_sym_2784]
  have hm : aux_sym_127 (w.W.M.Sub Unit) = 1 := MeasureIntegrableNs25.aux_sym_1852 _
  have h_step_10805 : |F.aux_sym_181| ≤ k * aux_sym_3464 := (h_step_34781.aux_sym_9458 hm).2
  have h_step_31828 : 0 ≤ w.aux_decl_136 F := w.aux_sym_5700 hFf
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_step_27920 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_9480 : (κ : ℝ) ≤ 1 := by rw [h_step_27920]; exact inv_le_one_of_one_le₀ aux_sym_6640
  have h_step_11321 : w.IsRat (κ • F.aux_sym_2728) (2 * aux_sym_3464) (2 * aux_sym_4990 ^ 4) := by
    refine ((Ext.IsRat.aux_sym_2728 hFf h_step_34781).smul κ).mono ?_ ?_
    · rw [h_step_27920, inv_mul_le_iff₀ h_step_53081]
      linarith only [h_step_10805]
    · have := mul_le_mul_of_nonneg_right h_step_9480 h_step_31828
      linarith only [this, hDF]
  have h_step_37451 : w.aux_sym_49 (κ • F.aux_sym_2728) (2 * aux_sym_3464) (2 * aux_sym_4990 ^ 4) 0 := ⟨_, h_step_11321, (dist_self _).le⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (8 * aux_sym_4990) := ⟨_, rfl⟩
  have h_step_30515 : 0 < K := by rw [hK]; positivity
  have hSK : aux_sym_4990 * K = 1 / 8 := by rw [hK]; field_simp
  obtain ⟨aux_sym_9057, h_step_16121⟩ : ∃ aux_sym_9057 : ℝ, aux_sym_9057 = 2 * aux_sym_4990 * (aux_sym_4990 + aux_sym_4990 ^ 4) := ⟨_, rfl⟩
  have h_step_39028 : ∀ T' : Finset (aux_sym_360 L), ∑ q ∈ T', aux_sym_3986 q * w.logCardDef_9 q ≤ aux_sym_9057 := by
    intro T'
    refine (h_step_18972 T').trans ?_
    have h1 := AuxNs2826.aux_le_lem_8443 h_step_33617 h_step_16945 h_step_39877 h_step_26248 hL
    have h2 : ∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) + w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 * Real.log (2 * Hn * k * aux_sym_3464) ≤
        aux_sym_4990 + aux_sym_4990 ^ 4 := by linarith only [h1, h_step_49687, h_step_42501]
    have h3 : 2 * (k : ℝ) * aux_sym_3464 ≤ 2 * aux_sym_4990 := by linarith only [h_step_39877]
    rw [h_step_16121]
    calc 2 * (k : ℝ) * aux_sym_3464 * (∑ v, w.aux_decl_136 (aux_sym_3395 (nd v)) + w.aux_sym_9065 * ((k : ℝ) * aux_sym_3464) ^ 2 * Real.log (2 * Hn * k * aux_sym_3464))
        ≤ 2 * (k : ℝ) * aux_sym_3464 * (aux_sym_4990 + aux_sym_4990 ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * aux_sym_4990 * (aux_sym_4990 + aux_sym_4990 ^ 4) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_step_12023 : ∀ i : ℕ, i ≤ 6 → aux_sym_4990 ^ i ≤ aux_sym_4990 ^ 6 := fun i hi => pow_le_pow_right₀ (by linarith only [h_step_12027]) hi
  have h_step_40862 := w.card_lt_of_finset_sum_lem_2 hω aux_sym_3986 h_step_10247 h_step_39028 h_step_30515
  have aux_sym_1068 : ω.AuxNs6603 (1 / 8) fun P => ∀ hP : P ∈ w.aux_sym_5458, aux_sym_3986 (w.auxDef_7721 P hP) < K := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) h_step_40862 ?_ (fun P _ h => h)
    rw [hK]
    refine AuxNs2826.aux_le_lem_8075 h_step_12027 h_step_46660 ?_
    have h1 : (Fintype.card w.D : ℝ) * aux_sym_9057 ≤ aux_sym_4990 * aux_sym_9057 := mul_le_mul_of_nonneg_right h_step_8621 (by rw [h_step_16121]; positivity)
    have e : aux_sym_4990 * (2 * aux_sym_4990 * (aux_sym_4990 + aux_sym_4990 ^ 4)) = 2 * aux_sym_4990 ^ 3 + 2 * aux_sym_4990 ^ 6 := by ring
    rw [h_step_16121] at h1 ⊢
    linarith only [h1, e, h_step_12023 3 (by norm_num), pow_nonneg h_step_49122.le 6]
  have h_step_20061 := AuxNs26.mem_of_finset_lem_74 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.algHomZmodDef_5 P n τ E V →
      dist (w.aux_sym_27 P (D.z v)) (w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829)
        (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) (fun v _ => aux_sym_9320 v)
  have aux_sym_3246 := AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := ω) hx h_step_20061) aux_sym_10702) aux_sym_1068
  have h_step_34792 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    have hg : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      first
        | exact IsGalois.card_aut_eq_finrank ℚ L
        | (rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L)
    rw [Fintype.card_prod, hg, ← w.finrank_card_eq_lem]
    push_cast
    linarith only [hcard]
  have h_step_23599 : ω.AuxNs6603 (h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.aux_sym_27 P x) (w.aux_sym_27 P (κ • F.aux_sym_2728)) ≤ e₁ + e + 2 * aux_sym_1872 * T / k + 1 := by
    refine AuxNs26.AuxNs6603.mono (ω := ω) aux_sym_3246 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_32744⟩, h_step_48520⟩, h_step_44034⟩
    have h_step_32314 : P ∈ w.aux_sym_5458 := hω hP
    have h7 := ω.aux_sym_9979 P hP
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    obtain ⟨E', h_step_39619, h_step_22624⟩ := AuxNs2826.alg_hom_zmod_exists_of_nnreal_lem_2 w P h_step_32314 h7 j aux_sym_5829 b hb heq V E hE u h_step_2013 hτ' hτ
    obtain ⟨s, hsn, hsK⟩ := AuxNs2826.aux_lem_655 w h_step_32314 n a
    have h_step_36340 : Function.Injective fun v => ((cN v : ℤ) : aux_sym_7243 P) := by
      intro v v' h
      apply h_step_48520.1
      apply (algebraMap (ZMod P) (aux_sym_7243 P)).injective
      simpa [map_intCast] using h
    set aux_sym_3183 : Fin k → OnePoint (aux_sym_7243 P) := fun v => (((cN v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) with h_step_320
    have h_step_50561 : Function.Injective aux_sym_3183 := fun v v' h => h_step_36340 (OnePoint.coe_injective h)
    set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F :=
      fun t => if h : ∃ v, aux_sym_3183 v = t then w.aux_sym_27 P (D.z h.choose) else 0 with h_step_34876
    have h_step_27525 : ∀ v, z' (aux_sym_3183 v) = w.aux_sym_27 P (D.z v) := by
      intro v
      have hex : ∃ v', aux_sym_3183 v' = aux_sym_3183 v := ⟨v, rfl⟩
      simp only [h_step_34876, dif_pos hex]
      rw [h_step_50561 hex.choose_spec]
    have hz' : ∀ v, z' (aux_sym_3183 v) = w.auxDef_6224 (w.auxDef_7721 P h_step_32314) (aux_sym_3395 (nd v)) := by
      intro v
      rw [h_step_27525, h_step_50983, w.aux_sym_4429 h_step_32314]
    have h_step_8187 : Pairwise fun v v' => (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0) ≠ 0 := by
      intro v v' h_step_51869 h
      have e : aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 = ((cN v - cN v' : ℤ) : 𝓞 L) := by
        rw [(h_step_1308 v).1, (h_step_1308 v').2.1, (h_step_1308 v).2.1, (h_step_1308 v').1]
        push_cast
        ring
      rw [e, map_intCast] at h
      apply h_step_51869
      apply h_step_36340
      have h' : ((cN v : ℤ) : aux_sym_7243 P) - ((cN v' : ℤ) : aux_sym_7243 P) = 0 := by exact_mod_cast h
      exact sub_eq_zero.1 h'
    have h_step_21208 : ∀ v, (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v 0 0 * (a, (1 : 𝓞 L)).1 + aux_sym_9587 v 0 1 * (a, (1 : 𝓞 L)).2) ≠ 0 := by
      intro v h
      have e : aux_sym_9587 v 0 0 * (a, (1 : 𝓞 L)).1 + aux_sym_9587 v 0 1 * (a, (1 : 𝓞 L)).2 = a - ((cN v : ℤ) : 𝓞 L) := by
        rw [(h_step_1308 v).1, (h_step_1308 v).2.1]
        ring
      rw [e] at h
      have h0 : w.aux_sym_3555 P 1 (a - ((cN v : ℤ) : 𝓞 L)) = 0 := (w.aux_iff_lem_32 h_step_32314 _).1 h
      rw [map_sub, w.zmod_eq_lem_22 h_step_32314] at h0
      exact h_step_48520.2 v (sub_eq_zero.1 h0)
    have h_step_25176 : ∀ v, matrixRingHomDef_4 (w.auxDef_7721 P h_step_32314).1.ι (aux_sym_9587 v) (aux_sym_10033.aux_sym_283 (aux_sym_3183 v)) = 0 := by
      intro v
      exact AuxNs2826.eq_zero_of_ring_hom_lem_2 _ (cN v)
    have hs' : (aux_sym_10033.aux_sym_283 ((((s : ℤ) : aux_sym_7243 P)) : OnePoint (aux_sym_7243 P))).1 * w.ι P h_step_32314 (a, (1 : 𝓞 L)).2 =
        (aux_sym_10033.aux_sym_283 ((((s : ℤ) : aux_sym_7243 P)) : OnePoint (aux_sym_7243 P))).2 * w.ι P h_step_32314 (a, (1 : 𝓞 L)).1 := by
      change ((s : ℤ) : aux_sym_7243 P) * w.ι P h_step_32314 1 = 1 * w.ι P h_step_32314 a
      rw [map_one, mul_one, one_mul]
      exact hsK
    have h_step_20283 := h_step_33927 (w.auxDef_7721 P h_step_32314) h_step_8187 h_step_21208 aux_sym_3183 h_step_25176 z' hz' _ hs'
    have hint' : ∀ t ∈ Finset.univ.image aux_sym_3183, aux_sym_10033.AuxNs2652 (z' t) aux_sym_3464 := by
      intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h_step_27525]
      exact w.aux_lem_27502 h_step_32314 ((D.int v).mono (h_step_43233 v))
    have hfz : aux_decl_476 aux_sym_3183 z' aux_sym_3464 ((((s : ℤ) : aux_sym_7243 P)) : OnePoint (aux_sym_7243 P)) =
        aux_sym_5944 (P : ℕ) cN (fun v => w.aux_sym_27 P (D.z v)) s := by
      unfold aux_decl_476
      rw [← aux_eq_lem_4451 (P : ℕ) _ z' _ hint']
      unfold aux_sym_5944
      rfl
    have h_step_44896 : dist (w.aux_sym_27 P F) (aux_sym_5944 (P : ℕ) cN (fun v => w.aux_sym_27 P (D.z v)) s) ^ 2 ≤
        4 * k * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) := by
      rw [w.aux_sym_4429 h_step_32314, ← hfz]
      exact h_step_20283
    have hxs : dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P n b (zmodDef_11 E (none, aux_sym_5829) (some (.inr j), aux_sym_5829)
        ((s : ℤ) : ZMod ((P : ℕ) ^ n)))) ≤ e := by
      rw [hsn, ← h_step_22624]
      exact hxP E' h_step_39619
    have hpr := dist_nnreal_le_of_alg_hom_lem_2 w P h_step_32314 h7 hT (hn P hP) j aux_sym_5829 h_step_34792 b hb h_step_876 aux_sym_6184
      (fun i m μ h => ⟨(hsupp i m μ h).1, lt_of_lt_of_le (hsupp i m μ h).2 (aux_sym_9839 P hP)⟩) hint hk aux_sym_3898
      E (by convert hE.1) cN h_step_48520.1 (fun v => D.z v) (fun v => h_step_32744 v (Finset.mem_univ v) E hE) s x hxs
    have aux_sym_1538 : dist (w.aux_sym_27 P F) (aux_sym_5944 (P : ℕ) cN (fun v => w.aux_sym_27 P (D.z v)) s) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) ≤ 1 / 2 := by
        have h1 := mul_le_mul h_step_39877 (h_step_44034 h_step_32314).le (h_step_10247 _) h_step_49122.le
        have e2 : 4 * (k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314) = 4 * ((k : ℝ) * aux_sym_3464 * aux_sym_3986 (w.auxDef_7721 P h_step_32314)) := by ring
        linarith only [h1, hSK, e2]
      exact AuxNs2826.aux_le_lem_3652 h_step_44896 h4 dist_nonneg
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
  have h_step_53579 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_step_18737, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_53579, hε0, h_step_53081]
    obtain ⟨P, hP, hQ⟩ := AuxNs26.AuxNs6603.exists (ω := ω) (aux_sym_9320 ⟨0, aux_sym_6142⟩) hlt
    obtain ⟨E, hE⟩ := aux_sym_1020 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_step_22294 : (Fintype.card w.D : ℝ) * (B + 2 * aux_sym_4990 ^ 4 + w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    rw [hK]
    refine AuxNs2826.aux_le_lem_8075 h_step_12027 h_step_46660 ?_
    have e : w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4)) = w.aux_sym_9065 * (8 * aux_sym_4990 ^ 2) := by field_simp; ring
    have h_step_21241 : w.aux_sym_9065 * (8 * aux_sym_4990 ^ 2) ≤ aux_sym_4990 * (8 * aux_sym_4990 ^ 2) := mul_le_mul_of_nonneg_right h_step_33617 (by positivity)
    have aux_sym_7472 : B + 2 * aux_sym_4990 ^ 4 + w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4)) ≤ 11 * aux_sym_4990 ^ 4 := by
      have aux_sym_7858 : aux_sym_4990 * (8 * aux_sym_4990 ^ 2) = 8 * aux_sym_4990 ^ 3 := by ring
      have aux_sym_4030 : aux_sym_4990 ^ 3 ≤ aux_sym_4990 ^ 4 := pow_le_pow_right₀ (by linarith only [h_step_12027]) (by norm_num)
      linarith only [e, h_step_21241, aux_sym_7858, aux_sym_4030, h_step_28690, aux_sym_2784]
    have h1 := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_12026
    have h2 : (Fintype.card w.D : ℝ) * (11 * aux_sym_4990 ^ 4) ≤ aux_sym_4990 * (11 * aux_sym_4990 ^ 4) :=
      mul_le_mul_of_nonneg_right h_step_8621 (by positivity)
    have aux_sym_6595 : aux_sym_4990 * (11 * aux_sym_4990 ^ 4) = 11 * aux_sym_4990 ^ 5 := by ring
    linarith only [h1, h2, aux_sym_6595, h_step_12023 5 (by norm_num), pow_nonneg h_step_49122.le 6]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_30182 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (Fintype.card w.D : ℝ) * (B + 2 * aux_sym_4990 ^ 4 + w.aux_sym_9065 * aux_sym_4990 * (2 * aux_sym_4990 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_step_22294, h_step_53579, hε]
  have hfin := w.dist_sqrt_le_lem_4 (S := aux_sym_4990) (K := K) (δ := 1 / 4) hxA h_step_37451 (by norm_num)
    (by linarith only [hRS, h_step_12408]) (by linarith only [hRS, h_step_12507]) h_step_30515 ω hω h_step_23599 hε'
  have h_step_50534 : Real.sqrt (8 * aux_sym_4990 * K) = 1 := by
    have e : 8 * aux_sym_4990 * K = 1 := by linarith only [hSK]
    rw [e, Real.sqrt_one]
  rw [h_step_50534] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end aux_sym_9833.Field.AuxNs305
