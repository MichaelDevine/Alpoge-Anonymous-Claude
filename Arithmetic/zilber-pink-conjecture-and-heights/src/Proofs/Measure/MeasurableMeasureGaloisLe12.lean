module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasurableMeasureGaloisLe14
public import Proofs.Measure.MeasureGaloisNumberFieldEq163
public import Proofs.Measure.MeasureGaloisNumberField281
public import Proofs.Measure.MeasureGaloisNumberFieldLe356
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero47
public import Proofs.Measure.MeasureGaloisNumberField379
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasureRingHomZmod3
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasurableMeasureRingHomLe2
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

attribute [-instance] aux_sym_4249.AuxNs1028.instFactPrimeValNat_proofs

set_option maxHeartbeats 800000


private theorem aux_le_lem_1657 {S p a b q₁ aux_sym_1177 d : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (h_step_33464 : 0 < aux_sym_1177)
    (ha : a ≤ p / q₁) (hb : b ≤ p / aux_sym_1177) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (h_step_40341 : 4 * p * S ^ 20 ≤ aux_sym_1177)
    (h_step_55426 : aux_sym_1177 * S ^ 40 ≤ q₁) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ S) : a + b + 12 * d * aux_sym_1177 / q₁ ≤ aux_sym_358 S := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hu0 : 0 < S ^ 20 := by positivity
  have h_step_43705 : 0 < q₁ := lt_of_lt_of_le (by positivity) h_step_55426
  have h_step_13495 : aux_sym_358 S = 1 / S ^ 20 := by unfold aux_sym_358; rw [inv_pow, one_div]
  have h_step_51570 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1 : p / q₁ ≤ 1 / (100 * S ^ 20) := by
    rw [div_le_div_iff₀ h_step_43705 (by positivity)]
    have : 100 * p * S ^ 20 ≤ 100 * p * S ^ 60 := mul_le_mul_of_nonneg_left h_step_51570 (by positivity)
    linarith
  have h2 : p / aux_sym_1177 ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_step_33464 (by positivity)]
    linarith
  have h_step_9170 : 48 ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num : (19 : ℕ) ≠ 0))
  have h3 : 12 * d * aux_sym_1177 / q₁ ≤ 1 / (4 * S ^ 20) := by
    rw [div_le_div_iff₀ h_step_43705 (by positivity)]
    have h_step_55551 : S ^ 40 = S * S ^ 19 * S ^ 20 := by ring
    have aux_sym_5336 : 48 * d * S ^ 20 ≤ S * S ^ 19 * S ^ 20 := by
      have : 48 * d ≤ S * S ^ 19 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hu0.le
    have aux_sym_5555 : aux_sym_1177 * (48 * d * S ^ 20) ≤ aux_sym_1177 * S ^ 40 := by
      rw [h_step_55551]; exact mul_le_mul_of_nonneg_left aux_sym_5336 h_step_33464.le
    nlinarith
  have h4 : 1 / (100 * S ^ 20) + 1 / (4 * S ^ 20) + 1 / (4 * S ^ 20) ≤ 1 / S ^ 20 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) hu0]
    nlinarith
  rw [h_step_13495]
  linarith

private theorem log_sum_le_lem_36 {aux_sym_899 l R aux_sym_9065 : ℝ} {c₀ : ℕ} (hL : 2 ≤ aux_sym_899) (hl : 2 ≤ l)
    (h_step_44425 : Real.log l ≤ aux_sym_899) (h_step_12408 : 0 ≤ R) (hR : R ≤ 41 * aux_sym_899) (hc0 : 0 ≤ aux_sym_9065) (hc : aux_sym_9065 ≤ aux_sym_899) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * aux_sym_899 ^ c₀) +
      4 * aux_sym_9065 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * aux_sym_899 ^ (c₀ + 41) := by
  have h := aux_sym_9833.AuxNs1649.aux_le_lem_8826 (c₀ := c₀) hL hl h_step_44425 h_step_12408 hR
  set A : ℝ := ∑ _v : Fin 3, l * (l * aux_sym_899 ^ c₀) with hA
  set X : ℝ := (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))
    with hX
  have h_step_17229 : 0 < l := by linarith
  have h_step_37854 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have h_step_54353 : 0 ≤ X := by
    refine mul_nonneg (sq_nonneg _) (Real.log_nonneg ?_)
    push_cast
    nlinarith
  have aux_sym_9303 : 1 ≤ aux_sym_899 := by linarith
  have e1 : 4 * aux_sym_9065 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4 * aux_sym_9065 * X := by rw [hX]; ring
  have e2 : 4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 *
      Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3))) = 4000 * X := by rw [hX]; ring
  rw [e2] at h
  rw [e1]
  have hk : (0 : ℝ) ≤ (l⁻¹.toNNReal : ℝ) := NNReal.coe_nonneg _
  have hb : A + 4 * aux_sym_9065 * X ≤ aux_sym_899 * (A + 4000 * X) := by nlinarith
  calc (l⁻¹.toNNReal : ℝ) * (A + 4 * aux_sym_9065 * X) ≤ (l⁻¹.toNNReal : ℝ) * (aux_sym_899 * (A + 4000 * X)) :=
        mul_le_mul_of_nonneg_left hb hk
    _ = aux_sym_899 * ((l⁻¹.toNNReal : ℝ) * (A + 4000 * X)) := by ring
    _ ≤ aux_sym_899 * (l * aux_sym_899 ^ (c₀ + 40)) := mul_le_mul_of_nonneg_left h (by linarith)
    _ = l * aux_sym_899 ^ (c₀ + 41) := by ring

private theorem number_field_det_ne_zero_lem (L : Type) [Field L] [NumberField L] :
    (∀ v : Fin 3, ((aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 =>
        (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 *
            (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v')).map (Int.cast : ℤ → 𝓞 L) 0 1 -
          (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 *
            (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v')).map (Int.cast : ℤ → 𝓞 L) 0 0 ≠ 0) ∧
      (∀ (v : Fin 3) (i j : Fin 2),
        NumberField.house ((((aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) i j : 𝓞 L)) : L) ≤
          ((6 : ℕ) : ℝ)) ∧
      (∀ v : Fin 3, (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) 0 0 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : 𝓞 L) +
        (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) 0 1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : 𝓞 L) ≠ 0) := by
  obtain ⟨aux_sym_6395, hap, hH, -, hoff, -⟩ := aux_sym_9833.AuxNs4253.det_log_ne_zero_lem
  refine ⟨fun v => ?_, fun v v' h_step_51869 => ?_, fun v i j => ?_, fun v => ?_⟩
  · rw [show (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L) =
      (Int.castRingHom (𝓞 L)).mapMatrix (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)) from rfl, ← RingHom.map_det, aux_sym_6395 v, map_one]
  · have h := hap h_step_51869
    simp only [Matrix.map_apply]
    exact_mod_cast h
  · simp only [Matrix.map_apply]
    rw [show (((aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v) i j : ℤ) : 𝓞 L) : L) = ((aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v) i j : ℤ) : L) by
      push_cast; rfl, NumberField.house_intCast]
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [aux_sym_9833.AuxNs4253.matrixDef_176, aux_sym_1186] <;> norm_num
  · have h := hoff v
    simp only [Matrix.map_apply]
    exact_mod_cast h

theorem AuxNs1686.measurable_zmod_le_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l η : ℝ) (q₁ aux_sym_1177 : ℕ)
    [NeZero q₁] [NeZero aux_sym_1177] (U : ℝ → ℝ≥0) (X : aux_sym_1797 → aux_sym_8728 w.D q₁) (Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_1177)
    (f g : Nat.Primes → ℝ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    aux_sym_899 ^ c ≤ S → 100 * aux_sym_899 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) → (∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ aux_sym_1177) →
    (aux_sym_1177 : ℝ) * S ^ 40 ≤ q₁ → AuxNs2909 (aux_sym_352 X Y) →
    Measurable U → (∀ μ, U μ ≤ 1) →
    (∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.aux_sym_345.aux_sym_2265 P U fun o => e₁ o + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ o) 6 =
          l.toNNReal • (w.aux_sym_345.aux_sym_2265 P (f P) (fun o => e₁ o + 6 * e₂ o) ⊞₂
            w.aux_sym_345.aux_sym_2265 P (g P) (fun o => e₁ o + 2 * e₂ o))) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) β (fun _ => q₁) (l * aux_sym_899 ^ c₀) (200 / S) →
    w.AuxNs3528 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o))
        (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 2 * w.algHomDef_175 β Y o)))
      (l * aux_sym_899 ^ c) (650 / S) := by
  refine ⟨c₀ + 41, ?_⟩
  intro w ω β S G aux_sym_899 l η q₁ aux_sym_1177 _ _ U X Y f g hreg aux_sym_10160 hL2 h_step_39578 h_step_660 hLc h_step_8232 h_step_16026 h_step_40934 h_step_45838 h_step_45244 h_step_25833 h_step_45508 aux_sym_7560 h_step_32314
    hq₁ h_step_40341 h_step_55925 hXY h_step_14736 aux_sym_8118 hfg h_step_3908
  obtain ⟨h_step_4953, h_step_50900, h_step_46111, h_step_29810⟩ := id hreg.1
  have hω : w.AuxStruct101 ω := hreg.2.1
  have h_step_13127 : w.aux_sym_9065 ≤ S := AuxNs1686.AuxNs6363.aux_sym_5715 w hreg
  have h_step_17771 : (Fintype.card w.D : ℝ) ≤ S := AuxNs1686.AuxNs6363.aux_lem_451 w hreg
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_9303 : 1 ≤ aux_sym_899 := by linarith
  have h_step_53323 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_step_38552 : aux_sym_899 ≤ S := by linarith
  have aux_sym_2784 : 40000 ≤ S := by
    have h1 : 200 ≤ √S := by linarith
    have h2 := Real.sq_sqrt hS0.le
    nlinarith
  have h_step_196 : S ≤ S ^ 60 := le_self_pow₀ hS1 (by norm_num)
  have h_step_34078 : S ≤ l := h_step_196.trans h_step_16026
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  have h_step_44425 : Real.log l ≤ aux_sym_899 := by
    have h1 : l ≤ (P₀ : ℝ) := by linarith [(h_step_32314 P₀ hP₀).2]
    exact (Real.log_le_log h_step_17229 h1).trans (h_step_660 P₀ hP₀)
  have h_step_43974 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => (h_step_660 P hP).trans h_step_38552
  have hn3 : ∀ v : Fin 3, aux_sym_1186 v ≤ 6 := by
    intro v; fin_cases v <;> simp [aux_sym_1186]
  have aux_sym_1020 : ∀ P : Nat.Primes, ∃ E₆ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), P ∈ ω.S → AuxNs2909 (aux_sym_352 E₆ E') ∧
      Indep E' (aux_sym_352 (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o)) E₆) ∧
      aux_sym_297 (fun o => E₆ o ≠ w.aux_sym_3555 P 1 (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) o)) +
        aux_sym_297 (fun o => E' o ≠ w.aux_sym_3555 P 1 (w.algHomDef_175 β Y o)) + 12 * Fintype.card w.D * (aux_sym_1177 : ℝ) / q₁ ≤ aux_sym_358 S := by
    intro P
    by_cases hP : P ∈ ω.S
    · have hSp : P ∈ w.aux_sym_5458 := hω hP
      have hpP : (((P : ℕ) ^ 1 : ℕ) : ℝ) = (P : ℝ) := by push_cast; ring
      have h_step_5230 : (0 : ℝ) ≤ (P : ℝ) := by positivity
      have h_step_14821 : 1 ≤ S ^ 60 := one_le_pow₀ hS1
      have h_step_41701 : 1 ≤ S ^ 20 := one_le_pow₀ hS1
      have h_step_24725 : (P : ℕ) ^ 1 ≤ q₁ := by
        have h1 := hq₁ P hP
        have h2 : (P : ℝ) ≤ q₁ := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      have h_step_1165 : (P : ℕ) ^ 1 ≤ aux_sym_1177 := by
        have h1 := h_step_40341 P hP
        have h2 : (P : ℝ) ≤ aux_sym_1177 := by nlinarith
        rw [pow_one]; exact_mod_cast h2
      obtain ⟨j, hj⟩ := w.aux_exists_lem_62 hSp β 1
      obtain ⟨h_step_15126, A', hu, hi, aux_sym_10106, h'⟩ := aux_sym_9833.Field.zmod_le_of_ring_hom_lem_2 (w.aux_decl_33 β) hXY (w.ring_hom_zmod_fld P hSp 1)
        ⟨j, by rw [← w.aux_lem_6856 hSp]; exact hj⟩ h_step_24725 h_step_1165
      have h_step_33464 : (0 : ℝ) < aux_sym_1177 := by
        have : (0 : ℕ) < aux_sym_1177 := Nat.pos_of_ne_zero (NeZero.ne aux_sym_1177)
        exact_mod_cast this
      refine ⟨h_step_15126, A', fun _ => ⟨hu, hi, ?_⟩⟩
      rw [hpP] at aux_sym_10106 h'
      simp only [← w.aux_lem_6856 hSp] at aux_sym_10106 h'
      exact aux_le_lem_1657 h_step_4953 h_step_5230 h_step_33464 aux_sym_10106 h' (hq₁ P hP) (h_step_40341 P hP) h_step_55925 (by positivity) h_step_17771
    · exact ⟨0, 0, fun h => absurd h hP⟩
  choose E₆ E' hE using aux_sym_1020
  have h_step_40882 : AuxNs2219 ω S 1 fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U :=
    aux_sym_9833.AuxNs4253.of_measurable_log_lem_3 (γ := fun _ => U) hS1 hS1 h_step_43974 fun _ _ => ⟨h_step_14736, fun μ => by exact_mod_cast aux_sym_8118 μ⟩
  have aux_sym_9320 : ∀ v : Fin 3, ∃ (y : w.W.M.F) (aux_sym_6865 : Nat.Primes → ℝ),
      w.IsRat y (20 * √aux_sym_899 * √(1 + Real.log (√aux_sym_899 * S)) + 2) (l * aux_sym_899 ^ c₀) ∧ (∀ P, 0 ≤ aux_sym_6865 P) ∧
      ∑ P ∈ ω.S, ω.w P * aux_sym_6865 P ≤ 200 / S + 1 / S ∧
      ∀ P ∈ ω.S, ∀ E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1),
        w.AuxNs1163 P 1 (aux_sym_358 S) E (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => (((aux_sym_1186 v : ℕ) : ℤ) : 𝓞 L) * w.algHomDef_175 β Y o)) →
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P 1 (fun (_ : Unit) => aux_sym_8013 U) E) ≤ aux_sym_6865 P := by
    intro v
    have hV := h_step_3908 (fun _ => w.auxDef_6287 β X fun o => (((aux_sym_1186 v : ℕ) : ℤ) : 𝓞 L) * w.algHomDef_175 β Y o)
      (aux_sym_9833.AuxNs4253.aux_lem_29076 (AuxNs4253.aux_lem_14401 hXY _))
    have ht : w.AuxNs5212 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U)
        (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => (((aux_sym_1186 v : ℕ) : ℤ) : 𝓞 L) * w.algHomDef_175 β Y o)) :=
      AuxNs4253.of_zmod_nnreal_lem_98 h_step_40882 (fun _ => AuxNs4253.aux_lem_23063 hXY.1 _) fun P hP =>
        ⟨_, AuxNs4253.zmod_lem_136 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (aux_sym_1186 v) (hn3 v)⟩
    have h_step_14260 : ∀ P ∈ ω.S, ∀ E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1), (AuxNs2909 fun o α => E α o) →
        aux_sym_2804 (w.aux_sym_345.aux_decl_413 P 1 ((fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) P) E) ≤ √aux_sym_899 := by
      intro P hP E h_step_50981
      have h := w.aux_sym_345.log_card_le_of_nnreal_lem_3 P (h_step_32314 P hP).1 (fun _ => of_measurable_nnreal_lem_8 h_step_14736 ⟨1, aux_sym_8118⟩) (ϱ := 1)
        (fun _ μ _ => by simp [aux_sym_8013, aux_sym_8118 μ]) h_step_50981
      refine h.trans ?_
      simp only [NNReal.coe_one, one_mul, Fintype.card_unit, Nat.cast_one]
      exact Real.sqrt_le_sqrt (h_step_660 P hP)
    have hν : 1 ≤ √aux_sym_899 := Real.one_le_sqrt.mpr aux_sym_9303
    have h_step_27843 : √aux_sym_899 ≤ S ^ 2 := by
      have h1 : √aux_sym_899 ≤ aux_sym_899 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      nlinarith
    have he : 200 / S ≤ 3 / 2 := by
      rw [div_le_iff₀ hS0]; linarith
    exact hV.aux_decl_133 hreg ht he hν h_step_27843 h_step_14260
  choose y aux_sym_6865 hyR aux_sym_706 hfe hfd using aux_sym_9320
  obtain ⟨h_step_28969, hR'⟩ := aux_sym_9833.AuxNs1649.log_le_lem_319 (S := S) hL2 hS1 h_step_39578
  set R' : ℝ := 20 * √aux_sym_899 * √(1 + Real.log (√aux_sym_899 * S)) + 2 with h_step_37750
  have aux_sym_4173 : ∀ v, w.IsRat (l.toNNReal • y v) (l * R') (l * (l * aux_sym_899 ^ c₀)) := by
    intro v
    have h := IsRat.aux_sym_7795 (hyR v) l.toNNReal
    rwa [Real.coe_toNNReal _ h_step_17229.le] at h
  obtain ⟨aux_sym_6395, hap, hH, hoff⟩ := number_field_det_ne_zero_lem L
  obtain ⟨-, -, -, hp, -, h_step_43670⟩ := aux_sym_9833.AuxNs4253.det_log_ne_zero_lem
  have h_step_17680 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans h_step_50900
  have h_step_298 : 100 ≤ G := by linarith
  have aux_sym_4071 : w.aux_sym_9065 ≤ G := h_step_13127.trans h_step_17680
  have hδ : 1 / G ≤ S⁻¹ ^ 9 := by
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num)).trans h_step_50900)
  have hδ1 : S⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hS0.le) (inv_le_one_of_one_le₀ hS1)
  have h_step_7659 : Real.log ((6 : ℕ) : ℝ) ≤ G := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((6 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have h_step_2231 : l ^ 4 = (l * l) * (l * l) := by ring
  have hll : 10000 ≤ l * l := by nlinarith
  have hρ : ((3 : ℕ) : ℝ) * (l * R' + 3) ≤ G := by
    have h1 : l * R' ≤ l * (41 * l) := mul_le_mul_of_nonneg_left (by linarith) h_step_17229.le
    push_cast
    nlinarith
  have h_step_33463 : aux_sym_899 ^ c₀ ≤ l := (pow_le_pow_right₀ aux_sym_9303 (by omega : c₀ ≤ c₀ + 41)).trans (hLc.trans h_step_34078)
  have hB : ∑ _v : Fin 3, l * (l * aux_sym_899 ^ c₀) ≤ G := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : l * (l * aux_sym_899 ^ c₀) ≤ l * (l * l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_33463 h_step_17229.le) h_step_17229.le
    have h3 : 0 ≤ l * (l * l) := by positivity
    have h2 : 3 * (l * (l * l)) ≤ l ^ 4 :=
      calc 3 * (l * (l * l)) ≤ l * (l * (l * l)) := mul_le_mul_of_nonneg_right (by linarith) h3
        _ = l ^ 4 := by ring
    linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have hΛ : G ^ 20 ≤ ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by norm_num)).trans h_step_29810
  obtain ⟨w₀, hw₀, hM⟩ := dist_log_eq_zero_of_matrix_lem_3 w ω h_step_298 hω aux_sym_4071 hδ hδ1
    (fun v => (aux_sym_9833.AuxNs4253.matrixDef_176 (aux_sym_1186 v)).map (Int.cast : ℤ → 𝓞 L)) aux_sym_6395 hap hH hp hoff (by norm_num) h_step_7659 h_step_43670
    aux_sym_4173 hρ hB hΛ
  have hyw : w.IsRat (l⁻¹.toNNReal • w₀)
      ((l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R' + 3) + 2 * ((3 : ℕ) : ℝ))) (l * aux_sym_899 ^ (c₀ + 41)) := by
    have h := IsRat.aux_sym_7795 hw₀ l⁻¹.toNNReal
    exact ⟨h.fin, h.mean, h.range, h.ht.trans (log_sum_le_lem_36 hL2 aux_sym_7560 h_step_44425 h_step_28969 hR'
      (by linarith [w.card_lem_2, w.card_le_lem_138]) aux_sym_10160)⟩
  have h_step_46763 := aux_sym_9833.AuxNs1649.aux_le_lem_3255 (l := l) h_step_4953 h_step_38552 (by linarith) hR'
  have h_step_37095 : ∀ τ, aux_sym_358 S ≤ τ → ∀ P ∈ ω.S,
      w.AuxNs1163 P 1 τ (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
        (Sum.elim (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o))
          (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 2 * w.algHomDef_175 β Y o))) := by
    intro τ hτ P hP
    have h := (AuxNs4253.of_zmod_lem_121 hXY (h_step_32314 P hP).1 (hω hP) (hE P hP).1 (hE P hP).2.1 ((hE P hP).2.2.trans hτ)).1
    simp only [Nat.cast_ofNat, Int.cast_ofNat] at h
    exact h
  have hst : AuxNs2219 ω S 1 fun P =>
      Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)) := by
    refine ⟨fun P hP => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, fun P hP => by
      simpa using h_step_43974 P hP⟩
    · rcases α with ⟨⟩ | ⟨⟩
      · exact of_measurable_nnreal_lem_8 (hfg P hP).1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.1 μ⟩
      · exact of_measurable_nnreal_lem_8 (hfg P hP).2.1 ⟨3, fun μ => by exact_mod_cast (hfg P hP).2.2.2.1 μ⟩
    · rcases α with ⟨⟩ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, aux_sym_8013] <;> split_ifs
      · linarith [(hfg P hP).2.2.1 μ]
      · simp; linarith
      · linarith [(hfg P hP).2.2.2.1 μ]
      · simp; linarith
  have ht : w.AuxNs5212 ω S 1 (fun P =>
      Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o))
        (fun (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 2 * w.algHomDef_175 β Y o))) :=
    AuxNs4253.of_zmod_nnreal_lem_98 hst (fun α => by
      rcases α with ⟨⟩ | ⟨⟩
      · simpa using AuxNs4253.aux_lem_23063 (β := β) hXY.1 6
      · simpa using AuxNs4253.aux_lem_23063 (β := β) hXY.1 2) fun P hP => ⟨_, h_step_37095 _ le_rfl P hP⟩
  have h_step_38468 : aux_sym_358 S ≤ 4 * aux_sym_358 S := by
    have : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
    linarith
  have aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * ∑ v, aux_sym_6865 v P ≤ 649 / S := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v : Fin 3, ∑ P ∈ ω.S, ω.w P * aux_sym_6865 v P ≤ ∑ _v : Fin 3, (200 / S + 1 / S) :=
          Finset.sum_le_sum fun v _ => hfe v
      _ = 603 / S := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 649 / S := by rw [div_le_div_iff_of_pos_right hS0]; norm_num
  have he : 649 / S ≤ S + 1 := by
    have : 649 / S ≤ 1 := (div_le_one hS0).mpr (by linarith)
    linarith
  have h_step_41736 : (6 + S⁻¹ ^ 9) / l ≤ S⁻¹ ^ 2 := by
    have hu : S⁻¹ ^ 2 * S ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hS0.ne', one_pow]
    have h7 : 7 * S ^ 2 ≤ l := by
      have h2 : 7 ≤ S ^ 58 := by
        have : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
        linarith
      have h3 : 0 ≤ S ^ 2 := by positivity
      calc 7 * S ^ 2 = S ^ 2 * 7 := by ring
        _ ≤ S ^ 2 * S ^ 58 := mul_le_mul_of_nonneg_left h2 h3
        _ = S ^ 60 := by ring
        _ ≤ l := h_step_16026
    have hu0 : 0 ≤ S⁻¹ ^ 2 := by positivity
    rw [div_le_iff₀ h_step_17229]
    have h_step_21241 : S⁻¹ ^ 2 * (7 * S ^ 2) ≤ S⁻¹ ^ 2 * l := mul_le_mul_of_nonneg_left h7 hu0
    have h_step_256 : S⁻¹ ^ 2 * (7 * S ^ 2) = 7 := by
      rw [show S⁻¹ ^ 2 * (7 * S ^ 2) = 7 * (S⁻¹ ^ 2 * S ^ 2) by ring, hu, mul_one]
    linarith
  have h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P => dist (w.aux_sym_27 P (l⁻¹.toNNReal • w₀))
      (w.aux_sym_345.aux_decl_413 P 1 (Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
        (Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))) ≤
        ∑ v, aux_sym_6865 v P + S⁻¹ ^ 2 := by
    refine AuxNs26.AuxNs6603.mono ω hM le_rfl fun P hP hQ => ?_
    have h := AuxNs1649.dist_sum_le_of_measurable_lem w (hω hP) (h_step_32314 P hP).1 aux_sym_7560 h_step_14736 aux_sym_8118 (hfg P hP).1 (hfg P hP).2.1
      (hfg P hP).2.2.1 (hfg P hP).2.2.2.1 (hfg P hP).2.2.2.2 (hE P hP).1 (y := y) (d := fun v => aux_sym_6865 v P)
      (fun v => hfd v P hP _ (AuxNs4253.zmod_lem_136 hXY (hω hP) (hE P hP).1 (hE P hP).2.2 (aux_sym_1186 v) (hn3 v)))
      (hQ (hω hP))
    linarith
  have hfin := w.of_zmod_dist_lem_12 hreg ht hyw h_step_46763
    (fun P => Sum.elim (fun (_ : Unit) => E₆ P) (fun (_ : Unit) o => E₆ P o - 4 * E' P o))
    (fun P hP => h_step_37095 _ h_step_38468 P hP) (g := fun P => ∑ v, aux_sym_6865 v P)
    (fun P => Finset.sum_nonneg fun v _ => aux_sym_706 v P) he aux_sym_1561 h_step_18966
  rwa [show (649 : ℝ) / S + 1 / S = 650 / S by ring] at hfin

end aux_sym_9833.Field.AuxNs305
