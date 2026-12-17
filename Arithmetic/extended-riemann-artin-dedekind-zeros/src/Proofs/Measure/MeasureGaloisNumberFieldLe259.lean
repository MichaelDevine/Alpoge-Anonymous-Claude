module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField156
public import Proofs.Measure.MeasureGaloisNumberFieldEq106
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero41
public import Proofs.Measure.MeasureGaloisNumberFieldLe9
public import Proofs.Measure.MeasureGaloisNumberFieldLe143
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_dist_lem_9 {R : Type*} [MetricSpace R] [aux_sym_10020 R] [AuxNs355 R] (a b c yb ub h_step_29909 : R) (θ aux_sym_4942 e : ℝ)
    (hip : aux_sym_6129 a b = aux_sym_6129 yb ub) (hdy : dist a yb ≤ θ) (hdu : dist b c ≤ θ) (hst : aux_sym_6129 yb c ≤ aux_sym_6129 yb h_step_29909 + θ)
    (hnb : aux_sym_2804 b ≤ aux_sym_4942) (hny : aux_sym_2804 yb ≤ aux_sym_4942) (he : θ + aux_sym_4942 * θ + aux_sym_4942 * θ ≤ e) : aux_sym_6129 yb ub ≤ aux_sym_6129 yb h_step_29909 + e := by
  have f1 := aux_sym_10020.aux_le_lem_3977 b a yb
  have f2 := aux_sym_10020.aux_le_lem_3977 yb b c
  rw [aux_sym_10020.aux_sym_876 a b] at hip
  rw [aux_sym_10020.aux_sym_876 b yb] at f1
  have g1 : aux_sym_2804 b * dist a yb ≤ aux_sym_4942 * θ := mul_le_mul hnb hdy dist_nonneg (le_trans (aux_sym_10020.aux_sym_6881 b) hnb)
  have g2 : aux_sym_2804 yb * dist b c ≤ aux_sym_4942 * θ := mul_le_mul hny hdu dist_nonneg (le_trans (aux_sym_10020.aux_sym_6881 yb) hny)
  have h1 := (abs_le.1 f1).2
  have h2 := (abs_le.1 f2).2
  linarith

theorem aux_le_lem_4087 {Z : ℝ} (aux_sym_5944 : 2 ≤ Z) (k κ : ℕ) :
    (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have hb : 1 ≤ Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have h_step_42063 : 4 ≤ Z ^ 2 := by nlinarith
  have aux_sym_5406 : Z ^ (k + κ + 6) = Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by ring
  have hk : 0 < Z ^ k := pow_pos h_step_1054 k
  have hD : 0 < Z ^ k * (Z ^ (κ + 4) * Z ^ 2) := by positivity
  calc (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹ + Z ^ (κ + 4) * (Z ^ (k + κ + 6))⁻¹
        = (1 + 2 * Z ^ (κ + 4)) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by rw [aux_sym_5406]; ring
    _ ≤ (Z ^ (κ + 4) * Z ^ 2) / (Z ^ k * (Z ^ (κ + 4) * Z ^ 2)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h_step_42063 (le_trans zero_le_one hb)]
    _ = (Z ^ k)⁻¹ := by
        have : Z ^ (κ + 4) * Z ^ 2 ≠ 0 := by positivity
        field_simp

open Classical in
theorem ring_hom_alg_hom_le_lem_6 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.auxDef_846 F F' t q X ≤
        E.auxDef_846 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_6769, hC⟩ := number_field_ring_hom_eq_zero_lem_3 (L := L)
  obtain ⟨aux_sym_3979, hM⟩ := AuxNs1539.aux_sym_8187 hH κ
  obtain ⟨cN, hN⟩ := AuxNs1539.aux_sym_3679 hH κ (k + κ + 6)
  obtain ⟨aux_sym_519, hB⟩ := AuxNs1539.aux_sym_3599 hH κ
  obtain ⟨cS, hS⟩ := AuxNs1539.aux_sym_314 hH κ (k + κ + 6)
  refine ⟨aux_sym_6769 + aux_sym_3979 + cN + aux_sym_519 + cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1
    hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have h_step_1921 : ∀ c' : ℕ, c' ≤ aux_sym_6769 + aux_sym_3979 + cN + aux_sym_519 + cS → E.AuxNs149 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  obtain ⟨v, aux_sym_10642, hv1, h_step_41484⟩ := hC E (h_step_1921 aux_sym_6769 (by omega)) τ τ' aux_sym_5181
  obtain ⟨-, h_step_27897⟩ := hM E (h_step_1921 aux_sym_3979 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF'
    h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  obtain ⟨hdy, hdu⟩ := hN E (h_step_1921 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF'
    h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181 v aux_sym_10642 hv1 h_step_41484
  obtain ⟨hny, h_step_13830⟩ := hB E (h_step_1921 aux_sym_519 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF'
    h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have hst := hS E (h_step_1921 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF'
    h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  obtain ⟨-, hn2, hip⟩ := h_step_27897 v
  have h_step_14199 : (0 : ℝ) ≤ E.Z ^ (κ + 4) := by positivity
  have hsq : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
  rw [hsq] at hny h_step_13830
  have h_step_9298 := (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) h_step_14199 two_ne_zero).1 hny
  have h_step_27217 := (pow_le_pow_iff_left₀ (aux_sym_10020.aux_sym_6881 _) h_step_14199 two_ne_zero).1 h_step_13830
  have h1 : (fun z => E.aux_sym_205 (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      fun z => E.aux_sym_205 (F (t z).1) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_step_40749]
    · rw [Function.update_of_ne hzy]
      by_cases hzx : z = x
      · subst hzx; simp [htx]
      · rw [Function.update_of_ne hzx]
  have h2 : (fun z => E.aux_sym_205 (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y := by
    funext z
    simp only [auxDef_211]
    by_cases hzx : z = x
    · subst hzx; simp [Function.update_apply, hxy, h_step_40749]
    · by_cases hzy : z = y
      · subst hzy; simp [Function.update_apply, hzx, htx]
      · simp [Function.update_apply, hzx, hzy]
  have hR : E.auxDef_846 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X =
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X))
        (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) := by
    unfold auxDef_846
    rw [h1, h2]
  rw [hR]
  exact le_of_dist_lem_9 _ _ _ _ _ _ _ _ _ hip hdy hdu hst (hn2.trans_le h_step_27217) h_step_9298 (aux_le_lem_4087 hZ2 k κ)

end aux_sym_10207.AuxNs3964

end
