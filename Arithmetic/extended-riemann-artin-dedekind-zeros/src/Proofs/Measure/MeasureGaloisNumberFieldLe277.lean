module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureIntegrableIntegralEq73
public import Proofs.Measure.MeasureGaloisNumberFieldLe167

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4411
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_sym_3599 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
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
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) ^ 2 - aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ ∧
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      aux_sym_2804 (E.S.aux_sym_7528 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧ aux_sym_2804 (E.S.aux_sym_7528 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_210 m (E.aux_sym_205 (F (i + 1))) + ∑ z : auxDef_2800 x y, sumDef_210 m (E.aux_sym_205 (F (t z.1).1)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_210 m (E.aux_sym_205 (F' (j + 1))) + ∑ z : auxDef_2800 x y, sumDef_210 m (E.aux_sym_205 (F' (t z.1).2)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_210 m (E.aux_sym_205 (F (i + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ sumDef_210 m (E.aux_sym_205 (F i)) ≤ E.Z ^ (2 * κ + 8) ∧
      sumDef_210 m (E.aux_sym_205 (F' (j + 1))) ≤ E.Z ^ (2 * κ + 8) ∧ sumDef_210 m (E.aux_sym_205 (F' j)) ≤ E.Z ^ (2 * κ + 8) := by
  intro κ k
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs13.card_le_lem_28 (L := L) κ
  obtain ⟨cS, hS⟩ := MeasureGaloisNs66.ring_hom_alg_hom_le_lem hH κ k
  refine ⟨max cN cS, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ
    hS0 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 h_step_36681 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have h_step_29946 : E.AuxNs149 cN := hE.mono (le_max_left _ _)
  have h_step_39188 : E.AuxNs149 cS := hE.mono (le_max_right _ _)
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_17377 : E.Z ^ 4 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_39587 : E.Z ^ 8 ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_54155 : ∀ n ≤ r₁, ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (hF.2.2 n hn), h_step_12497 z⟩
  have h_step_38274 : ∀ n ≤ r₂, ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' n)) (q z) := fun n hn z =>
    ⟨hm1, hmn, h_step_38147, AuxNs3630.aux_sym_7704 E (hF'.2.2 n hn), h_step_12497 z⟩
  have hx := hle x
  have hy := hle y
  rw [htx] at hx
  rw [h_step_40749] at hy
  have hNF := hN E h_step_29946 m (fun z => E.aux_sym_205 (F (t z).1)) q X hcard (fun z => h_step_54155 _ (hle z).1 z) h_step_36681
  have h_step_29733 := hN E h_step_29946 m (fun z => E.aux_sym_205 (F' (t z).2)) q X hcard (fun z => h_step_38274 _ (hle z).2 z) h_step_36681
  have h_step_20711 := hN E h_step_29946 m (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X hcard (fun z => by
    simp only [auxDef_211]
    split_ifs
    · exact h_step_38274 _ (hle y).2 z
    · exact h_step_38274 _ (hle x).2 z
    · exact h_step_38274 _ (hle z).2 z) h_step_36681
  have h_step_33931 : ∀ n : ℕ, (n * E.Υ ≤ E.top ∨ n = E.top) → n ≤ E.top := by
    intro n hn
    rcases hn with hn | hn
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne _))) hn
    · exact hn.le
  have h_step_32592 : aux_sym_2804 (E.S.aux_sym_7528 (X x)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (MeasureIntegrableNs13.aux_le_lem_8035 E (X x) (MeasureIntegrableNs13.aux_lem_16696 E h_step_36681 x) ?_) h_step_39587
    rw [h_step_14307]
    exact h_step_33931 _ hS2.2.2
  have h_step_5494 : aux_sym_2804 (E.S.aux_sym_7528 (X y)) ^ 2 ≤ E.Z ^ (2 * κ + 8) := by
    refine le_trans (MeasureIntegrableNs13.aux_le_lem_8035 E (X y) (MeasureIntegrableNs13.aux_lem_16696 E h_step_36681 y) ?_) h_step_39587
    rw [hqz y (Ne.symm hxy)]
    exact h_step_33931 _ hS0.2.2
  have hM : ∀ n ≤ r₁, sumDef_210 m (E.aux_sym_205 (F n)) ≤ E.Z ^ 4 := fun n hn =>
    MeasureIntegrableNs13.aux_le_lem_10129 E (hF.2.2 n hn) h_step_38147
  have hM' : ∀ n ≤ r₂, sumDef_210 m (E.aux_sym_205 (F' n)) ≤ E.Z ^ 4 := fun n hn =>
    MeasureIntegrableNs13.aux_le_lem_10129 E (hF'.2.2 n hn) h_step_38147
  have hsum : ∀ (G : ι → ℝ) (a₀ : ℝ), a₀ ≤ E.Z ^ 4 → (∀ z, G z ≤ E.Z ^ 4) →
      a₀ + ∑ z : auxDef_2800 x y, G z.1 ≤ E.Z ^ (2 * κ + 8) := by
    intro G a₀ ha hG
    have hc : (Fintype.card (auxDef_2800 x y) : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hcard
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ aux_sym_1266
    have h2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
    have hp : 0 ≤ E.Z ^ κ * E.Z ^ 4 := by positivity
    have h4 : E.Z ^ 4 ≤ E.Z ^ κ * E.Z ^ 4 := le_mul_of_one_le_left (by positivity) h1
    calc a₀ + ∑ z : auxDef_2800 x y, G z.1 ≤ E.Z ^ 4 + ∑ _z : auxDef_2800 x y, E.Z ^ 4 :=
          add_le_add ha (Finset.sum_le_sum fun z _ => hG z.1)
      _ = E.Z ^ 4 + (Fintype.card (auxDef_2800 x y) : ℝ) * E.Z ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]
      _ ≤ E.Z ^ 4 + E.Z ^ κ * E.Z ^ 4 := by
          gcongr
      _ ≤ 2 * (E.Z ^ κ * E.Z ^ 4) := by linarith
      _ ≤ E.Z * (E.Z ^ κ * E.Z ^ 4) := mul_le_mul_of_nonneg_right h2 hp
      _ = E.Z ^ (κ + 5) := by ring
      _ ≤ E.Z ^ (2 * κ + 8) := pow_le_pow_right₀ aux_sym_1266 (by omega)
  refine ⟨hS E h_step_39188 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ
      hS0 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 h_step_36681 hj₁ hj₂ hFi h_step_28428 aux_sym_5181, hNF, h_step_29733, h_step_20711, h_step_32592, h_step_5494,
    hsum _ _ (hM _ hx.1) (fun z => hM _ (hle z).1), hsum _ _ (hM' _ hx.2) (fun z => hM' _ (hle z).2),
    (hM _ hx.1).trans h_step_17377, (hM _ hy.1).trans h_step_17377, (hM' _ hx.2).trans h_step_17377, (hM' _ hy.2).trans h_step_17377⟩

end aux_sym_10207.AuxNs3964.AuxNs4411

end
