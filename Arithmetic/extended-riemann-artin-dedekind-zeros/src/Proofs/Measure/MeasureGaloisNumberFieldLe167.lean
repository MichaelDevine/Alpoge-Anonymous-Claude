module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasurableMeasureGalois6

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs66
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem ring_hom_alg_hom_le_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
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
    |aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) ^ 2 - aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_9789, h_step_34580⟩ := aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (κ + k + 1)
  refine ⟨aux_sym_9789 + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hch h_step_21128 hap hxy htx h_step_40749 hle hQ
    hS1 hS2 aux_sym_2784 h_step_14307 hqz hadm hX hj₁ hj₂ hF hF' aux_sym_5181
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := (hE.mono (by omega)).1
  have h_step_14050 := h_step_34580 E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.AuxNs423 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_step_21128.1, fun i' hi' => h_step_21128.2.1 i' (by omega), fun i' hi' => h_step_21128.2.2 i' (by omega)⟩, rfl⟩
  have h_step_48588 : ∀ z, AuxNs2909 (X z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 hX).1 z
  have key : ∀ b : ι → aux_sym_4209 L, (∀ z, aux_sym_4209.aux_sym_7508 E.g m (b z)) →
      |aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) ^ 2 - ∑ z, aux_sym_10207.aux_sym_10827 m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, hb z⟩
    have hN : ∀ z, AuxNs3846 (E.ℛ.aux_sym_3555 (b z) (q z) (X z)) := fun z => E.ℛ.aux_sym_3123 _ (hT z) (hadm z) (h_step_48588 z)
    have h_step_36299 : ∀ z, aux_sym_34 (X z) (E.ℛ.aux_sym_3555 (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (h_step_48588 z)
    have h1 : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) ^ 2 =
        ∑ z, aux_sym_6129 (E.ℛ.aux_sym_3555 (b z) (q z) (X z)) (E.ℛ.aux_sym_3555 (b z) (q z) (X z)) := by
      rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S, ← aux_sym_10020.aux_sym_2604]
      exact aux_sym_10207.AuxNs205.sum_eq_lem_800 hX (fun z => E.ℛ.aux_sym_3555 (b z) (q z) (X z)) (fun z => E.ℛ.aux_sym_3555 (b z) (q z) (X z))
        hN hN h_step_36299 h_step_36299
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) aux_sym_514 (hT z) (hT z) (hadm z) (h_step_48588 z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 (F' (t z).2)) := fun z =>
    aux_sym_10207.AuxNs1137.aux_lem_30752 E (hchain _ (hle z).2)
  have hswap : auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y =
      fun z => E.aux_sym_205 (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [auxDef_211, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, aux_sym_10207.aux_sym_10827 m (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y z)
      (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y z) =
      ∑ z, aux_sym_10207.aux_sym_10827 m (E.aux_sym_205 (F' (t z).2)) (E.aux_sym_205 (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => aux_sym_10207.aux_sym_10827 m (E.aux_sym_205 (F' (t z).2)) (E.aux_sym_205 (F' (t z).2)))
  rw [hsum] at hB
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h_step_6343 : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left h_step_14050 hcard0).trans (mul_le_mul_of_nonneg_right hcard h_step_6343)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have h_step_52102 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_step_48525 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs66

end
