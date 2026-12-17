module
public import Proofs.Measure.MeasurableMeasureGaloisNe2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_le_lem_22 (w : AuxNs1686 L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X)
    {Δ : Type} {Z : aux_sym_1797 → Δ} (hXZ : Indep X Z) (aux_sym_6518 : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (finsetDef_86 (w.aux_decl_33 β) (aux_sym_6518 c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 E ∧ Indep E Z ∧
      aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      aux_sym_297 (fun o => E o + w.aux_sym_3555 P n (aux_sym_6518 (Z o)) ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (w.auxDef_6287 β X (aux_sym_6518 ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, h_step_35869⟩ := AuxNs1686.aux_lem_4050 w hP (n := n) (β := β) hX
  obtain ⟨E, h_step_50981, h_step_53596, h_step_25703⟩ := AuxNs1721.aux_lem_16378 (V := fun o => w.aux_sym_3555 P n (w.algHomDef_175 β X o)) hXZ
    (fun ω ω' h => by simp only [AuxNs1686.algHomDef_175, h]) h_step_35869.1
  have h_step_26938 : Indep E Z := AuxNs325.aux_lem_28188 (Y := E) h_step_53596 (fun ω ω' h => congrArg Prod.fst h)
  have hE : aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_step_25703 h_step_35869.2
  refine ⟨E, h_step_50981, h_step_26938, hE, ?_⟩
  obtain ⟨h_step_41578⟩ : Nonempty aux_sym_1797 := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.card_lem_2
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z h_step_41578))
  have hB : ∀ o, finsetDef_86 (w.aux_decl_33 β) ((aux_sym_6518 ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have h_step_33835 : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := card_le_lem_85 (w.aux_decl_33 β) hX (t := aux_sym_6518 ∘ Z)
    (AuxNs325.aux_lem_22720 (Y := aux_sym_6518 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right h_step_33835 (Nat.cast_nonneg q))
  refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o))
    (C := fun o => aux_sym_1850 (w.aux_decl_33 β) (auxDef_3892 (w.aux_decl_33 β) (X o) ((aux_sym_6518 ∘ Z) o)) ≠ aux_sym_1850 (w.aux_decl_33 β) (X o) + (aux_sym_6518 ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [AuxNs1686.algHomDef_175, AuxNs1686.auxDef_6287, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.aux_lem_6856 hP, map_add]

theorem zmod_le_lem_9 (w : AuxNs1686 L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : aux_sym_1797 → aux_sym_8728 w.D q} {Y' : aux_sym_1797 → aux_sym_8728 w.D q'} (hXY : AuxNs2909 (aux_sym_352 X Y')) {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E h_step_34624 : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (aux_sym_352 E h_step_34624) ∧
      aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      aux_sym_297 (fun o => h_step_34624 o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      aux_sym_297 (fun o => E o + h_step_34624 o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β (w.auxDef_6287 β X (w.algHomDef_175 β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, h_step_103⟩ := aux_sym_3104.1 hXY
  obtain ⟨F₀, hF₀⟩ := AuxNs1686.aux_lem_4050 w hP (n := n) (β := β) hY
  obtain ⟨h_step_34624, h_step_30030, h_step_16308, h_step_20750⟩ := AuxNs1721.aux_lem_16378 (V := fun o => w.aux_sym_3555 P n (w.algHomDef_175 β Y' o))
    h_step_103.symm (fun ω ω' h => by simp only [AuxNs1686.algHomDef_175, h]) hF₀.1
  obtain ⟨E₀, h_step_35869⟩ := AuxNs1686.aux_lem_4050 w hP (n := n) (β := β) hX
  obtain ⟨E, h_step_50981, h_step_53596, h_step_25703⟩ := AuxNs1721.aux_lem_16378 (V := fun o => w.aux_sym_3555 P n (w.algHomDef_175 β X o))
    h_step_16308.symm (fun ω ω' h => by simp only [AuxNs1686.algHomDef_175, h]) h_step_35869.1
  have hind : Indep E h_step_34624 :=
    AuxNs325.aux_lem_22720 (Y := h_step_34624) (AuxNs325.aux_lem_28188 (Y := E) h_step_53596 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : aux_sym_297 (fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans h_step_25703 h_step_35869.2
  have h_step_38122 : aux_sym_297 (fun o => h_step_34624 o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans h_step_20750 hF₀.2
  refine ⟨E, h_step_34624, aux_sym_3104.2 ⟨h_step_50981, h_step_30030, hind⟩, hE, h_step_38122, ?_⟩
  have hw := card_le_lem_85 (w.aux_decl_33 β) hX (t := w.algHomDef_175 β Y')
    (AuxNs325.aux_lem_22720 (Y := w.algHomDef_175 β Y') h_step_103 (fun ω ω' h => by simp only [AuxNs1686.algHomDef_175, h]))
    (B := q') (fun o => w.aux_le_lem_1090 β (Y' o))
  have h2 : aux_sym_297 (fun o => h_step_34624 o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β Y' o) ∨
      aux_sym_1850 (w.aux_decl_33 β) (auxDef_3892 (w.aux_decl_33 β) (X o) (w.algHomDef_175 β Y' o)) ≠ aux_sym_1850 (w.aux_decl_33 β) (X o) + w.algHomDef_175 β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (AuxNs325.aux_le_lem_2945 (fun o h1 h2 h => h.elim h1 h2)) (add_le_add h_step_38122 hw)
  refine le_trans (AuxNs325.aux_le_lem_2945 (B := fun o => E o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β X o))
    (C := fun o => h_step_34624 o ≠ w.aux_sym_3555 P n (w.algHomDef_175 β Y' o) ∨
      aux_sym_1850 (w.aux_decl_33 β) (auxDef_3892 (w.aux_decl_33 β) (X o) (w.algHomDef_175 β Y' o)) ≠ aux_sym_1850 (w.aux_decl_33 β) (X o) + w.algHomDef_175 β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [AuxNs1686.algHomDef_175, AuxNs1686.auxDef_6287] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.aux_lem_6856 hP, map_add]
  · linarith

end aux_sym_9833.Field.AuxNs305
