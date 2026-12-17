module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Measure.MeasureGaloisNumberFieldLe66
public import Proofs.Galois.GaloisNumberFieldZmodEq5
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldMatrixLe4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs217

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c c' : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

theorem aux_le_lem_7389 (aux_sym_7415 : w.AuxNs3444 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans aux_sym_7415.2.1.2.2.1
  exact one_le_mul_of_one_le_of_one_le hβ hT

def mono (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (h : c' ≤ c) (h_step_45884 : 1 ≤ g.β * sc.T) :
    AuxNs4655 w sc g c' σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 :=
  { aux_sym_7877 with
    log_card_fld_3 := fun γ => ⟨by
        have h0 : 0 ≤ (g.β * sc.T) ^ c' := pow_nonneg (zero_le_one.trans h_step_45884) _
        have h1 : (g.β * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_step_45884 h
        have h2 := (aux_sym_7877.log_card_fld_3 γ).1
        rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
        · exact (mul_le_mul_of_nonneg_left h1 hY).trans h2
        · nlinarith [Nat.cast_nonneg (α := ℝ) (aux_sym_4014 γ)], (aux_sym_7877.log_card_fld_3 γ).2⟩
    log_card_fld_4 := ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.aux_sym_5686]) h)
        (Nat.cast_nonneg _)).trans aux_sym_7877.log_card_fld_4.1, aux_sym_7877.log_card_fld_4.2⟩ }

def finsetDef_404 (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (h : c' ≤ c) (h_step_45884 : 1 ≤ g.β * sc.T)
    {F : Finset (𝓞 L)} (aux_sym_3096 : NumberFieldDistExpStruct (mono aux_sym_7877 h h_step_45884) F) : NumberFieldDistExpStruct aux_sym_7877 F :=
  { aux_sym_3096 with }

end MeasureGaloisNs217

theorem number_field_ring_hom_eq_zero_lem_6 (hH : expNnrealDef_4 L) : ∃ c₂ : ℕ, 1000 ≤ c₂ ∧ ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495]
      [DecidableEq h_step_39495] (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (aux_sym_7877 : AuxNs4655 w sc g c σ₀ Unit h_step_41925 h_step_39495 N aux_sym_4014) (F : Finset (𝓞 L)), F.card ≤ 2 →
    ∀ (cp : FinsetStruct w.toExt) (p : aux_sym_360 L) (S : AuxNs2966 w.toAuxStruct6 cp p) (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → aux_sym_7877.AuxNs6111 lo hi →
    ∀ (C : Type) [Fintype C] [DecidableEq C], hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) →
    ∀ (c₀ : C) (ul : C → 𝓞 L), ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ sc.T → Function.Injective (fun v => p.1.ι (aux_sym_7877.τ • ul v)) →
      (∀ v (m : ℤ), m < 0 → aux_sym_7877.τ • ul v ≠ (m : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62) →
    ∃ D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S,
      D.aux_sym_7877 = aux_sym_7877 ∧ D.F = F ∧ D.lo = lo ∧ D.hi = hi ∧ D.c₀ = c₀ ∧ D.ul = ul := by
  obtain ⟨c₁, hc₁⟩ := finset_card_le_lem_23 hH
  obtain ⟨c₃, hc₃⟩ := AuxNs3788.number_field_le_lem_15 (L := L)
  refine ⟨max 1000 (max c₁ c₃), le_max_left _ _, ?_⟩
  intro c hc w sc g aux_sym_7415 σ₀ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ aux_sym_7877 F hF cp p S lo hi h_step_38957 hlh hhi h_step_3053 C _ _ h_step_28292 c₀ ul
    aux_sym_4223 hcard h_step_20556 hinj hneg h_step_6378
  have h_step_29575 : 1000 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_15122 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_22305 : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have h_step_45884 : 1 ≤ g.β * sc.T := MeasureGaloisNs217.aux_le_lem_7389 aux_sym_7415
  let aux_sym_3096 : NumberFieldDistExpStruct aux_sym_7877 F := MeasureGaloisNs217.finsetDef_404 aux_sym_7877 h_step_15122 h_step_45884
    (hc₁ w sc g (AuxNs1686.AuxNs3444.mono w h_step_15122 aux_sym_7415) σ₀ Unit h_step_41925 h_step_39495 N aux_sym_4014 (MeasureGaloisNs217.mono aux_sym_7877 h_step_15122 h_step_45884) F hF).some
  haveI : Nonempty C := ⟨c₀⟩
  have hoff : ∀ v v', aux_sym_7877.τ • ul v ≠ ((aux_sym_3096.cN v' : ℤ) : 𝓞 L) := fun v v' =>
    hneg v _ (by have := (aux_sym_3096.fld_2414 v').2; omega)
  have h_step_3873 := fun v => hc₃ c h_step_22305 w sc g aux_sym_7415 σ₀ Unit h_step_41925 h_step_39495 N aux_sym_4014 aux_sym_7877 (ul v) (h_step_6378 v)
  have h_step_26621 : ∀ v q, S.res.aux_sym_83 aux_sym_3096.D.aux_sym_228 ((p.1.ι (aux_sym_7877.τ • ul v) : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) q ≤
      g.β ^ 2 * sc.T ^ 40 := fun v q =>
    le_of_number_field_card_lem aux_sym_3096 h_step_29575 aux_sym_7415 S h_step_20556 ul hinj hoff h_step_6378 h_step_3873 h_step_38957 hlh hhi h_step_3053 h_step_28292 v q
  exact ⟨⟨aux_sym_7877, aux_sym_7415, h_step_29575, F, aux_sym_3096, lo, hi, h_step_38957, hlh, hhi, h_step_3053, h_step_28292, c₀, ul, aux_sym_4223, hcard, h_step_20556, hinj, hoff,
    h_step_6378, h_step_26621⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end aux_sym_10207.AuxNs316
