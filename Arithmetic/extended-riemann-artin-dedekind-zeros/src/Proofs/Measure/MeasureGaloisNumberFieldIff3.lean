module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureNumberFieldZmod3
public import Proofs.Measure.MeasureGaloisNumberFieldLe280
public import Proofs.Measure.MeasureNumberFieldNnrealExists
public import Proofs.ZMod.ZmodFinsetCard11

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {D : Type} [Fintype D] [DecidableEq D]

theorem zmod_iff_lem_3 {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : aux_sym_1797 → aux_sym_8728 D (Ω * M)) :
    AuxNs2909 X ↔ AuxNs2909 (aux_sym_352 (fun o j => (((X o j).val : ℕ) : ZMod Ω)) (fun o j => (((X o j).val / Ω : ℕ) : ZMod M))) := by
  have hb := AuxNs4913.aux_bijective_lem_44 D Ω M (q := Ω * M) rfl
  constructor
  · intro hX
    exact AuxNs4913.aux_lem_15097 hX hb
  · intro h
    let e := Equiv.ofBijective _ hb
    have h2 := AuxNs4913.aux_lem_15097 h e.symm.bijective
    convert h2 using 1
    funext o
    exact (e.symm_apply_apply (X o)).symm

theorem card_le_lem_306 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : aux_sym_1797 → aux_sym_8728 D q₁)
    (hX : AuxNs2909 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : aux_sym_1797 → Θ) (f : aux_sym_8728 D q₁ → Θ → aux_sym_8728 D q₂),
      Indep X W ∧ AuxNs2909 (fun o => f (X o) (W o)) ∧
        aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, aux_sym_8036, f, hf⟩ := MeasureNumberFieldNs2.card_le_lem_315 (D := D) h
  obtain ⟨W, hW, hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Θ hX.1
  have h_step_16836 : AuxNs2909 (aux_sym_352 X W) := aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_step_1174⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Unit h_step_16836.1
  have h3 := hf X W V (aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨h_step_16836, hV, h_step_1174.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, aux_sym_1069.aux_sym_9113 h3.1, h3.2⟩

theorem card_le_lem_253 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (X : aux_sym_1797 → aux_sym_8728 D q₂)
    (hX : AuxNs2909 X) : ∃ (Θ : Type) (_ : Fintype Θ) (W : aux_sym_1797 → Θ) (f : aux_sym_8728 D q₂ → Θ → aux_sym_8728 D q₁),
      Indep X W ∧ AuxNs2909 (fun o => f (X o) (W o)) ∧
        aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  obtain ⟨Θ, hΘ, aux_sym_8036, f, hf⟩ := MeasureNumberFieldNs2.card_le_lem_371 (D := D) h
  obtain ⟨W, hW, hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Θ hX.1
  have h_step_16836 : AuxNs2909 (aux_sym_352 X W) := aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨hX, hW, hi.symm⟩
  obtain ⟨V, hV, h_step_1174⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Unit h_step_16836.1
  have h3 := hf X W V (aux_sym_4249.aux_sym_1256.aux_sym_3104.2 ⟨h_step_16836, hV, h_step_1174.symm⟩)
  exact ⟨Θ, hΘ, W, f, hi.symm, aux_sym_1069.aux_sym_9113 h3.1, h3.2⟩

theorem card_le_lem_14 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : aux_sym_8728 D q₁ → Θ → aux_sym_8728 D q₂),
      ∀ (X : aux_sym_1797 → aux_sym_8728 D q₁) (W : aux_sym_1797 → Θ) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) →
        AuxNs2909 (aux_sym_352 (fun o => f (X o) (W o)) V) ∧
          aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact MeasureNumberFieldNs2.card_le_lem_315 h

theorem card_le_lem_170 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : aux_sym_8728 D q₂ → Θ → aux_sym_8728 D q₁),
      ∀ (X : aux_sym_1797 → aux_sym_8728 D q₂) (W : aux_sym_1797 → Θ) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ), AuxNs2909 (aux_sym_352 (aux_sym_352 X W) V) →
        AuxNs2909 (aux_sym_352 (fun o => f (X o) (W o)) V) ∧
          aux_sym_297 (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  exact MeasureNumberFieldNs2.card_le_lem_371 h

theorem aux_decl_914 {k M : ℕ} [NeZero k] [NeZero M] (E : aux_sym_1797 → aux_sym_8728 D k) (aux_sym_4628 : aux_sym_1797 → aux_sym_8728 D M)
    (h : AuxNs2909 (aux_sym_352 E aux_sym_4628)) :
    AuxNs2909 (fun o j => (((E o j).val + k * (aux_sym_4628 o j).val : ℕ) : ZMod (k * M))) ∧
      ∀ o j, (((((E o j).val + k * (aux_sym_4628 o j).val : ℕ) : ZMod (k * M)).val : ℕ) : ZMod k) = E o j := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ (a : ZMod k) (b : ZMod M), a.val + k * b.val < k * M := by
    intro a b
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    calc a.val + k * b.val < k + k * b.val := by omega
      _ = k * (b.val + 1) := by ring
      _ ≤ k * M := Nat.mul_le_mul_left _ (by omega)
  have aux_sym_1515 : ∀ (a : ZMod k) (b : ZMod M),
      (((a.val + k * b.val : ℕ) : ZMod (k * M))).val = a.val + k * b.val :=
    fun a b => ZMod.val_cast_of_lt (hlt a b)
  have hbij : Function.Bijective (fun p : aux_sym_8728 D k × aux_sym_8728 D M =>
      (fun j => (((p.1 j).val + k * (p.2 j).val : ℕ) : ZMod (k * M)) : aux_sym_8728 D (k * M))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p p' hpp => ?_, ?_⟩
    · have hj : ∀ j, (p.1 j).val + k * (p.2 j).val = (p'.1 j).val + k * (p'.2 j).val := by
        intro j
        have := congrArg ZMod.val (congrFun hpp j)
        simpa only [aux_sym_1515] using this
      have h1 : ∀ j, (p.1 j).val = (p'.1 j).val := by
        intro j
        have := congrArg (· % k) (hj j)
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact this
      have h2 : ∀ j, (p.2 j).val = (p'.2 j).val := by
        intro j
        have := congrArg (· / k) (hj j)
        simp only [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
        exact this
      exact Prod.ext (funext fun j => ZMod.val_injective _ (h1 j))
        (funext fun j => ZMod.val_injective _ (h2 j))
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
  refine ⟨AuxNs4913.aux_lem_15097 h hbij, fun o j => ?_⟩
  rw [aux_sym_1515, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem aux_exists_lem_103 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} (Z : ∀ i, aux_sym_1797 → Γ i)
    (aux_sym_5944 : ∀ i, Loc (Z i)) (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ W : aux_sym_1797 → Θ, AuxNs2909 W ∧ Indep (fun o i => Z i o) W := by
  obtain ⟨W, hW, hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 Θ (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 aux_sym_5944)
  exact ⟨W, hW, hi.symm⟩

theorem aux_exists_lem_426 {Θ Γ : Type} [Fintype Θ] [DecidableEq Θ] [Fintype Γ] [DecidableEq Γ] (W : aux_sym_1797 → Θ)
    (hW : AuxNs2909 W) (h : Θ → Γ) (hH : AuxNs2909 (fun o => h (W o))) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (C : Θ → Ξ), AuxNs2909 (aux_sym_352 (fun o => h (W o)) (fun o => C (W o))) ∧
      Function.Injective (fun θ => (h θ, C θ)) := by
  exact MeasureNumberFieldNs.aux_exists_lem_426 W hW h hH

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

theorem card_le_lem_51 {q : ℕ} [NeZero q] (X : aux_sym_1797 → aux_sym_8728 w.D q) {Δ : Type} [Fintype Δ] (Z : aux_sym_1797 → Δ)
    (hXZ : AuxNs2909 (aux_sym_352 X Z)) (aux_sym_6518 : Δ → 𝓞 L) {aux_sym_8252 : ℕ} (hB : ∀ δ, finsetDef_86 (w.aux_decl_33 1) (aux_sym_6518 δ) ≤ aux_sym_8252) :
    AuxNs2909 (aux_sym_352 (w.auxDef_6287 1 X (aux_sym_6518 ∘ Z)) Z) ∧
      aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 X (aux_sym_6518 ∘ Z)) o ≠ w.algHomDef_175 1 X o + aux_sym_6518 (Z o)) ≤ Fintype.card w.D * aux_sym_8252 / q := by
  exact MeasureGaloisNs144.card_le_lem_51 X Z hXZ aux_sym_6518 hB

end aux_sym_10207.AuxNs205
