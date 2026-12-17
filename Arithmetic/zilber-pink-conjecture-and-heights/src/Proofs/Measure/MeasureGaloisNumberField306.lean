module
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.Measure.MeasureGaloisNumberFieldLe399
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureZmodLog27
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.Field
namespace AuxNs3554
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_log_lem_20 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.zmodDef_130 ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.nnrealDef_229 ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, h_step_50477⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hQ, hω, -⟩ := id hreg
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := id hQ
  have h_step_55128 : Loc (V 0) := hloc 0
  have h_step_17861 : Loc (V 1) := hloc 1
  have h_step_13127 : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, AuxNs5949 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have aux_sym_7917 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact h_step_13127 m μ
  have hst : AuxNs2219 ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, aux_sym_7917⟩, by norm_num <;> linarith, hn⟩
  have aux_sym_8919 := AuxNs1686.AuxNs3528.aux_sym_89 hst h aux_sym_9833.AuxNs3554.auxDef_2250
  have aux_sym_9871 : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ aux_sym_9833.AuxNs3554.auxDef_2250.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_step_18435 : V ∘ aux_sym_9833.AuxNs3554.auxDef_2250.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [aux_sym_9871, h_step_18435] at aux_sym_8919
  have h_step_40667 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → aux_sym_1797 → ZMod m}, (AuxNs2909 fun o α => E α o) →
      AuxNs2909 (E 0) ∧ AuxNs2909 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (aux_lem_18682 (piFinTwoEquiv fun _ => ZMod m))
    have h2 : AuxNs2909 (aux_sym_352 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(aux_sym_3104.1 h2).1, (aux_sym_3104.1 h2).2.1⟩
  have aux_sym_3753 : ∀ {Γ : Type} [Fintype Γ] {Z : aux_sym_1797 → Γ}, AuxNs2909 Z → AuxNs2909 fun o (_ : Unit) => Z o := by
    intro Γ _ Z aux_sym_5944
    exact aux_sym_5944.comp (aux_lem_18682 (Equiv.funUnique Unit Γ).symm)
  have h_step_25190 : w.AuxNs5212 ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_step_55128, h_step_17861], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_50477 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, h_step_13127 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (aux_lem_18682 (aux_sym_9833.AuxNs3554.auxDef_2250.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w.AuxNs5212 ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_step_55128, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_50477 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, aux_sym_3753 (h_step_40667 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      w.AuxNs1163 P n (aux_sym_358 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_step_50477 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (aux_lem_18682 (aux_sym_9833.AuxNs3554.auxDef_2250.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (aux_lem_24822 (E 1) fun x _ => x)
        (aux_lem_24822 (aux_sym_352 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → 𝓞 L), (fun _ => p.2 : Unit → ZMod _)))
  have h_step_31071 := AuxNs1686.AuxNs3528.drop hreg h_step_25190 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) aux_sym_8919
  have hX : AuxNs2909 fun o (_ : Unit) => U o := aux_sym_3753 hU
  have h_step_384 : (fun _ : Unit => V 0) = fun α : Unit => w.algHomDef_175 β ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_step_384] at h_step_31071
  have h_step_28653 : AuxNs2219 ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact AuxNs1686.of_nnreal_lem_119 h_step_28653 hω hX h_step_31071

end AuxNs3554
end aux_sym_9833.Field.AuxNs305
