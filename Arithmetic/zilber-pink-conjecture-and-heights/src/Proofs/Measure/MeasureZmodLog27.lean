module
public import Proofs.Measure.MeasureMatrixZmod30
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace AuxNs3554

def auxDef_2250 : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem of_log_lem_20 (w : AuxNs1686) {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ} {V : Fin 2 → aux_sym_1797 → ℤ}
    {q aux_sym_4240 : ℕ} [NeZero q] (hR : zmodDef_130 ω S n V q aux_sym_4240) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    nnrealDef_229 w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_step_50477⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_step_50900, h_step_46111, hΛ⟩ := id hreg
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.aux_sym_7409
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := aux_sym_8036
  have h_step_26138 : aux_sym_4240 ≠ 0 := by
    rintro rfl
    exact (h_step_50477 P₀ hP₀).1 (dvd_zero _)
  have h_step_55128 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have h_step_17861 : Loc (V 1) := by
    have hL := ((h_step_55128.aux_decl_574 g).aux_sym_352 h_step_55128).comp fun p : ℤ × ℤ => (p.1 - p.2) / (aux_sym_4240 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, aux_sym_352] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_step_26138)]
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
  have aux_sym_8919 := AuxNs1686.AuxNs3528.aux_sym_89 hst h auxDef_2250
  have aux_sym_9871 : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ auxDef_2250.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_step_18435 : V ∘ auxDef_2250.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [aux_sym_9871, h_step_18435] at aux_sym_8919
  have h_step_16059 : ∀ P ∈ ω.S, ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V ∧ Indep (E 1) (aux_sym_352 (V 0) (E 0)) :=
    fun P hP => (h_step_50477 P hP).2
  have h_step_40667 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → aux_sym_1797 → ZMod m}, (AuxNs2909 fun o α => E α o) →
      AuxNs2909 (E 0) ∧ AuxNs2909 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (aux_lem_18682 (piFinTwoEquiv fun _ => ZMod m))
    have h2 : AuxNs2909 (aux_sym_352 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(aux_sym_3104.1 h2).1, (aux_sym_3104.1 h2).2.1⟩
  have aux_sym_3753 : ∀ {m : ℕ} [NeZero m] {Z : aux_sym_1797 → ZMod m}, AuxNs2909 Z → AuxNs2909 fun o (_ : Unit) => Z o := by
    intro m _ Z aux_sym_5944
    exact aux_sym_5944.comp (aux_lem_18682 (Equiv.funUnique Unit (ZMod m)).symm)
  have h_step_25190 : AuxNs5212 ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_step_55128, h_step_17861], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_16059 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, h_step_13127 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (aux_lem_18682 (auxDef_2250.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : AuxNs5212 ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_step_55128, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_16059 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, aux_sym_3753 (h_step_40667 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)),
      AuxNs1163 (aux_sym_358 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_step_16059 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (aux_lem_18682 (auxDef_2250.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (aux_lem_24822 (E 1) fun x _ => x)
        (aux_lem_24822 (aux_sym_352 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have h_step_31071 := AuxNs1686.AuxNs3528.drop hreg h_step_25190 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) aux_sym_8919
  have hX : AuxNs2909 fun o (_ : Unit) => U o := aux_sym_3753 hU
  have h_step_384 : (fun _ : Unit => V 0) = fun α : Unit => aux_sym_1850 ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_step_384] at h_step_31071
  have h_step_28653 : AuxNs2219 ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact AuxNs1686.of_nnreal_lem_119 h_step_28653 hX h_step_31071

end AuxNs3554
end aux_sym_9833
