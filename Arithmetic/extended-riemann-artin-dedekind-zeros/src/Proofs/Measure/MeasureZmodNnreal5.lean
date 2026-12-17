module

public import Proofs.Measure.MeasureZmodNnreal20
public import Proofs.Measure.MeasureDistLog2
public import Proofs.Measure.MeasureZmodNnreal22
public import Proofs.Measure.MeasureZmodNnreal26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.MeasureZmodNs132

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ₀ σ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ]

theorem of_zmod_lem_233 (q : σ → ℕ) [∀ β, NeZero (q β)] (pos : σ₀ → σ) (hpos : Function.Injective pos)
    (X : (β : σ) → aux_sym_1797 → ZMod (q β)) (h : AuxNs2909 (fun o β => X β o)) : AuxNs2909 (fun o α => X (pos α) o) := by
  let f : ((β : σ) → ZMod (q β)) →+ ((α : σ₀) → ZMod (q (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun β => if hβ : ∃ a, pos a = β then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : σ₀) (e : pos a = pos α),
        cast (congrArg (fun β => ZMod (q β)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hβ : ∃ a, pos a = pos α then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact AuxNs2909.comp h (aux_lem_30302 f hf)

theorem of_nnreal_card_lem {ω : AuxNs26} {S : ℝ} {n : ℕ} (hS : 0 ≤ S) (emb : σ₀ ↪ σ)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs2219 ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    aux_sym_9833.AuxNs2219 ω S n fun P => Function.extend emb (a P) 0 := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, ha.2.2⟩ <;> beta_reduce
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).1 α
    · rw [Function.extend_apply' _ _ _ hβ]
      exact aux_sym_9833.aux_lem_26925 n
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).2 α m μ
    · rw [Function.extend_apply' _ _ _ hβ]
      simpa using hS

theorem of_nnreal_card_lem_5 {w : aux_sym_9833.AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} (emb : σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ}
    [∀ α, NeZero (q₀ α)] [∀ β, NeZero (q β)] (h_step_12378 : ∀ α, q (emb α) = q₀ α)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs2219 ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) {B e : ℝ}
    (h : w.AuxNs346 ω S n a q₀ B e) : w.AuxNs346 ω S n (fun P => Function.extend emb (a P) 0) q B e := by
  classical
  obtain rfl : q₀ = fun α => q (emb α) := funext fun α => (h_step_12378 α).symm
  intro X hX
  have hX' : AuxNs2909 (fun o α => X (emb α) o) := of_zmod_lem_233 q emb emb.injective X hX
  have h1 := h (fun α => X (emb α)) hX'
  let τ := {b : σ // b ∈ (Set.range emb)ᶜ}
  have h2 := AuxNs1686.AuxNs3528.of_nnreal_lem_2 ha h1 (fun x : τ => aux_sym_1850 (X x.1))
  let eq : σ₀ ⊕ τ ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl τ)).trans (Equiv.Set.sumCompl _)
  have h_step_55557 : ∀ α, eq (Sum.inl α) = emb α := fun α => rfl
  have h_step_38803 : ∀ x : τ, eq (Sum.inr x) = x.1 := fun x => rfl
  have hcard : (Fintype.card (σ₀ ⊕ τ) : ℝ) ≤ S := by rw [Fintype.card_congr eq]; exact hσ
  have hst : aux_sym_9833.AuxNs2219 ω S n (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0)) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, hcard, ha.2.2⟩
    · rintro (α | x)
      · exact (ha.1 P hP).1 α
      · exact aux_sym_9833.aux_lem_26925 n
    · rintro (α | x) m μ
      · exact (ha.1 P hP).2 α m μ
      · have : (0 : ℝ) ≤ S := le_trans (Nat.cast_nonneg _) hcard
        simpa using this
  have h3 := AuxNs1686.AuxNs3528.aux_sym_89 hst h2 eq
  have e1 : (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0) ∘ eq.symm) =
      fun P => Function.extend emb (a P) 0 := by
    funext P β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_step_55557, emb.injective.extend_apply]; rfl
    · rw [h_step_38803, Function.extend_apply']
      · rfl
      · rintro ⟨α, hα⟩
        exact x.2 ⟨α, hα⟩
  have e2 : (Sum.elim (fun α => aux_sym_1850 (X (emb α))) (fun x : τ => aux_sym_1850 (X x.1))) ∘ eq.symm = fun β => aux_sym_1850 (X β) := by
    funext β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_step_55557]; rfl
    · rw [h_step_38803]; rfl
  rw [e1, e2] at h3
  exact h3

end aux_sym_10207.AuxNs214.MeasureZmodNs132
