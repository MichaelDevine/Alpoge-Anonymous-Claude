module

public import Proofs.ConvexMeasure.AnalyticZeroFreeArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart16
public import Proofs.ConvexMeasure.AnalyticZeroFreeMonoPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureMemPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ₀ σ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_of_inj_zmod_lem_12 (q : σ → ℕ) [∀ β, NeZero (q β)] (pos : σ₀ → σ) (hpos : Function.Injective pos)
    (X : (β : σ) → towerBound → ZMod (q β)) (h : MatrixLinearNs1134 (fun o β => X β o)) : MatrixLinearNs1134 (fun o α => X (pos α) o) := by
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
  exact MatrixLinearNs1134.comp h (convex_measure_prop_of_surj_lem_8 f hf)

theorem convex_measure_eq_of_prime_card_lem_2 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} (hS : 0 ≤ S) (emb : σ₀ ↪ σ)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureShapesNs ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    AnalyticZeroFree.ConvexMeasureShapesNs ω S n fun P => Function.extend emb (a P) 0 := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, ha.2.2⟩ <;> beta_reduce
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).1 α
    · rw [Function.extend_apply' _ _ _ hβ]
      exact AnalyticZeroFree.convex_measure_mem_lem_426 n
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).2 α m μ
    · rw [Function.extend_apply' _ _ _ hβ]
      simpa using hS

theorem convex_measure_eq_of_prime_card_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} (emb : σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ}
    [∀ α, NeZero (q₀ α)] [∀ β, NeZero (q β)] (h_step_hyp_14030 : ∀ α, q (emb α) = q₀ α)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureShapesNs ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q₀ B e) : w.ConvexMeasureNs74 ω S n (fun P => Function.extend emb (a P) 0) q B e := by
  classical
  obtain rfl : q₀ = fun α => q (emb α) := funext fun α => (h_step_hyp_14030 α).symm
  intro X hX
  have hX' : MatrixLinearNs1134 (fun o α => X (emb α) o) := convex_measure_eq_of_inj_zmod_lem_12 q emb emb.injective X hX
  have h1 := h (fun α => X (emb α)) hX'
  let τ := {b : σ // b ∈ (Set.range emb)ᶜ}
  have h2 := CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_eq_of_prime_lem ha h1 (fun x : τ => core_arithmetic_iff_lem_206 (X x.1))
  let eq : σ₀ ⊕ τ ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl τ)).trans (Equiv.Set.sumCompl _)
  have h_step_hyp_62760 : ∀ α, eq (Sum.inl α) = emb α := fun α => rfl
  have h_step_hyp_43922 : ∀ x : τ, eq (Sum.inr x) = x.1 := fun x => rfl
  have hcard : (Fintype.card (σ₀ ⊕ τ) : ℝ) ≤ S := by rw [Fintype.card_congr eq]; exact hσ
  have hst : AnalyticZeroFree.ConvexMeasureShapesNs ω S n (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0)) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, hcard, ha.2.2⟩
    · rintro (α | x)
      · exact (ha.1 P hP).1 α
      · exact AnalyticZeroFree.convex_measure_mem_lem_426 n
    · rintro (α | x) m μ
      · exact (ha.1 P hP).2 α m μ
      · have : (0 : ℝ) ≤ S := le_trans (Nat.cast_nonneg _) hcard
        simpa using this
  have h3 := CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem hst h2 eq
  have e1 : (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0) ∘ eq.symm) =
      fun P => Function.extend emb (a P) 0 := by
    funext P β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_step_hyp_62760, emb.injective.extend_apply]; rfl
    · rw [h_step_hyp_43922, Function.extend_apply']
      · rfl
      · rintro ⟨α, hα⟩
        exact x.2 ⟨α, hα⟩
  have e2 : (Sum.elim (fun α => core_arithmetic_iff_lem_206 (X (emb α))) (fun x : τ => core_arithmetic_iff_lem_206 (X x.1))) ∘ eq.symm = fun β => core_arithmetic_iff_lem_206 (X β) := by
    funext β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [h_step_hyp_62760]; rfl
    · rw [h_step_hyp_43922]; rfl
  rw [e1, e2] at h3
  exact h3

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2200
