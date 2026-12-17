import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56
import Proofs.NumberField.NumberFieldPlaceDerivationEq3

noncomputable section

namespace aux_sym_5167.AuxNs436
namespace AuxNs509

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57

theorem sum_eq_lem_578 {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : AuxStruct13 K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := MvpolyRingHomNs.aeval_eq_lem_158 z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem aux_lem_27106 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← MvpolyRingHomNs.aeval_of_mvpoly_lem_11, hz, map_zero]

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end AuxNs509
end aux_sym_5167.AuxNs436
