module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly103

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem of_mvpoly_ring_hom_lem_25 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_5210 : aux_decl_773 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, aux_sym_9536 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (aux_sym_7894 : ι → E) (hspec : AuxNs2546 E W aux_sym_7894)
    (hrel : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval aux_sym_7894 h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, aux_sym_7894 (b j) = σ (aux_sym_7894 (a j))) : AuxNs3351 (W ∘ a) (W ∘ b) := by
  let B : AuxNs1828 := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine h_step_5210 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (aux_sym_7894 ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval aux_sym_7894 (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (aux_sym_7894 ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (aux_sym_7894 ∘ b) h = 0 := by
    have e : (aux_sym_7894 ∘ b) = fun j => σ.toIntAlgHom ((aux_sym_7894 ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.aux_sym_3857 (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem aux_lem_3381 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_5210 : aux_decl_773 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, aux_sym_9536 m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (aux_sym_7894 : ι → E) (hspec : AuxNs2546 E W aux_sym_7894)
    (hrel : ∀ h : MvPolynomial ι ℤ, aux_sym_388 (G^[50] m) h → aeval aux_sym_7894 h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, aux_sym_7894 (b j) = σ (aux_sym_7894 (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  ring_hom_eq_lem_6 (W ∘ a) (W ∘ b)
    (of_mvpoly_ring_hom_lem_25 hG h_step_5210 W T' hind m hsize hcard hκ aux_sym_7894 hspec hrel σ a b hab)
    (of_mvpoly_ring_hom_lem_25 hG h_step_5210 W T' hind m hsize hcard hκ aux_sym_7894 hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end AuxNs3019.AuxNs3294.AuxNs4625
