import Proofs.WittVector.WittMvpolySubmodule8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_1369 auxDef_6641 aux_sym_2376 auxDef_260 algHomDef_25 aux_sym_7535)

namespace AuxNs5804

theorem le_of_prime_lem_23 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end AuxNs5804

theorem aux_lem_33110 : AuxNs5804 := by
  intro h_step_7119 h_step_46538 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' h_step_51707 h_step_12634
  have key : ∀ j ≤ s, ∀ F ∈ wittMvpolySubmoduleDef_24 p n k ρ u g τ γ j,
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (fun l => m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_step_30039⟩ := h_step_7119 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact h_step_46538 ι s n k hn τ p (aux_sym_7535 n k γ j) b hle m z' h_step_51707
        (h_step_12634 _ (AuxNs5804.le_of_prime_lem_23 p _ n (aux_sym_1369 k) _ _ _ _ (by omega : j + 1 ≤ s) h_step_30039))
  exact key s le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223
