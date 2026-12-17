module
public import Proofs.General.AuxLemmas293
public import Proofs.IntermediateField.IntermediateFieldMod6
public import Proofs.IntermediateField.IntermediateFieldMvpolyTraceLe

@[expose] public section

namespace aux_sym_5167.AuxNs416

open AuxNs1167 in
theorem aux_lem_28726 : AuxNs1167 := by
  intro hden aux_sym_6778 k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    intermediate_field_lem_30 hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, aux_sym_2439, h_step_15593⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : algHomDef_203 k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using h_step_15593 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, algHomDef_203 k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using h_step_15593 (Sum.inl i)
  have h_step_41990 : ∀ a, algHomDef_203 k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using h_step_15593 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => aux_sym_2439 (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have aux_sym_10215 : ∀ j a, algHomDef_203 k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    aux_lem_25647 hq hqb (h_step_41990 a) (hfb j)
  choose Q h_step_21559 h_step_50853 using fun j a => aux_sym_6778 k K n (c * (e + 1)) τ _ hτ.1 (aux_sym_10215 j a)
  have hN := le_of_intermediate_field_mvpoly_lem_4 β (pow_ne_zero (e + 1) hs0) hf Q h_step_21559 h_step_50853
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end aux_sym_5167.AuxNs416
