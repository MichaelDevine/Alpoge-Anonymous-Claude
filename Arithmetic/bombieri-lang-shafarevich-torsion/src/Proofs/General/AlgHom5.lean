import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler4
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5130
open AuxNs5267.aux_sym_2504.J

theorem rel (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1508 : aux_sym_9017.auxDef_13631) : aux_sym_9017.auxDef_3761 := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have aux_sym_4870 := aux_decl_353 f.tb f.dual f'.dual hF
  refine ⟨aux_sym_4870, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (aux_sym_7980 D u) ≤ O.valuation (aux_sym_7980 D' w) := by
      rcases aux_sym_9242 F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, aux_sym_3308, un⟩
      · obtain ⟨w, hw, q⟩ := a (aux_sym_7980 D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (aux_sym_1466 F L f'.fg τ O w i aux_sym_3308).2.1, aux_sym_2024 f.tb f'.tb f.dual aux_sym_4870 hF O o.2 w aux_sym_3308.1 (fun δ p q a ha => ?_) u hu⟩
        refine aux_sym_1508 F L f'.fg τ O w i (δ.restrictScalars ℤ) aux_sym_3308 un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨aux_sym_4638 e z u, fun i => ?_, by rwa [aux_eq_lem_437 f.dual aux_sym_4870]⟩
    obtain ⟨x, rfl⟩ := (aux_decl_401 e).surjective i
    rw [aux_eq_lem_8959]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end aux_sym_9017.AuxNs5130
