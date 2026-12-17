import Proofs.Prime.PrimeEvalEq
import Proofs.Complex.RingHomComplexExists

theorem AuxNs1944.exists_of_computable_lem [Primcodable AuxNs1944.aux_sym_4014] (add : Computable₂ fun a b : AuxNs1944.aux_sym_4014 => a + b)
    (mul : Computable₂ fun a b : AuxNs1944.aux_sym_4014 => a * b) : ∃ e, AuxNs1944.AuxNs856 e := by
  have : aux_sym_9224.aux_sym_7783.ComputableClass := ⟨add, mul⟩
  obtain ⟨e, he⟩ := aux_sym_9224.aux_lem_15662 aux_sym_9224.aux_lem_20388 aux_sym_9224.aux_lem_26308
  exact ⟨e, aux_sym_9224.aux_sym_7037.aux_lem_19399 (by first | exact he | exact ⟨add, mul, aux_sym_9224.aux_lem_26308, he⟩)⟩
