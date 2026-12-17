import Proofs.NumberField.NumberFieldMvpolyAlgHom18
import Proofs.Scheme.SchemeNumberFieldMatrix9
import Proofs.Computability.PrimeComputable2

namespace AuxNs4536

open NumberField

theorem aux_sym_3943 : numberFieldDef_70 := by
  intro K _ A
  obtain ⟨aux_sym_4681, lists⟩ := aux_lem_19243
  obtain ⟨⟨⟨n, β, T, table⟩, divisors⟩, aux_sym_645⟩ := aux_sym_4681.1 K
  obtain ⟨δ, δ₀, hδ⟩ := divisors (aux_sym_645 A).2.2.1.toFinset
  have good : A.aux_decl_507 A.aux_decl_432 δ :=
    ⟨le_rfl, fun w hw => by_contra fun h => hw ((hδ w).1 (by simpa using h))⟩
  obtain ⟨_, -, aux_sym_7209⟩ :=
    (((lists _ _).1 aux_sym_5167.AuxNs5844.aux_lem_10526).2.2.2.1 K n β T δ _ table δ₀).2 A good
  obtain ⟨c, -⟩ := aux_sym_7209
  exact ⟨_, ⟨c⟩⟩

end AuxNs4536
