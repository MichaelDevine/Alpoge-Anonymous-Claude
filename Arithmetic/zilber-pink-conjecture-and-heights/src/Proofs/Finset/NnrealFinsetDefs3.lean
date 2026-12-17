module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

structure AuxStruct276 : Prop where
  arith : ∃ A : aux_sym_279, auxDef_3585 A
  degree : ∀ A : aux_sym_279, Nonempty (AuxNs273 A)
  aux_sym_8186 : ∀ (A : aux_sym_279) (d : AuxNs273 A), d.aux_decl_646 2000
  aux_sym_545 : auxDef_5356

theorem aux_nonempty_lem_3 (h : AuxStruct276) : Nonempty AuxNs1686 := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : aux_sym_7243 P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (aux_lem_16577 (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, AuxNs413 (p := (P : ℕ)) (core P).W' := fun P =>
    (aux_lem_16472 (W := (core P).W')).some
  exact ⟨⟨A, d, h.aux_sym_8186 A d, hA, h.aux_sym_545, core, digits, fun P hP => (aux_sym_4249.AuxNs4096.aux_lem_6710 (digits P) hP).some⟩⟩

end aux_sym_9833
