module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157

theorem aux_mem_lem_2145 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) {a : P.K}
    (ha : a ∈ P.aux_sym_7565 b) : a ∈ O := by
  rw [Pair.aux_sym_7565] at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hx i
  | algebraMap r => simpa using hQ r
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂

theorem aux_lem_30106 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) :
    ∃ q : PrimeSpectrum (P.aux_sym_7565 b), ∀ s : P.aux_sym_7565 b, s ∉ q.asIdeal →
      O.valuation (s : P.K) = 1 := by
  let f : P.aux_sym_7565 b →+* O :=
    { toFun := fun s => ⟨s, aux_mem_lem_2145 P O b hQ hx s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance⟩, fun s hs => ?_⟩
  have hu : IsUnit (f s) := IsLocalRing.notMem_maximalIdeal.mp hs
  exact (O.valuation_eq_one_iff (f s)).mp hu

end aux_sym_5167.AuxNs890.AuxNs5351
