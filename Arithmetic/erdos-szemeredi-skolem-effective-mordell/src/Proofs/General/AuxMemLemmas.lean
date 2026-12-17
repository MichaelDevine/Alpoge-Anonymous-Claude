module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255

private lemma aux_mem_lem_563 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : AuxStruct2 R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem aux_lem_20799 : mvpolyCardCoeffDef_6 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, aux_sym_7472, hout⟩ := hc F M L S n J wt
  have hmem : aux_sym_6637 u H ∈ S'.V 0 ρ (l + n) :=
    aux_sym_7472 0 ρ l (aux_sym_6637 u H) (fun β => by simpa using hcoeff β) hcard
  have aux_sym_5406 : aux_sym_6637 u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [aux_sym_6637, map_pow] using aux_mem_lem_563 S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (aux_sym_6637 u (H ^ p)) aux_sym_5406 β

end AuxNs3019.AuxNs6255
