import Mathlib
import Proofs.Matrix.MatrixDetRingHom46

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxStruct4
open Polynomial

theorem eq_of_ring_hom_complex_lem_4 (R : ℕ) (a : ℂ) (ha : aux_sym_1701 R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine aux_sym_6671.AuxNs5964.aux_sym_5201 card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem aux_lem_10292 : ringHomComplexDef_56 := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, aux_sym_6671.AuxNs5964.aux_sym_5461, aux_sym_6671.AuxNs5964.aux_sym_5461, eq_of_ring_hom_complex_lem_4 R a ha σ]

end aux_sym_4729.AuxNs5718.AuxStruct4
