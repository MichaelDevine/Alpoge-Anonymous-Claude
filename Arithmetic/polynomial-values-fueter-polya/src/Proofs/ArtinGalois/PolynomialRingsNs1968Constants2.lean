module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968

namespace ArtinGaloisNs2136

def constants_2 (K K' : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (u : Derivation ℚ K' K')
    (hK : ∀ f, u (algebraMap K K' f) = 0) : IntermediateField K K' where
  carrier := {a | u a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' f := hK f
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

end ArtinGaloisNs2136

theorem artin_galois_le_lem_2480 : ArtinGaloisNs2136 := by
  intro K K' ι _ _ _ _ x hx u hK hxu
  have hle : IntermediateField.adjoin K (Set.range x) ≤ ArtinGaloisNs2136.constants_2 K K' u hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hxu i
  ext a
  have ha : a ∈ ArtinGaloisNs2136.constants_2 K K' u hK := hle (hx ▸ IntermediateField.mem_top)
  exact ha

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
