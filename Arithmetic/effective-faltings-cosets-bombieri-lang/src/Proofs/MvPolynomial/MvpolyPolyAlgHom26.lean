module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1790
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def aux_sym_198 (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def mvpolySumDef_26 (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def aux_sym_282 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (aux_sym_198 ℓ)).toRingHom (mvpolySumDef_26 t)

theorem aux_sym_8542 {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (aux_sym_282 ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [aux_sym_282, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (aux_sym_198 ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [aux_sym_198]
    rw [← key]
    rfl
  · simp [mvpolySumDef_26]

def auxDef_5010 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def auxDef_79 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def aux_sym_389 (G : ℕ → ℕ) (g : ℕ) : ℕ := auxDef_79 G g ^ g

def auxDef_2130 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (aux_sym_389 G g * g + auxDef_79 G g)

def aux_sym_6873 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (auxDef_2130 G g)

def auxDef_398 (G : ℕ → ℕ) (g : ℕ) : ℕ := auxDef_5010 G (aux_sym_6873 G g)

def auxDef_6457 (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((auxDef_398 G g + 2) ^ (auxDef_398 G g + 4))

end AuxNs1790
end AuxNs3019.AuxNs3294
