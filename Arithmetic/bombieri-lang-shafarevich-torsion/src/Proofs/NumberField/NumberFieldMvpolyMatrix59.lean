import Proofs.NumberField.NumberFieldMvpolyMatrixDefs3
import Proofs.NumberField.NumberFieldMvpolyMatrix56
set_option autoImplicit false

namespace AuxNs3535
open MvPolynomial AuxNs5267.Y

def auxDef_11444 : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs462 K M δ β r), f.aux_sym_7951 →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : AuxNs462 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.AuxNs39 u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.AuxNs6466 (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.aux_sym_7508 x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.aux_decl_273 x
def AuxNs5666 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs6818.AuxNs1847 K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.aux_sym_47^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : AuxNs6818.AuxNs1847 K N δ), (∀ y, g.aux_sym_47 (u.1.mulVec y) = u.1.mulVec (f.aux_sym_47 y)) ∧
      1 + AuxNs5267.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.aux_decl_273 x

end AuxNs3535
