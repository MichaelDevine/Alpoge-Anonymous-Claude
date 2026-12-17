module

public import Mathlib

@[expose] public section

namespace AuxNs3019

variable {p : ℕ} [Fact p.Prime]

theorem alg_hom_zmod_eq_zero_lem (b c : ZMod p) :
    ∃ z : GaloisField p 2, z ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * z +
      algebraMap (ZMod p) (GaloisField p 2) c = 0 := by
  set f : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    with hf
  have aux_sym_8921 : f.natDegree = 2 := by rw [hf]; compute_degree!
  obtain ⟨g, hirr, hgf⟩ : ∃ g : Polynomial (ZMod p), Irreducible g ∧ g ∣ f :=
    ⟨_, Polynomial.irreducible_factor f, Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)⟩
  have : Fact (Irreducible g) := ⟨hirr⟩
  have aux_sym_706 : f ≠ 0 := fun h => by simp [h] at aux_sym_8921
  have hle : g.natDegree ≤ 2 := aux_sym_8921 ▸ Polynomial.natDegree_le_of_dvd hgf aux_sym_706
  have hpos : 0 < g.natDegree := hirr.natDegree_pos
  have hdvd : Module.finrank (ZMod p) (AdjoinRoot g) ∣
      Module.finrank (ZMod p) (GaloisField p 2) := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      GaloisField.finrank p two_ne_zero]
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h | h <;> simp [h]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  refine ⟨φ (AdjoinRoot.root g), ?_⟩
  have aux_sym_5102 : Polynomial.aeval (φ (AdjoinRoot.root g)) f = 0 := by
    obtain ⟨h, hh⟩ := hgf
    rw [Polynomial.aeval_algHom_apply, hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_mul, map_zero]
  simpa [hf] using aux_sym_5102

end AuxNs3019
