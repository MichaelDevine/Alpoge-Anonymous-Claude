module
public import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomNeZero5
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe5
public import Proofs.MvPolynomial.Mvpoly31

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem mvpoly_aeval_ne_zero_lem_16 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ}
    (f : Fin N → P.K) (g₀ g₁ : ℕ) (hb : auxDef_12992 g₁ P T m k f) (hfr : AuxNs3507 g₁ P m k f) :
    ∃ (g : ℕ) (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ),
      g₀ ≤ g ∧ auxDef_12992 g P T m k f ∧ AuxNs3507 g P m k f ∧ (∀ i, aux_sym_388 g (p i)) ∧
        aeval P.x q ≠ 0 ∧ ∀ i, aeval P.x q * f i = aeval P.x (p i) := by
  obtain ⟨q, p, hq, hp⟩ := mvpoly_aeval_ne_zero_lem_13 P f
  choose s hs using fun i => aux_lem_13398 (p i)
  have hle : ∀ i, s i ≤ ∑ j, s j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  refine ⟨g₀ + g₁ + ∑ j, s j, q, p, by omega, aux_sym_8916 (by omega) hb,
    aux_sym_5828 (by omega) hfr, fun i => aux_sym_6714 ((hle i).trans (Nat.le_add_left _ _)) (hs i),
    hq, hp⟩

end aux_sym_5167.AuxNs890.AuxNs4735
