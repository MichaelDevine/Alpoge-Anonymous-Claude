import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632
open PureShimura
variable {R : ℕ}
theorem poly_abs_le_lem_10 {q : ℚ} (h : (CoreArithmeticNs3798 q).p R) : PolynomialRingsNs410 R (q : ℝ) := (poly_coeff_nat_deg_eq_lem h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem idealIdealDef {D : PolynomialRingsNs280} (h : (CoreArithmeticNs3798 D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(artin_galois_iff_lem_370.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (artin_galois_iff_lem_370.1 h).2.1.2 i j k⟩
theorem polynomial_rings_eq_lem_1320 {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : PolynomialRingsNs8 R P) (l : R ≤ R') : PolynomialRingsNs8 R' P := ⟨h.1.trans l, (IsArtinGaloisEqPred2082 P.coeff).mono h.2 l⟩
theorem witt_subspace_le_of_fin_place_lem_126 [Sc] {ι : Type} [Fintype ι] (S : CoreArithmeticNs2664) (k : ℕ) (f : ι → ℕ) (h : ∀ x, ArtinGaloisNs1958 S (CoreArithmeticNs3798 (f x)) k) : WittSubspaceNs304 S k CoreArithmeticNs3798 fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632
