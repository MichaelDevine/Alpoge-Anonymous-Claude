import Proofs.AbelianHeights.BrodyMatrixLinear1496

noncomputable section

namespace Arithmetic2.ProjectiveHeights

open MvPolynomial Arithmetic2.Brody

section
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem witt_subspace_prop_of_mvpoly_poly_lem_284 {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) {g : σ → MvPolynomial τ S}
    (hg : ∀ o, (g o).IsHomogeneous (w o)) : (aeval g P).IsHomogeneous a := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero τ S a
  | add p q _ _ hp hq => simpa using hp.add hq
  | monomial d r hr =>
    rw [aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, ← zero_add (Finset.sum _ _),
      MvPolynomial.algebraMap_apply]
    exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun o _ => by
      rw [smul_eq_mul, mul_comm]; exact (hg o).pow (d o))

theorem witt_subspace_eq_of_mvpoly_poly_lem_104 {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) (c : S) (z : σ → S) :
    aeval (fun o => c ^ w o * z o) P = c ^ a * aeval z P := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d r hr =>
    rw [aeval_monomial, aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun o _ => mul_comm (w o) (d o)]
    ring

end

abbrev wittSubspaceDef_618 {M : ℕ} : Option (Fin (M + 1)) → ℕ := fun o => o.elim 0 fun _ => 1

theorem combinatorics_graph_eq_of_coeff_lem_6 {M a : ℕ} {R : Type} [CommRing R] {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous wittSubspaceDef_618 a) (θ c : R) (y : Fin (M + 1) → R) :
    value_2 θ (c • y) P = c ^ a * value_2 θ y P := by
  rw [value_2, value_2, ← witt_subspace_eq_of_mvpoly_poly_lem_104 hP]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp [smul_eq_mul]

def mvpolyPolyMvpolyDef_384 {M : ℕ} {k : Type} [CommRing k] (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) X) P

theorem witt_subspace_prop_of_mvpoly_poly_lem_230 {M a : ℕ} {k : Type} [CommRing k] (c : k)
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ} (hP : P.IsWeightedHomogeneous wittSubspaceDef_618 a) :
    (mvpolyPolyMvpolyDef_384 c P).IsHomogeneous a :=
  witt_subspace_prop_of_mvpoly_poly_lem_284 hP fun o => by
    cases o
    · exact isHomogeneous_C _ _
    · exact isHomogeneous_X _ _

theorem witt_subspace_eq_of_mvpoly_poly_lem_186 {M : ℕ} {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (x : Fin (M + 1) → A) :
    aeval x (mvpolyPolyMvpolyDef_384 c P) = value_2 (algebraMap k A c) x P := by
  rw [mvpolyPolyMvpolyDef_384, value_2, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval x), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp

end Arithmetic2.ProjectiveHeights
