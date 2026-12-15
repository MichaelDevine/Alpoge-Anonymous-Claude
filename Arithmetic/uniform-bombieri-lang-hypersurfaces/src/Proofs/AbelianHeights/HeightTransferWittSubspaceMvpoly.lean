import Proofs.AbelianHeights.HeightTransferMvpolyPolyLe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField V.EffectiveForm

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P := (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ Unit 1 1 0 0).2.2.1 i

theorem mvpoly_poly_eq_lem_34 : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {τ : Type} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem abelian_heights_prop_lem_178 {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : Exceptional g t → Exceptional g' t :=
  Exists.imp fun _ p => ⟨p.1, witt_subspace_prop_of_mvpoly_poly_lem_190 h p.2.1, p.2.2⟩

theorem artin_galois_prop_lem_3028 {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : AlgOfSize g t a → AlgOfSize g' t a :=
  abelian_heights_prop_lem_178 h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem Data2.pow (h : Data2 g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : Data2 g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h.2.1 l).2⟩, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hj (polynomial_rings_prop_of_mvpoly_poly_lem_318 (h.2.2 i) j)⟩

theorem discr_log_abs_le_lem_14 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ count_2 B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem log_height_eq_lem_60 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace ConvexMeasureIncNs

variable (X : ConvexMeasureIncNs M)

abbrev artinGaloisDef_576 : ArtinGaloisNs758 := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem abs_le_lem_20 : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem prod_ne_zero_lem_38 (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem matrix_det_prod_le_lem_6 : X.combinatorics_graph_le_lem_16 (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [combinatorics_graph_le_lem_16, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem PolynomialRingsNs10.mono (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' := fun b => artin_galois_prop_lem_3028 hg (h b)

theorem AbelianHeightsNs520.pow {m k : ℕ} {f : X.K} (h : X.AbelianHeightsNs520 B m k f) (j : ℕ) :
    X.AbelianHeightsNs520 B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end ConvexMeasureIncNs

end Arithmetic2.HeightTransfer
