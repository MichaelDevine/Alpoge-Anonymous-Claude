import Proofs.NumberField.NumberFieldMvpolyFinrank104
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField V.aux_sym_7037

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem aux_sym_6714 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P := (aux_lem_31905 σ σ g g' P P).1 h hP

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ Unit 1 1 0 0).2.2.1 i

theorem aux_sym_413 : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_lem_9332 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem aux_sym_10023 {τ : Type} (hP : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem aux_lem_7501 {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : aux_sym_6190 g t → aux_sym_6190 g' t :=
  Exists.imp fun _ p => ⟨p.1, aux_sym_6714 h p.2.1, p.2.2⟩

theorem aux_sym_10705 {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : aux_sym_9536 g t a → aux_sym_9536 g' t a :=
  aux_lem_7501 h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem AuxStruct29.pow (h : AuxStruct29 g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : AuxStruct29 g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, aux_sym_6714 hg (h.2.1 l).2⟩, fun i => aux_sym_6714 hj (aux_lem_9332 (h.2.2 i) j)⟩

theorem aux_le_lem_3612 {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ aux_decl_297 B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem aeval_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace AuxNs2966

variable (X : AuxNs2966 M)

abbrev auxDef_4941 : AuxNs1828 := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem aux_le_lem_110 : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem aux_ne_zero_lem_678 (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem prod_eq_lem_112 : X.aux_sym_219 (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [aux_sym_219, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem AuxNs32.mono (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' := fun b => aux_sym_10705 hg (h b)

theorem AuxNs6166.pow {m k : ℕ} {f : X.K} (h : X.AuxNs6166 B m k f) (j : ℕ) :
    X.AuxNs6166 B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end AuxNs2966

end aux_sym_5167.AuxNs228
