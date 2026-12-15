import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs434MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.MatrixLinearNs434
open MvPolynomial Finset PureShimuraBounds.PolynomialRingsNs274 Matrix
open scoped Classical
variable {α β σ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : artinGaloisDef_1422.W}

def MatrixLinearNs1980 (R : ℕ) (f : α → ℂ) : Prop := ∃ P, PolynomialRingsNs8 R P ∧ ∀ a, f a = ev a P
theorem MatrixLinearNs1980.mono (h : MatrixLinearNs1980 R f) (l : R ≤ R') : MatrixLinearNs1980 R' f := h.imp fun _ h => ⟨polynomial_rings_eq_lem_1320 h.1 l, h.2⟩
theorem MatrixLinearNs1980.co (l : 1 ≤ R) (j : MatrixLinearNs44.ι ℂ α) : MatrixLinearNs1980 R fun a : α => MatrixLinearNs44.e a j := ⟨X j, mvpoly_poly_eq_lem_2430 l j, fun _ => (eval_X j).symm⟩
theorem MatrixLinearNs1980.mvpoly_poly_eq_lem_20 (l : 1 ≤ R) : MatrixLinearNs1980 R fun _ : α => 0 := ⟨C 0, mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 l), fun _ => (eval_C 0).symm⟩
theorem MatrixLinearNs1980.eq (h : MatrixLinearNs1980 R f) (h' : MatrixLinearNs1980 R g) (q : Eqv artinGaloisDef_1422 R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem polynomial_rings_exists_lem_740 (matrixMatrixDef_114 : K.IsPolynomialRingsEqPred1502) (b : ContainsSpecialLinear R) (n : diff_deriv_eq_lem ℂ α ≤ R) (n' : diff_deriv_eq_lem ℂ β ≤ R) {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 R S) :
    IsArtinGaloisEqPred1512 (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (matrixMatrixDef_114 α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : diff_deriv_eq_lem ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem MatrixLinearNs1980.mul (h : MatrixLinearNs1980 R f) (h' : MatrixLinearNs1980 R g) : MatrixLinearNs1980 (tensorPower^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, polynomial_rings_eq_lem_1784 n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (core_arithmetic_eq_lem_15176 : ∀ j, MatrixLinearNs1980 R (v · j))
include n' core_arithmetic_eq_lem_15176
theorem MatrixLinearNs1980.ev {T : MvPolynomial σ ℂ} (t : PolynomialRingsNs8 R T) : MatrixLinearNs1980 (tensorPower^[28] R) fun a => eval (v a) T := by
  choose P p e using core_arithmetic_eq_lem_15176
  exact ⟨bind₁ P T, polynomial_rings_prop_of_mvpoly_poly_lem_34 n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem MatrixLinearNs1980.matrix_linear_eq_of_mvpoly_poly_lem_274 (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, MatrixLinearNs1980 R (c · m)) :
    MatrixLinearNs1980 (tensorPower^[28] R) fun a => eval (v a) (matrix_linear_eq_of_mvpoly_poly_lem_274 N (c a)) := by
  choose P p e using core_arithmetic_eq_lem_15176
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, mvpoly_poly_card_le_lem_42 (R := tensorPower^[24] R) (le_trans ?_ (polynomial_rings_le_lem_1484 (k := 1) (by omega) R)) fun m _ =>
    polynomial_rings_eq_lem_1784 (R := tensorPower^[16] R) (n.trans (polynomial_rings_le_lem_384 _ _)) (polynomial_rings_eq_lem_1320 (p' m) (polynomial_rings_le_lem_384 _ _)) (card_prod_mem_lem_46 (R := tensorPower^[8] R) (n.trans (polynomial_rings_le_lem_384 _ _))
      (n'.trans (polynomial_rings_le_lem_384 _ _)) fun j _ => ?_) (l.trans (polynomial_rings_le_lem_384 _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact artin_galois_le_of_nat_deg_lem (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using card_prod_mem_lem_46 n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [matrix_linear_eq_lem_2870, PureShimuraBounds.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l core_arithmetic_eq_lem_15176 in
theorem tensor_liouville_prop_lem_2 (he : K.IsMvpolyPolySubmoduleExistsPred20) (b : ContainsSpecialLinear R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, linear_recurrence_eq_lem_486, f, f1, f2⟩ := complex_analytic_eq_lem_98 {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := matrix_linear_le_lem_576 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := linear_recurrence_eq_lem_486.trans (artin_galois_le_of_nat_deg_lem (x := R) (by omega) (by omega))
    have := sqrt_norm_sum_le_lem (tensorPower R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ tensorPower (tensorPower R) by nlinarith) (mvpoly_poly_le_lem_174 (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (core_arithmetic_le_lem_2860 1 1 R)), ?_⟩
  rw [← e1, ← core_arithmetic_le_lem_1694, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end PureShimuraBounds.Z.MatrixLinearNs434
