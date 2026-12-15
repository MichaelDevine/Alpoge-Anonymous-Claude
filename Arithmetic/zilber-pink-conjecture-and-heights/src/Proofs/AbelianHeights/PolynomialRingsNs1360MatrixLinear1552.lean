import Proofs.CoreArithmetic.HMatrixExistsPred92
import Proofs.WittSubspace.PolynomialRingsNs1360PolyEq2
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.CoreArithmetic.KSumEq62

set_option autoImplicit false
namespace MixedShimuraBounds.H.PolynomialRingsNs1360
open MvPolynomial PureShimuraBounds PureShimuraBounds.PolynomialRingsNs274
open PureShimuraBounds.K (coreArithmeticDef_2880 absDef)

theorem matrixLinearDef_1552 {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | PolynomialRingsNs8 R f}) :
    IsArtinGaloisEqPred1512 R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → MatrixLinearNs44.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | PolynomialRingsNs8 R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (artin_galois_prop_of_mvpoly_poly_lem_46 j p) (mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem abelian_heights_prop_of_ideal_prime_lem_6 (polyIdealPrimeDef : K.CardStruct106) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) (d : IsArtinGaloisEqPred1512 R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : IsArtinGaloisEqPred1512 (A 9 R) T := by
  have k := ((polyIdealPrimeDef Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (matrix_linear_prop_lem_2128 u)).2 q (.inr o)).2 (·.elim)
  have l := matrix_linear_le_lem_576 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.matrix_linear_eq_lem_4676 u l) ((e x).1 h).1, matrixLinearDef_1552 (le_trans (K.P.IsCoreArithmeticEqPred2 b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem val_mem_lem (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (polyIdealPrimeDef : K.CardStruct106) : IsMatrixLinearEqPred1446 := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := prime_exists_of_ideal_lem_2 n1 (tensorKronecker P κ X θ 𝒯 m).1 y z
  abelian_heights_prop_of_ideal_prime_lem_6 polyIdealPrimeDef b c d o e
theorem abelian_heights_eq_lem_770 {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : ContainsSpecialLinear R) (h : ArtinGaloisNs298.ArtinGaloisNs1916 x R R) (i) : PolynomialRingsNs410 (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : ContainsSpecialLinear (A 8 R) := b.trans (matrix_linear_le_lem_576 8 R)
  have u : PolynomialRingsNs410 (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (matrix_linear_le_lem_576 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (absDef (coreArithmeticDef_2880 b) _ 8)), core_arithmetic_ne_zero_lem_70⟩
  have v : PolynomialRingsNs410 (A 8 R) ((n : ℤ) : k) := polynomial_rings_le_of_abs_lem_8 ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (absDef (coreArithmeticDef_2880 b) _ 8)))) (le_trans (by decide) g)
  have w := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (poly_coeff_nat_deg_ne_zero_lem v) u (le_trans (by decide) g)) ((mvpoly_poly_le_lem_174 g).trans_eq (core_arithmetic_le_lem_2860 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.coeff_ne_zero_lem_18 (algebraMap k ℂ) w

end MixedShimuraBounds.H.PolynomialRingsNs1360
