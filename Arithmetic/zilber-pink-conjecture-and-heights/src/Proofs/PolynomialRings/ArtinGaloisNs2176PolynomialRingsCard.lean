import Proofs.ArtinGalois.ArtinGaloisNs2176CardLe152
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
open MvPolynomial PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PolynomialRingsNs274 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem polynomial_rings_prop_of_card_abs_lem_8 (cont_eq_lem_72 : K.IsPolynomialRingsEqPred660) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : ContainsSpecialLinear R) (r : Fintype.card σ ≤ R) (z : C.CoreArithmeticNs2170 R υ)
    (e : ∀ l, C.MatrixLinearNs2678 R υ (f l)) (x : B →+* ℂ) (artin_galois_mem_lem_526 : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : ArtinGaloisNs2632 ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, CoreArithmeticNs4008 P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, CoreArithmeticNs4008 P a b → CoreArithmeticNs4008 P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ CoreArithmeticNs4008 P (x ∘ f) b}.Countable := ((artin_galois_mem_lem_526.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((cont_eq_lem_72 (σ → ℂ) (τ → ℂ) R b (card_le_lem_152 r) (card_le_lem_152 z.1) _ (core_arithmetic_eq_lem_12164 b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem matrix_linear_nonempty_lem_12 (cont_eq_lem_72 : K.IsPolynomialRingsEqPred660) : IsPolynomialRingsExistsPred100 := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  abs_eq_lem_924 (R := A 2 R) (R' := A 4 R) (polynomial_rings_prop_of_card_abs_lem_8 cont_eq_lem_72 b ((Fintype.card_fin _).trans_le r) z e x (convex_measure_eq_lem_120 g _)) (PolynomialRingsNs274.mono_eq_lem_126 (k := 2) (l := 4) (by omega) R)
end PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
