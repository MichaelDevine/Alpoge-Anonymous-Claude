import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open PureShimuraBounds.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def artinGaloisDef_8 (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem artin_galois_iff_of_mvpoly_poly_lem_14 (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (artinGaloisDef_8 d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [artinGaloisDef_8, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem tot_deg_eq_of_mvpoly_poly_lem_8 (d : ℕ) (c : (κ → Fin N) → ℂ) : (artinGaloisDef_8 d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem mvpoly_poly_coeff_eq_lem_74 {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, artinGaloisDef_8 d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [artinGaloisDef_8, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (tot_deg_eq_of_mvpoly_poly_lem_8 d _).coeff_eq_zero e]
theorem polynomial_rings_eq_of_card_lem {s : Sc} {α : Type} [MatrixLinearNs44 ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : CoreArithmeticNs226 ℂ s f i] [LinearRecurrenceNs138 ℂ s x j]
    [CoreArithmeticNs1070 s (Fintype.card κ) k] [CoreArithmeticNs1070 s N l] : CoreArithmeticNs226 ℂ s (fun a => eval x (artinGaloisDef_8 d (f a))) (max (max i j) (max k l) + 5) := by
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨u.c⟩
  exact (inferInstance : CoreArithmeticNs226 ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.polynomial_rings_eq_lem_78 fun a => artin_galois_iff_of_mvpoly_poly_lem_14 _ _
attribute [local instance] polynomial_rings_eq_of_card_lem
theorem sqrt_norm_le_lem_4 {β : Type} [MatrixLinearNs44 ℂ β] (b : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ R) {S : β → Prop} (h : IsArtinGaloisEqPred1512 R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ IsArtinGaloisEqPred1018 ℂ (A 3 R) x') ∧ ({x | S x}.Countable → IsArtinGaloisEqPred1018 ℂ (A 3 R) x) := by
  have u : ∀ R, diff_deriv_eq_lem ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, ArtinGaloisNs2632 ℂ (A 2 R) () x → IsArtinGaloisEqPred1018 ℂ (A 3 R) x := fun x a =>
    mono_eq_lem_66 1 2 R ▸ MatrixLinearNs2644.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit β _ (le_trans b (matrix_linear_le_lem_576 2 R)) (u _) (c.trans (matrix_linear_le_lem_576 2 R)) () x (·.elim) a
  exact (PolynomialRingsNs1080.polynomial_rings_eq_lem_1386 Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def PolynomialRingsNs512 (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (artinGaloisDef_8 δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (artinGaloisDef_8 (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (artinGaloisDef_8 (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (artinGaloisDef_8 ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (artinGaloisDef_8 (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (artinGaloisDef_8 δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem PolynomialRingsNs512.mvpoly_poly_eq_lem_4 {p} (s : PolynomialRingsNs512 δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : PolynomialRingsNs512 δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (tot_deg_eq_of_mvpoly_poly_lem_8 _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (tot_deg_eq_of_mvpoly_poly_lem_8 (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((tot_deg_eq_of_mvpoly_poly_lem_8 (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      artinGaloisDef_8 ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * artinGaloisDef_8 (δ + h) (p.2.1 t) ^ (i : ℕ) * artinGaloisDef_8 δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((tot_deg_eq_of_mvpoly_poly_lem_8 _ _).mul ((tot_deg_eq_of_mvpoly_poly_lem_8 _ _).pow _)).mul ((tot_deg_eq_of_mvpoly_poly_lem_8 _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem PolynomialRingsNs512.coeff_nat_deg_sum_iff_lem {p} (s : PolynomialRingsNs512 δ h l x p) (b : ContainsSpecialLinear R) (l1 : Fintype.card κ ≤ R) (sqrtNormIntegralDef : N ≤ R) (core_arithmetic_le_lem_1308 : r ≤ R) (a : ∀ y, IsArtinGaloisEqPred1018 ℂ R (x y)) :
    ∃ p, PolynomialRingsNs512 δ h l x p ∧ IsArtinGaloisEqPred1018 ℂ (A 63 R) p := by
  have := PolynomialRingsNs1080.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) N 0 := ⟨sqrtNormIntegralDef⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) r 0 := ⟨core_arithmetic_le_lem_1308⟩
  have : ∀ t, CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (n t) 0 := fun t => ⟨(l t).trans sqrtNormIntegralDef⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) (x y) 0 := fun y => ⟨a y⟩
  exact mono_eq_lem_66 3 60 R ▸ (sqrt_norm_le_lem_4 ((coreArithmeticDef_2880 b).abs_lt_lem_418 60) (absDef (coreArithmeticDef_2880 b) _ 60) (by unfold PolynomialRingsNs512; exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 60) s).1
theorem matrix_linear_exists_of_poly_lem {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : ContainsSpecialLinear R) (l1 : Fintype.card κ ≤ R) (sqrtNormIntegralDef : N ≤ R)
    (core_arithmetic_le_lem_1308 : n ≤ R) (a : IsArtinGaloisEqPred1018 ℂ R c) (a' : IsArtinGaloisEqPred1018 ℂ R x) (z : τ ^ n + ∑ i, eval x (artinGaloisDef_8 (e i) (c i)) * τ ^ (i : ℕ) = 0) : PolynomialRingsNs410 (A 27 R) τ := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) N 0 := ⟨sqrtNormIntegralDef⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨core_arithmetic_le_lem_1308⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) c 0 := ⟨a⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 b) x 0 := ⟨a'⟩
  refine mono_eq_lem_66 3 24 R ▸ (sqrt_norm_le_lem_4 (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (artinGaloisDef_8 (e i) (c i)) * τ ^ (i : ℕ) = 0) ((coreArithmeticDef_2880 b).abs_lt_lem_418 24) (absDef (coreArithmeticDef_2880 b) _ 24)
    (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (artinGaloisDef_8 (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
