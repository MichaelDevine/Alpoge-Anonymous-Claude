import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2980
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial K
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950 matrix_eq_lem_372 mvpoly_poly_coeff_le_lem_62)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem poly_tot_deg_mem_of_mvpoly_lem {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem mvpoly_poly_abs_lt_lem_10 (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : artinGaloisDef_98 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • artinGaloisDef_98 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [artinGaloisDef_98, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem core_arithmetic_eq_lem_15990 (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : PolynomialRingsNs280} {u : IsPolynomialRingsEqPred490 D.n ℝ → Fin N → μ → ℂ} {α β : matrixLinearDef_768 D.n} {p q r : Fin N} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (a : IsMatrixLinearEqPred634 D.L D.y₀ β)
include cn a
theorem submodule_eq_lem_418 (h : CombinatoricsGraphNs820 D k u α p q) (h' : CombinatoricsGraphNs820 D k u β q r) : CombinatoricsGraphNs820 D k u (α * β) p r := fun y m => by
  rw [core_arithmetic_eq_lem_24950, h _ (polynomial_rings_mem_lem_578 a m), h' y m, matrix_eq_lem_372, (schemesCurvesDef_654 cn a m).2.1, smul_smul, mul_pow]
theorem polynomial_rings_eq_of_inj_lem_14 (i : Function.Injective (u D.y₀)) (h : CombinatoricsGraphNs820 D k u β p q) (h' : CombinatoricsGraphNs820 D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (schemesCurvesDef_654 cn a mvpoly_poly_coeff_le_lem_62).1) ((h _ mvpoly_poly_coeff_le_lem_62).symm.trans (h' _ mvpoly_poly_coeff_le_lem_62)))
theorem norm_exists_lem_180 (h : CombinatoricsGraphNs820 D k u β⁻¹ p q) : CombinatoricsGraphNs820 D k u β q p := fun y m => by
  have e := h _ (polynomial_rings_mem_lem_578 a m)
  rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (schemesCurvesDef_654 cn a m).2.1, ← matrix_eq_lem_372, inv_mul_cancel, show CombinatoricsGraphNs1064.IsAbsPropPred2 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn m, one_pow, one_smul]
omit a in
theorem submodule_eq_lem_66 : CombinatoricsGraphNs820 D k u 1 p p := fun y m => by
  rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248, show CombinatoricsGraphNs1064.IsAbsPropPred2 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : ContainsSpecialLinear b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : IsArtinGaloisEqPred1512 b (· ∈ Y))
include B l d
theorem polynomial_rings_mem_of_mvpoly_poly_lem_106 (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : PolynomialRingsNs8 b Φ) :
    IsArtinGaloisEqPred1512 (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) d).comp
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) h
  exact polynomial_rings_prop_of_abs_lem_6 B
theorem sum_prod_ne_zero_lem_14 : IsArtinGaloisEqPred1512 (A 1 b) fun c : CoreArithmeticNs2062 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (combinatorics_graph_eq_lem_5482 c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) d).comp
  exact polynomial_rings_prop_of_abs_lem_6 B
end PureShimuraBounds.PolynomialRingsNs2102.CoreArithmeticNs2980
