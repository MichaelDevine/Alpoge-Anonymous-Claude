import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1610
open MvPolynomial ArtinGaloisNs2270 PureShimuraBounds.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem coeff_nat_deg_sum_iff_lem {β : Type} [MatrixLinearNs44 ℂ β] (B : ContainsSpecialLinear R) (c : diff_deriv_eq_lem ℂ β ≤ R) {S : β → Prop} (h : IsArtinGaloisEqPred1512 R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ IsArtinGaloisEqPred1018 ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, diff_deriv_eq_lem ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 _ _ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (c0 _) (IsIdealAbsExistsPred c) _ _ nofun k.2⟩
def PolynomialRingsNs2078 (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem IsMatrixSumEqPred2 {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : ContainsSpecialLinear R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : IsArtinGaloisEqPred1512 R Z) (a : ∀ t, PolynomialRingsNs410 R (p₀ t))
    (u : ∀ f t, PolynomialRingsNs8 R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : PolynomialRingsNs2078 Z p₀ φ b P Q) :
    ∃ P Q, (PolynomialRingsNs8 (A 4 R) P ∧ ∀ t r, PolynomialRingsNs8 (A 4 R) (Q t r)) ∧ PolynomialRingsNs2078 Z p₀ φ b P Q := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card ι) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) N 0 := ⟨n'⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) j 0 := ⟨l⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := coeff_nat_deg_sum_iff_lem (β := Option (ι × Fin (N + 1)) → CoreArithmeticNs2062 ι j → ℂ) (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (polynomial_rings_le_of_abs_lem_2 B _)
    (S := fun x => PolynomialRingsNs2078 Z p₀ φ b (combinatorics_graph_eq_lem_5482 (x none)) fun t r => combinatorics_graph_eq_lem_5482 (x (some (t, r)))) (by
      have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) h).comp
      have : LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 B) (u f t)
      unfold PolynomialRingsNs2078
      exact polynomial_rings_prop_of_abs_lem_6 B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (mvpolyPolyDef_182 m)) (by
        simpa only [Option.elim, mvpoly_poly_coeff_mem_lem_2 d.1, fun t r => mvpoly_poly_coeff_mem_lem_2 (d.2 t r)] using s)
  rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860] at core_arithmetic_le_lem_5742
  have mvpolyPolyIdealDef_138 : ∀ o, PolynomialRingsNs8 (A 4 R) (combinatorics_graph_eq_lem_5482 (x o)) := fun o => polynomial_rings_mem_of_card_lem_2 (fun m => core_arithmetic_le_lem_5742 (o, m, ())) (core_arithmetic_le_lem_90 B (IsIdealAbsExistsPred n) (IsIdealAbsExistsPred l))
  exact ⟨_, _, ⟨mvpolyPolyIdealDef_138 none, fun _ _ => mvpolyPolyIdealDef_138 _⟩, x1⟩
end PureShimuraBounds.ArtinGaloisNs2080.MatrixLinearNs1610
