import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear Z) {P : MvPolynomial σ ℂ}
theorem polynomial_rings_prop_lem_830 [DecidableEq σ] {c : CoreArithmeticNs2062 σ j → ℂ} (h : ∀ μ : {μ : CoreArithmeticNs2062 σ j // Finsupp.weight 1 (mvpolyPolyDef_182 μ) ≠ j}, c μ.1 = 0) :
    (combinatorics_graph_eq_lem_5482 c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range mvpolyPolyDef_182 := by_contra fun q => n (mvpoly_poly_coeff_eq_zero_lem_10 _ q)
  exact by_contra fun q => n ((coeff_eq_zero_lem_318 _ _).trans (h ⟨μ, q⟩))
include z
theorem abs_exists_lem_80 [MatrixLinearNs44 ℂ β] {S : Unit × β → Prop} (supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 (A 1 Z) S) (cc : diff_deriv_eq_lem ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ IsArtinGaloisEqPred1018 ℂ (A 4 Z) b := by
  obtain ⟨c, c1, combinatoricsGraphDef_634⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ (A 1 Z) ((coreArithmeticDef_2880 z).abs_lt_lem_418 1) (Nat.zero_le _) cc _ supp_coeff_eq_lem_16 () () b h).1
  rw [mono_eq_lem_66] at combinatoricsGraphDef_634
  have al : IsArtinGaloisEqPred1018 ℂ (A 1 (A 3 Z)) c := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ ((coreArithmeticDef_2880 z).abs_lt_lem_418 3) (Nat.zero_le _) (cc.trans (core_arithmetic_le_lem_4240 (by omega) Z)) _ _ (·.elim) combinatoricsGraphDef_634
  rw [mono_eq_lem_66] at al
  exact ⟨c, c1, al⟩
theorem PrimeStruct136 (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, PolynomialRingsNs410 Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ PolynomialRingsNs8 (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card σ) 0 := ⟨l⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨l'⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have core_arithmetic_eq_lem_16174 := mvpoly_poly_coeff_mem_lem_2 p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : CoreArithmeticNs2062 σ j, P.coeff (mvpolyPolyDef_182 μ) ≠ 0 := by_contra fun q => n (core_arithmetic_eq_lem_16174.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (mvpolyPolyDef_182 μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 (A 1 Z) fun c : Unit × (CoreArithmeticNs2062 σ j → ℂ) => (∀ μ : {μ : CoreArithmeticNs2062 σ j // Finsupp.weight 1 (mvpolyPolyDef_182 μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (combinatorics_graph_eq_lem_5482 c.2) = 0) ∧ c.2 μ₀ ≠ 0 := polynomial_rings_prop_of_abs_lem_6 z
  obtain ⟨c, ⟨c1, c2, matrix_linear_eq_lem_12938⟩, al⟩ := abs_exists_lem_80 z supp_coeff_eq_lem_16 (polynomial_rings_le_of_abs_lem_2 z _) (b := fun μ => P.coeff (mvpolyPolyDef_182 μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ core_arithmetic_eq_lem_16174).trans (e y), n₀⟩
  exact ⟨combinatorics_graph_eq_lem_5482 c, fun t => matrix_linear_eq_lem_12938 ((coeff_eq_zero_lem_318 c μ₀).symm.trans (by rw [t]; rfl)), polynomial_rings_prop_lem_830 c1,
    polynomial_rings_mem_of_card_lem_2 (fun μ => al (μ, ())) ((polynomial_rings_le_of_abs_lem_2 z _).trans (core_arithmetic_le_lem_4240 (by omega) Z)), c2⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_458 (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, PolynomialRingsNs410 Z (x y i) ∧ PolynomialRingsNs410 Z (x' y i)) ∧ ∀ i, PolynomialRingsNs410 Z (a y i) ∧ PolynomialRingsNs410 Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ PolynomialRingsNs8 (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨l.2.1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 (A 1 Z) fun c : Unit × (κ → CoreArithmeticNs2062 σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : CoreArithmeticNs2062 σ j // Finsupp.weight 1 (mvpolyPolyDef_182 μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (combinatorics_graph_eq_lem_5482 (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (combinatorics_graph_eq_lem_5482 (c.2.1 o))) ∧
      (∀ y, eval (x' y) (combinatorics_graph_eq_lem_5482 (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (combinatorics_graph_eq_lem_5482 (c.2.1 o)))) ∧
        eval (x y₀) (combinatorics_graph_eq_lem_5482 (c.2.1 o)) ≠ 0 := polynomial_rings_prop_of_abs_lem_6 z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := abs_exists_lem_80 z supp_coeff_eq_lem_16 (polynomial_rings_le_of_abs_lem_2 z _) (b := (fun i μ => (Q i).coeff (mvpolyPolyDef_182 μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => mvpoly_poly_coeff_mem_lem_2 (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => combinatorics_graph_eq_lem_5482 (c.1 i), c.2, fun i => ⟨polynomial_rings_prop_lem_830 (c1 i), polynomial_rings_mem_of_card_lem_2 (fun μ => al (.inl (i, μ, ()))) ((polynomial_rings_le_of_abs_lem_2 z _).trans (core_arithmetic_le_lem_4240 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
