import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs842
open MvPolynomial PureShimuraBounds.K PolynomialRingsNs274
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : CoreArithmeticNs2062 S N) : CoreArithmeticNs2062 κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def IsSumMvpolyPolyEqZeroPred (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev MatrixLinearNs730 (κ τ : Type) (N : ℕ) := (CoreArithmeticNs2062 κ N → ℂ) × (CoreArithmeticNs2062 κ N → ℂ) × (τ → Fin N → CoreArithmeticNs2062 κ N → ℂ)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1298 (o : ContainsSpecialLinear N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : IsArtinGaloisEqPred1512 N V) {g : MvPolynomial κ ℂ}
    (hg : PolynomialRingsNs8 N g) (S : Set κ) (t : τ) : IsArtinGaloisEqPred1512 (A 1 N) fun p : Unit × MatrixLinearNs730 κ τ N =>
      IsSumMvpolyPolyEqZeroPred V g (combinatorics_graph_eq_lem_5482 p.2.1) (combinatorics_graph_eq_lem_5482 p.2.2.1) S fun i => combinatorics_graph_eq_lem_5482 (p.2.2.2 t i ∘ ext S) := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 o) hV).comp
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 o) hg
  unfold IsSumMvpolyPolyEqZeroPred
  exact polynomial_rings_prop_of_abs_lem_6 o
theorem polynomial_rings_exists_of_card_lem_8 (o : ContainsSpecialLinear N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : IsArtinGaloisEqPred1512 N V) :
    (IsArtinGaloisEqPred1512 (A 1 N) fun p : Unit × MatrixLinearNs730 κ τ N => ∃ y, V y ∧ ¬ eval y (combinatorics_graph_eq_lem_5482 p.2.1) * eval y (combinatorics_graph_eq_lem_5482 p.2.2.1) = 0) ∧ diff_deriv_eq_lem ℂ (MatrixLinearNs730 κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 o) hV).comp
  exact ⟨polynomial_rings_prop_of_abs_lem_6 o, polynomial_rings_le_of_abs_lem_2 o _, polynomial_rings_le_of_abs_lem_2 o _⟩
theorem matrix_linear_prop_of_matrix_lem (o : ContainsSpecialLinear N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : IsArtinGaloisEqPred1512 N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, PolynomialRingsNs8 N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, IsSumMvpolyPolyEqZeroPred V (g t) a b (S t) (e t)) :
    ∃ a b, PolynomialRingsNs8 (A 4 N) a ∧ PolynomialRingsNs8 (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, PolynomialRingsNs8 (A 4 N) (e i)) ∧ IsSumMvpolyPolyEqZeroPred V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := polynomial_rings_exists_of_card_lem_8 o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, diff_deriv_eq_lem ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, r⟩, -⟩ := CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit (MatrixLinearNs730 κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (combinatorics_graph_eq_lem_5482 p.2.1) * eval y (combinatorics_graph_eq_lem_5482 p.2.2.1) = 0) ∧ ∀ t, IsSumMvpolyPolyEqZeroPred V (g t) (combinatorics_graph_eq_lem_5482 p.2.1) (combinatorics_graph_eq_lem_5482 p.2.2.1) (S t) fun i => combinatorics_graph_eq_lem_5482 (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => polynomial_rings_eq_of_mvpoly_poly_lem_1298 o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (mvpolyPolyDef_182 μ), fun μ => b.coeff (mvpolyPolyDef_182 μ), fun t i μ => (e t i).coeff (mvpolyPolyDef_182 fun j => μ j.1)) (by
      have : ∀ t i, combinatorics_graph_eq_lem_5482 ((fun μ : CoreArithmeticNs2062 κ N => (e t i).coeff (mvpolyPolyDef_182 fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg combinatorics_graph_eq_lem_5482 (funext fun μ => congrArg (fun ν => (e t i).coeff (mvpolyPolyDef_182 ν)) (funext fun j => dif_pos j.2))).trans (mvpoly_poly_coeff_mem_lem_2 (he t i))
      simp only [mvpoly_poly_coeff_mem_lem_2 ha, mvpoly_poly_coeff_mem_lem_2 hb, this]
      exact ⟨n, h⟩)
  have s : IsArtinGaloisEqPred1018 ℂ (A 4 N) x := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit (MatrixLinearNs730 κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, polynomial_rings_mem_of_card_lem_2 (fun μ => s (.inl (μ, ()))) k, polynomial_rings_mem_of_card_lem_2 (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => polynomial_rings_mem_of_card_lem_2 (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), core_arithmetic_le_lem_5742 t⟩⟩

end PureShimuraBounds.Z.PolynomialRingsNs842
