import Proofs.PolynomialRings.PolynomialRingsNs1080PolyAbsLe
import Proofs.CombinatoricsGraph.PolynomialRingsNs1080CardLeMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1080
open Set PolynomialRingsNs274 MvPolynomial
attribute [local irreducible] tensorPower
variable {K : Type} [Field K] {R x : ℕ}
theorem mvpoly_poly_le_lem_288 {σ : Type} {P Q : MvPolynomial σ K} (p : PolynomialRingsNs8 R P) (q : PolynomialRingsNs8 R Q) (o : 2 ≤ R) : PolynomialRingsNs8 (tensorPower^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (polynomial_rings_le_lem_384 8 R)), fun m => by
    have g := (abs_le_lem_1670 (K := K) o).st
    rw [sub_eq_add_neg]
    exact ((g 1 _ (g 0 _ (p.2 m)).1).2.2 _ (g 0 _ (q.2 m)).2.1).1⟩
theorem deriv_supp_mem_of_mvpoly_poly_lem_2 {σ : Type} [Fintype σ] {P : MvPolynomial σ K} (p : PolynomialRingsNs8 R P) (o : 2 ≤ R) (i : σ) : PolynomialRingsNs8 (tensorPower^[4] R) (pderiv i P) :=
  ⟨(deriv_supp_le_of_mvpoly_poly_lem i P).trans (p.1.trans (polynomial_rings_le_lem_384 4 R)), fun m => by
    rw [coeff_pderiv]
    by_cases h : m + Finsupp.single i 1 ∈ P.support
    · have := matrix_card_le_lem_2 p.1 h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
      exact card_sum_le_lem_134 (p.2 _) (by simpa using polynomial_rings_le_of_abs_lem_8 (K := K) (c := m i + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega : 1 ≤ R)) o
    · rw [notMem_support_iff.1 h, zero_mul]; exact polynomial_rings_le_lem_102 ((by omega : 1 ≤ R).trans (polynomial_rings_le_lem_384 4 R))⟩
theorem core_arithmetic_eq_lem_826 {a b : ℕ} (p : a ≤ x) (q : b ≤ x) : a * b ≤ tensorPower x := (Nat.mul_le_mul (by omega) (by omega)).trans (sqrt_norm_sum_le_lem x)
variable {T : CoreArithmeticNs1748 K} {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] {w : T.W} (a : α)
def PolynomialRingsNs1632 (R : ℕ) (a : α) : Set (Polynomial K) := coreArithmeticDef_62 (MatrixLinearNs44.e a) '' {P | PolynomialRingsNs8 R P}
theorem polynomial_rings_le_of_mvpoly_poly_lem_10 (P : MvPolynomial (MatrixLinearNs44.ι K (α × K)) K) (t : K) : (coreArithmeticDef_62 (MatrixLinearNs44.e a) P).eval t = PureShimuraBounds.ev (a, t) P :=
  (mvpoly_poly_nat_deg_le_lem_56 _ P t).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
variable {a} in
theorem polynomial_rings_subset_lem_16 {R' : ℕ} (l : R ≤ R') : combinatorics_graph_eq_zero_of_mvpoly_poly_lem (K := K) (PolynomialRingsNs1632 R a) ⊆ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 R' a) := fun _ ⟨f, ⟨P, p, e⟩, h⟩ => ⟨f, ⟨P, polynomial_rings_eq_lem_1320 p l, e⟩, h⟩
variable [CharZero K]
theorem polynomial_rings_eq_lem_2100 {b : β} (h : ∀ j, MatrixLinearNs44.e (K := K) b j ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 R a)) : ArtinGaloisNs2632 K R a b := fun j => by
  obtain ⟨_, ⟨P, p, rfl⟩, o, e⟩ := h j
  exact ⟨P, p, polynomial_rings_le_of_mvpoly_poly_lem_10 a P _ ▸ e, (not_forall.1 (mt (Polynomial.zero_of_eval_zero _) o)).imp fun t n => polynomial_rings_le_of_mvpoly_poly_lem_10 a P t ▸ n⟩
theorem ncard_abs_le_lem_44 (R : ℕ) : {z : K | PolynomialRingsNs410 R z}.ncard ≤ tensorPower^[3] R := by
  have f := CombinatoricsGraphNs8.fin (d := R) (finite_Icc (-R : ℤ) R)
  have t := card_ncard_nat_deg_le_lem (f.image (Polynomial.map (algebraMap ℤ K)))
  have := sqrt_norm_sum_le_lem R
  have s : {z : K | PolynomialRingsNs410 R z} ⊆ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (Polynomial.map (algebraMap ℤ K) '' CombinatoricsGraphNs8 R (Icc (-R : ℤ) R)) := fun z ⟨P, o, d, c, e⟩ =>
    ⟨_, ⟨P, ⟨d, fun i => abs_le.1 (c i)⟩, rfl⟩, (Polynomial.map_ne_zero_iff (algebraMap ℤ K).injective_int).2 o,
      (Polynomial.eval_map_algebraMap P z).trans e⟩
  refine (ncard_le_ncard s t.1).trans ((t.2 R (by
      rintro _ ⟨P, p, rfl⟩; exact Polynomial.natDegree_map_le.trans p.1)).trans (core_arithmetic_eq_lem_826 ((ncard_image_le f).trans
        ((ncard_le_lem_34 (finite_Icc _ _) R).trans (artin_galois_le_of_nat_deg_lem (x := tensorPower R) ?_ (by nlinarith)))) (polynomial_rings_le_lem_384 2 R)))
  rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  have : 2 * R ≤ tensorPower R := by nlinarith
  omega
theorem ncard_le_lem_56 (c : diff_deriv_eq_lem K α ≤ R) : (PolynomialRingsNs1632 (K := K) R a).Finite ∧ (combinatorics_graph_eq_zero_of_mvpoly_poly_lem (K := K) (PolynomialRingsNs1632 R a)).ncard ≤ tensorPower^[5] R := by
  obtain ⟨f, n⟩ := mvpoly_poly_card_le_lem_4 (σ := MatrixLinearNs44.ι K α ⊕ Unit) (poly_abs_le_lem_6 (K := K) R) R
  exact ⟨f.image _, ((card_ncard_nat_deg_le_lem (f.image _)).2 R (by rintro _ ⟨P, p, rfl⟩; exact (mvpoly_poly_deg_ne_zero_lem_6 _ P).trans p.1)).trans (core_arithmetic_eq_lem_826
    ((ncard_image_le f).trans (n.trans (artin_galois_le_of_nat_deg_lem ((ncard_abs_le_lem_44 R).trans (Nat.le_add_right _ 2)) ((artin_galois_le_of_nat_deg_lem (x := R) (by omega)
      (by rw [Fintype.card_sum]; exact add_le_add c (by simp))).trans ((polynomial_rings_le_lem_384 2 _).trans (Nat.le_add_right _ 2)))))) (polynomial_rings_le_lem_384 4 R))⟩
theorem mvpoly_poly_eq_lem (o : One (T.r w)) (l : 45 ≤ x) (c : diff_deriv_eq_lem K α < x) (z : K) :
    (z ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 (ack 4 (ack 4 x)) a) ∨ ¬ {z' | Eqv T x w (a, z) w (a, z')}.Countable) ∧
      ∃ z' ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 (ack 4 (ack 4 x)) a), Eqv T x w (a, z) w (a, z') := by
  have e : tensorPower^[8] (tensorPower^[8] (tensorPower^[8] x)) ≤ ack 4 (ack 4 x) := (polynomial_rings_le_lem_240 24 x).trans (ack_mono_right 4 (le_trans (by omega) (polynomial_rings_le_lem_12 le_rfl)))
  have y := polynomial_rings_le_lem_384 8 x
  by_cases h : z ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem (PolynomialRingsNs1632 (tensorPower^[8] x) a)
  · exact have := polynomial_rings_subset_lem_16 ((polynomial_rings_le_lem_384 8 _).trans ((polynomial_rings_le_lem_384 8 _).trans e)) h; ⟨.inl this, z, this, fun _ _ _ _ => .rfl⟩
  obtain ⟨f, n⟩ := ncard_le_lem_56 a (c.le.trans y)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, z', h_val_hyp_172, IsWittSubspaceLtPred50⟩ := o.abelian_heights_eq_lem_3072 _ f z h
  have t : Y ⊆ {z' | Eqv T x w (a, z) w (a, z')} := fun z' m P Q p q => by
    have := core_arithmetic_le_lem_1694 z' m _ ⟨_, mvpoly_poly_le_lem_288 p q (by omega), rfl⟩
    rwa [polynomial_rings_le_of_mvpoly_poly_lem_10, polynomial_rings_le_of_mvpoly_poly_lem_10, PureShimuraBounds.ev, PureShimuraBounds.ev, map_sub, map_sub, ← o.sub, ← o.sub] at this
  refine ⟨.inr (mt (·.mono t) y2), z', polynomial_rings_subset_lem_16 e ?_, t h_val_hyp_172⟩
  generalize tensorPower^[8] x = s at *
  have u := polynomial_rings_le_lem_384 8 s
  obtain ⟨m, b, rfl⟩ | ⟨_, ⟨P, p, rfl⟩, _, ⟨Q, q, rfl⟩, _, b, d⟩ := IsWittSubspaceLtPred50
  · have := (b.trans n).trans (polynomial_rings_le_lem_1484 (show 5 ≤ 8 by omega) s)
    exact ⟨Polynomial.X - .C (m : K), ⟨_, mvpoly_poly_le_lem_288 (R := tensorPower^[8] s) (mvpoly_poly_eq_lem_2430 (by omega) (.inr ())) (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (c := m)
      (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp [coreArithmeticDef_62]⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have r := polynomial_rings_eq_lem_1784 (σ := MatrixLinearNs44.ι K α ⊕ Unit) (by rw [Fintype.card_sum, Fintype.card_unit]; exact c.trans_le y) p q (by omega)
  refine ⟨_, ?_, d⟩
  obtain rfl | rfl := b
  · exact ⟨_, polynomial_rings_eq_lem_1320 (deriv_supp_mem_of_mvpoly_poly_lem_2 r (by omega) _) (polynomial_rings_le_lem_1484 (show 4 ≤ 8 by omega) (tensorPower^[8] s)), by rw [mvpoly_poly_deriv_le_lem_20, map_mul]⟩
  · exact ⟨_, mvpoly_poly_le_lem_288 (R := tensorPower^[8] s) r (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega))) (by omega), by simp⟩
end PureShimuraBounds.PolynomialRingsNs1080
